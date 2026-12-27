import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s30307 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107215269789760) (lf 57349) (lf 57349)) (node (lf 10625756967207516209176) (lf 693635709898276884) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1679557) (lf 8191237151226128269324) (lf 1679557) (lf 1679557)) (node (lf 2007267) (lf 7305793455477668479024) (lf 2007267) (lf 2007267))) (node (node (lf 7379454317793297612932) (lf 1144040762276560998) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8560118009301034123400) (lf 1153057307447263300) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1108003719927611542) (lf 8560081961807954444302) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249050845) (lf 8560280149878373056580) (lf 17249050845) (lf 17249050845))) (node (node (lf 99516071190661) (lf 7379508360984463310872) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622745) (lf 8781289765007005958152) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 7231970434992514236436) (lf 1843297) (lf 1843297)) (lf 3490055)) (node (node (lf 18143888187405) (lf 9298276011418640646208) (lf 18143888187405) (lf 18143888187405)) (node (lf 565315) (lf 130851011411976) (lf 565315) (lf 565315)) (node (lf 8121032807) (lf 8560181047596826542106) (lf 8121032807) (lf 8121032807)) (lf 3178833))) (node (node (node (lf 1409392645) (lf 900827138327379996) (lf 1409392645) (lf 1409392645)) (node (lf 123705863905425) (lf 1044919782925033498) (lf 123705863905425) (lf 123705863905425)) (node (lf 14966972615) (lf 127552744914956) (lf 14966972615) (lf 14966972615)) (node (lf 16712114405) (lf 1044931877553176624) (lf 16712114405) (lf 16712114405))) (node (node (lf 1171471) (lf 1008892088102420508) (lf 1171471) (lf 1171471)) (node (lf 4362477613) (lf 140746078945331) (lf 4362477613) (lf 4362477613)) (node (lf 14967070875) (lf 108861181181966) (lf 14967070875) (lf 14967070875)) (node (lf 140204578824415) (lf 127556637229126) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 14429659287) (lf 7379562406379015110684) (lf 14429659287) (lf 14429659287)) (node (lf 35738221977629) (lf 7305604282303086018568) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345474209) (lf 8560181044298291658772) (lf 141302345474209) (lf 141302345474209)) (lf 3358995)) (node (node (lf 121506572230805) (lf 135798813253640) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412634141899923931268) (lf 8559928838321111941132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608430249) (lf 9445732849527552720922) (lf 128108608430249) (lf 128108608430249)) (lf 3277149))) (node (node (node (lf 1543626759) (lf 109964249595948) (lf 1543626759) (lf 1543626759)) (node (lf 15302197380) (lf 1112496871911751728) (lf 15302197380) (lf 15302197380)) (node (lf 14698602707) (lf 7231790287708884205582) (lf 14698602707) (lf 14698602707)) (node (lf 2023639) (lf 108864268189756) (lf 2023639) (lf 2023639))) (node (node (lf 97316510998665) (lf 98965710602284) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622741) (lf 1112516666208354398) (lf 12416622741) (lf 12416622741)) (node (lf 139103322218715) (lf 8781641049076476379150) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067577) (lf 1153042459476590672) (lf 8658067577) (lf 8658067577))) (node (node (lf 84122774184073) (lf 756691601769955358) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091061) (lf 7305703361494888349704) (lf 16980091061) (lf 16980091061)) (node (lf 15638241507) (lf 8560289130689348747284) (lf 15638241507) (lf 15638241507)) (lf 3277089)) (node (node (lf 8117414157133615939724) (lf 891787497708085256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466157489704943750) (lf 7305604284502109274124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1867980) (lf 8781496943784004911136) (lf 1867980) (lf 1867980)) (lf 3457383))) (node (node (node (lf 9740205152082650513412) (lf 1035937878545055816) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879653543) (lf 12616958003) (lf 11879653543) (lf 11879653543)) (node (lf 990909030104334484) (lf 9445426598155821203470) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980599003) (lf 8191246189211708604484) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161240211) (lf 1008916277358231624) (lf 14161240211) (lf 14161240211)) (node (lf 2023591) (lf 8117197971152999383048) (lf 2023591) (lf 2023591)) (node (lf 53332690001951) (lf 6936696429023057936404) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224555201) (lf 8560289170271767347292) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10404368996933625331722) (lf 954873077803057196) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 96718788228421268019740704) (lf 8560172030501967134728) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 108203214782563847118798886) (lf 8560081968405024210970) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375425)) (node (node (lf 122606218076311) (lf 16577036300) (lf 122606218076311) (lf 122606218076311)) (node (lf 127556839325892) (lf 7305703363693911605260) (lf 127556839325892) (lf 127556839325892)) (node (lf 7449747505) (lf 1153009474127659040) (lf 7449747505) (lf 7449747505)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117660831580246) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910169) (lf 81369229582356) (lf 106113677910169) (lf 106113677910169)) (node (lf 1679501) (lf 891789697402585100) (lf 1679501) (lf 1679501)) (node (lf 2056403) (lf 8191237171017337569328) (lf 2056403) (lf 2056403))) (node (node (lf 122891) (lf 702645114417414168) (lf 122891) (lf 122891)) (node (lf 1958065) (lf 990900775847247923) (lf 1958065) (lf 1958065)) (node (lf 6376104027) (lf 103363622961166) (lf 6376104027) (lf 6376104027)) (node (lf 16980549821) (lf 8781650085962545086532) (lf 16980549821) (lf 16980549821))) (node (node (lf 7822122132367603810436) (lf 7084261378811794538524) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711688377) (lf 6493920521460625080328) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329681) (lf 8560136008302017871892) (lf 70925010329681) (lf 70925010329681)) (lf 3326217)) (node (node (lf 51129505521677) (lf 9150539933640156676168) (lf 51129505521677) (lf 51129505521677)) (node (lf 1728707) (lf 8781641045777941495816) (lf 1728707) (lf 1728707)) (node (lf 8121032805) (lf 1044919782925271066) (lf 8121032805) (lf 8121032805)) (lf 3342673))) (node (node (node (lf 10000343173) (lf 878307491057238046) (lf 10000343173) (lf 10000343173)) (node (lf 8264866511433774596240) (lf 846764694902824992) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14966972559) (lf 8560280119092047478796) (lf 14966972559) (lf 14966972559)) (node (lf 16980549845) (lf 127555160834096) (lf 16980549845) (lf 16980549845))) (node (node (lf 1216014782356905994) (lf 1134992877669023772) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 12953460881) (lf 14898937907) (lf 12953460881) (lf 12953460881)) (node (lf 1810525) (lf 9530114062) (lf 1810525) (lf 1810525)) (node (lf 1153061708850118878) (lf 8781641079862801956934) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14429708439) (lf 9371810766343270563868) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311901) (lf 8559982879317617229832) (lf 68723839311901) (lf 68723839311901)) (node (lf 140752589668512) (lf 1044916484390387732) (lf 140752589668512) (lf 140752589668512)) (lf 3375385)) (node (node (lf 88521223348365) (lf 2023475) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768226848834) (lf 5903624713299868942348) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835670185) (lf 7231916398394055458848) (lf 136904835670185) (lf 136904835670185)) (lf 3318163))) (node (node (node (lf 10134560903) (lf 954870336271843392) (lf 10134560903) (lf 10134560903)) (node (lf 6912548903) (lf 135801497845808) (lf 6912548903) (lf 6912548903)) (node (lf 1744981) (lf 8191020979543525720078) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259515448) (lf 12617121852) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 792713258540826760) (lf 125353990062124) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16443154581) (lf 1153057309863182440) (lf 16443154581) (lf 16443154581)) (node (lf 123709890928797) (lf 9445777878926756741134) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889394241) (lf 1153049056546455632) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 101715094446217) (lf 7822320299542938452008) (lf 101715094446217) (lf 101715094446217)) (node (lf 139101174472861) (lf 8560081958509419560968) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443580645) (lf 9445777882225291624468) (lf 16443580645) (lf 16443580645)) (lf 3408169)) (node (node (lf 18144022454287) (lf 990866690986631176) (lf 18144022454287) (lf 18144022454287)) (node (lf 40136939708425) (lf 8191048000041778364428) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 8191237162221244547104) (lf 1957999) (lf 1957999)) (lf 3457393))) (node (node (node (lf 110510650499207) (lf 1008922877850550356) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104984289447) (lf 1112510066856788028) (lf 128104984289447) (lf 128104984289447)) (node (lf 1098999269653250196) (lf 720654011073822734) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056411) (lf 13153992772) (lf 2056411) (lf 2056411))) (node (node (lf 46731190542357) (lf 1135017066924834888) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543157) (lf 9445363544462503018504) (lf 4362543157) (lf 4362543157)) (node (lf 105784551419033653416149022) (lf 8191075026037589147668) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1157564759124213952) (lf 9445777921807710224476) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 981871590655615122) (lf 8265006135112823734324) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115557105825) (lf 8191246156226359771144) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108608413863) (lf 8117414153830718210074) (lf 128108608413863) (lf 128108608413863)) (lf 3178821)) (node (node (lf 999887088878043286) (lf 1112516660705427468) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 127556839309448) (lf 8560081960708442816524) (lf 127556839309448) (lf 127556839309448)) (node (lf 8657707057) (lf 130852622024736) (lf 8657707057) (lf 8657707057)) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 126456924602470) (lf 1204359) (lf 1204359)) (node (lf 123708011454623) (lf 792718200235491354) (lf 123708011454623) (lf 123708011454623)) (node (lf 7449747535) (lf 9445624755439914237964) (lf 7449747535) (lf 7449747535)) (node (lf 8121131109) (lf 108863462883376) (lf 8121131109) (lf 8121131109))) (node (node (lf 1206988890263601156) (lf 711654512695427100) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1368207) (lf 1044943972181000243) (lf 1368207) (lf 1368207)) (node (lf 8255168603) (lf 8781496933888400261134) (lf 8255168603) (lf 8255168603)) (node (lf 2089087) (lf 9445804930211334963268) (lf 2089087) (lf 2089087))) (node (node (lf 7822230220957885309060) (lf 7379454319987958022172) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9150449853405299277976) (lf 81372987424776) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332555735073) (lf 107762072190996) (lf 53332555735073) (lf 53332555735073)) (lf 3260685)) (node (node (lf 51131384569877) (lf 9371954905720602493000) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953868501719538221060) (lf 9445732839631948070920) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66527500738601) (lf 127553684439066) (lf 66527500738601) (lf 66527500738601)) (lf 3359063))) (node (node (node (lf 1155205) (lf 1144021518340046878) (lf 1155205) (lf 1155205)) (node (lf 8265006124671490523280) (lf 10737836064) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 6510223439) (lf 9445732841830971326476) (lf 6510223439) (lf 6510223439)) (node (lf 16443416757) (lf 8560280138883256778800) (lf 16443416757) (lf 16443416757))) (node (node (lf 13892722831) (lf 1008893187614048286) (lf 13892722831) (lf 13892722831)) (node (lf 417827) (lf 15972810803) (lf 417827) (lf 417827)) (node (lf 68725987057749) (lf 1152999578523009038) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658083965) (lf 9445777909713082318918) (lf 8658083965) (lf 8658083965))) (node (node (lf 18143619768329) (lf 9150485866255372320796) (lf 18143619768329) (lf 18143619768329)) (node (lf 68723570745373) (lf 6936696422425988169736) (lf 68723570745373) (lf 68723570745373)) (node (lf 6778806307) (lf 122055723565076) (lf 6778806307) (lf 6778806307)) (lf 3522841)) (node (node (lf 121506840682637) (lf 666607515064238088) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023060679) (lf 81373255860236) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129196200) (lf 8117360113933724549152) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 1035935129564659776) (lf 11208351879) (lf 11208351879)) (node (lf 1892519) (lf 1112510066051481648) (lf 1892519) (lf 1892519)) (node (lf 12544308438262509879316) (lf 5903651735997144842254) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153058410315284712) (lf 130854501072956) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1204243) (lf 1008905282241953844) (lf 1204243) (lf 1204243)) (node (lf 417831) (lf 5682227753418909384712) (lf 417831) (lf 417831)) (node (lf 9298167940976811344076) (lf 6936669407425293664276) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304359002361) (lf 130856648556636) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 828750302635278484) (lf 9150485872852442087464) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8523341855) (lf 8117414143935113560072) (lf 8523341855) (lf 8523341855)) (node (lf 15638241477) (lf 8117288053041151606810) (lf 15638241477) (lf 15638241477)) (lf 3391797)) (node (node (lf 86440483642843358226989070) (lf 1112516660436992008) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 57729796874309) (lf 7231844329804901122060) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718439) (lf 108862389141536) (lf 17114718439) (lf 17114718439)) (lf 3252619))) (node (node (node (lf 92919001325701) (lf 1117015865977405536) (lf 92919001325701) (lf 92919001325701)) (node (lf 15637815465) (lf 1071960072789655603) (lf 15637815465) (lf 15637815465)) (node (lf 12618104422856248672278) (lf 8560009904213916385294) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020102025499227619388) (lf 1071964470836330564) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 83418980732527781374738436) (lf 1026943870007279712) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362543145) (lf 6493893499862860808200) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862815) (lf 7231916391796985692180) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195139) (lf 9445804944504986124382) (lf 3195139) (lf 3195139))) (node (node (lf 33537319477275) (lf 9298059832039456702516) (lf 33537319477275) (lf 33537319477275)) (node (lf 141300197695665) (lf 9127460872) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266394278) (lf 107762474844186) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342661)) (node (node (lf 1318945) (lf 1112485874513608718) (lf 1318945) (lf 1318945)) (node (lf 1695949) (lf 103363488743436) (lf 1695949) (lf 1695949)) (node (lf 958515) (lf 9445723845626832846880) (lf 958515) (lf 958515)) (lf 3473791)))) (node (node (node (node (lf 1089541) (lf 878307490654584856) (lf 1089541) (lf 1089541)) (node (lf 106113677893777) (lf 84667764465690) (lf 106113677893777) (lf 106113677893777)) (node (lf 5302181903) (lf 1071933684510752780) (lf 5302181903) (lf 5302181903)) (node (lf 8389566517) (lf 8781541988576371720240) (lf 8389566517) (lf 8389566517))) (node (node (lf 918820095555379332) (lf 864776900026302492) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130853696225422) (lf 120952453726259) (lf 130853696225422) (lf 130853696225422)) (node (lf 16846135515) (lf 8191237152325639897102) (lf 16846135515) (lf 16846135515)) (node (lf 115457138711701987074490430) (lf 1071965570347958342) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 5838725143) (lf 954848888547016732) (lf 5838725143) (lf 5838725143)) (node (lf 2056347) (lf 8781316786604770230280) (lf 2056347) (lf 2056347)) (node (lf 12987084341976450596896) (lf 8781532965983954173972) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3211535)) (node (node (lf 103914654638235) (lf 9298167936022699835476) (lf 103914654638235) (lf 103914654638235)) (node (lf 117111747322053) (lf 5903597691702104670220) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835916005) (lf 8560280126788628873242) (lf 136904835916005) (lf 136904835916005)) (lf 3490135))) (node (node (node (lf 1613957) (lf 1035935127954047016) (lf 1613957) (lf 1613957)) (node (lf 15369314437) (lf 1044923081459916832) (lf 15369314437) (lf 15369314437)) (node (lf 6107619411) (lf 5682263785514463297550) (lf 6107619411) (lf 6107619411)) (node (lf 974935) (lf 7305793462074738245692) (lf 974935) (lf 974935))) (node (node (lf 97316511015053) (lf 900812294115098664) (lf 97316511015053) (lf 97316511015053)) (node (lf 11363716799950966136882) (lf 1112516666074136668) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12839366271999406669852) (lf 130851414065166) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70927023808609) (lf 15972810832) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10330428900450345598996) (lf 9298167905236374257692) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11658900734476825231388) (lf 8560009900915381501960) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1876069) (lf 8191345242015231868948) (lf 1876069) (lf 1876069)) (lf 3326235)) (node (node (lf 121508719730837) (lf 720650710592782344) (lf 121508719730837) (lf 121508719730837)) (node (lf 8486466157489772093634) (lf 5903651734897633214476) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1630370142700265570) (lf 7231970441589584003104) (lf 1630370142700265570) (lf 1630370142700265570)) (lf 3457381))) (node (node (node (lf 7305658333200028598407) (lf 954873085252239432) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 1112519961656279088) (lf 57727649128457) (lf 57727649128457)) (node (lf 134705007206597) (lf 693632413309550606) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410315186360) (lf 8781695117560772362300) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10403094675) (lf 1116998270368809024) (lf 10403094675) (lf 10403094675)) (node (lf 1515687) (lf 7231754255613330292744) (lf 1515687) (lf 1515687)) (node (lf 9298154428528259072156) (lf 8117261028144852451348) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304358969537) (lf 140752387571806) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1269787) (lf 1008905279020367916) (lf 1269787) (lf 1269787)) (node (lf 70922862567457) (lf 882780299124572168) (lf 70922862567457) (lf 70922862567457)) (node (lf 16443547845) (lf 792718202181648410) (lf 16443547845) (lf 16443547845)) (lf 3195197)) (node (node (lf 122606352326811) (lf 1112492471449255948) (lf 122606352326811) (lf 122606352326811)) (node (lf 128106595147973) (lf 8560009903114404757516) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944145) (lf 9445624766435030515744) (lf 7449944145) (lf 7449944145)) (lf 3449251))) (node (node (node (lf 110512261243017) (lf 1117018065000661092) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222793) (lf 1112510067393658948) (lf 101716705222793) (lf 101716705222793)) (node (lf 118211661586583) (lf 792711605111881742) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598973) (lf 127556503011396) (lf 16980598973) (lf 16980598973))) (node (node (lf 99516071190675) (lf 1117018061578109028) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639529) (lf 78074452492296) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918371161194654) (lf 8117360107336654782484) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3514795)) (node (node (lf 51129237069845) (lf 8265042170506912530496) (lf 51129237069845) (lf 51129237069845)) (node (lf 1153027620096901296) (lf 1152996279988125704) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1908841) (lf 8781532969282489057306) (lf 1908841) (lf 1908841)) (lf 3342663)) (node (node (lf 53328528793625) (lf 16577052686) (lf 53328528793625) (lf 53328528793625)) (node (lf 1794255) (lf 7305793435686459179020) (lf 1794255) (lf 1794255)) (node (lf 679987) (lf 9445777888822361391136) (lf 679987) (lf 679987)) (lf 107212988088350))))) (node (node (node (node (node (lf 155653) (lf 109960827043851) (lf 155653) (lf 155653)) (node (lf 106113677910173) (lf 792714901700608020) (lf 106113677910173) (lf 106113677910173)) (node (lf 13758931085) (lf 8560172032700990390284) (lf 13758931085) (lf 13758931085)) (node (lf 2007251) (lf 882802289357127728) (lf 2007251) (lf 2007251))) (node (node (lf 7379454317793767399558) (lf 1135043458626453624) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538393350157) (lf 135802974240838) (lf 33538393350157) (lf 33538393350157)) (node (lf 1108007568553853078) (lf 8781442890692871716878) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249050813) (lf 8781641078763290329156) (lf 17249050813) (lf 17249050813))) (node (node (lf 117110136316053) (lf 9150395792063801491480) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622837) (lf 9445372551661757775880) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051153) (lf 7305757411287486660628) (lf 53332690051153) (lf 53332690051153)) (lf 3178761)) (node (node (lf 33537319477269) (lf 9372062987713613070400) (lf 33537319477269) (lf 33537319477269)) (node (lf 581699) (lf 140746616209416) (lf 581699) (lf 581699)) (node (lf 7047274569) (lf 10335420442) (lf 7047274569) (lf 7047274569)) (lf 3211601))) (node (node (node (lf 4630618117) (lf 1008913529384468508) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454617) (lf 1071941381091909658) (lf 123708011454617) (lf 123708011454617)) (node (lf 16040714439) (lf 130851279847436) (lf 16040714439) (lf 16040714439)) (node (lf 16712114389) (lf 1071953475720052784) (lf 16712114389) (lf 16712114389))) (node (node (lf 1215988393071165446) (lf 1026906486611935260) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 4362477609) (lf 140754065293392) (lf 4362477609) (lf 4362477609)) (node (lf 14698569883) (lf 8191246159524894654478) (lf 14698569883) (lf 14698569883)) (node (lf 9445881521099734106334) (lf 130855172161606) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10671546515) (lf 7822284264148849655836) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311925) (lf 84671522357256) (lf 68723839311925) (lf 68723839311925)) (node (lf 140752589668572) (lf 9445624759837960749076) (lf 140752589668572) (lf 140752589668572)) (lf 3227925)) (node (node (lf 103914386186381) (lf 135801497608240) (lf 103914386186381) (lf 103914386186381)) (node (lf 8412670172895966150788) (lf 8781289767206029213708) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835899593) (lf 8781695098869074690074) (lf 136904835899593) (lf 136904835899593)) (lf 3342685))) (node (node (node (lf 4764852231) (lf 878307492533633076) (lf 4764852231) (lf 4764852231)) (node (lf 125356406538372) (lf 891809487940640816) (lf 125356406538372) (lf 125356406538372)) (node (lf 14430134419) (lf 666610815545278478) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 8117459208518689669180) (lf 2039929) (lf 2039929))) (node (node (lf 97317584773261) (lf 105562780467244) (lf 97317584773261) (lf 97317584773261)) (node (lf 16443187381) (lf 1112519964743286878) (lf 16443187381) (lf 16443187381)) (node (lf 139103053766813) (lf 9445723835731228196878) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889590881) (lf 1044957166320730192) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88520954929289) (lf 1116979577059901470) (lf 88520954929289) (lf 88520954929289)) (node (lf 16980091037) (lf 792708306576998408) (lf 16980091037) (lf 16980091037)) (node (lf 15638241507) (lf 8781650059574266019860) (lf 15638241507) (lf 15638241507)) (lf 3326241)) (node (node (lf 8117414155484147122316) (lf 74772159815688) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1646665) (lf 693631313797922828) (lf 1646665) (lf 1646665)) (node (lf 2064588) (lf 7305793446681575456800) (lf 2064588) (lf 2064588)) (lf 3359083))) (node (node (node (lf 9740205152083657170950) (lf 1117002671837872200) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11342766217) (lf 12617441340) (lf 11342766217) (lf 11342766217)) (node (lf 1098999269653364884) (lf 6493974567954688507918) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2072827) (lf 8560181070686570725444) (lf 2072827) (lf 2072827))) (node (node (lf 945840594210685075) (lf 1026930675867746376) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 2023575) (lf 8190984947447971807240) (lf 2023575) (lf 2023575)) (node (lf 69825498701855) (lf 7305631310497920057364) (lf 69825498701855) (lf 69825498701855)) (node (lf 141303956119745) (lf 8781650099156684619868) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 10671595675) (lf 1008922871206674476) (lf 10671595675) (lf 10671595675)) (node (lf 106115557171377) (lf 8781532959386884407304) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777123) (lf 8781442897289941483546) (lf 131407277777123) (lf 131407277777123)) (lf 3440961)) (node (node (lf 122606218076303) (lf 1112510063635562508) (lf 122606218076303) (lf 122606218076303)) (node (lf 110514207752328) (lf 792710505600253964) (lf 110514207752328) (lf 110514207752328)) (node (lf 8657903697) (lf 120957017227296) (lf 8657903697) (lf 8657903697)) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 123154966773771) (lf 1106053) (lf 1106053)) (node (lf 123705863954585) (lf 9932529684) (lf 123705863954585) (lf 123705863954585)) (node (lf 1695823) (lf 108861046964236) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 8560172052492199690288) (lf 1859795) (lf 1859795))) (node (node (lf 221195) (lf 711652313672171544) (lf 221195) (lf 221195)) (node (lf 11879637135) (lf 1112510067527876678) (lf 11879637135) (lf 11879637135)) (node (lf 6241869907) (lf 8117414147233648443406) (lf 6241869907) (lf 6241869907)) (node (lf 139104664395965) (lf 9445732872617296904260) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 7822230220957885309074) (lf 7895918118056491204636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416524441) (lf 6936642379230459625480) (lf 12416524441) (lf 12416524441)) (node (lf 53332689952801) (lf 8781496937186935144468) (lf 53332689952801) (lf 53332689952801)) (lf 3178765)) (node (node (lf 51131384602653) (lf 9371900862525073948744) (lf 51131384602653) (lf 51131384602653)) (node (lf 1859779) (lf 9445723832432693313544) (lf 1859779) (lf 1859779)) (node (lf 7047258185) (lf 1071941381092147226) (lf 7047258185) (lf 7047258185)) (lf 3375445))) (node (node (node (lf 1122437) (lf 900827138461597726) (lf 1122437) (lf 1122437)) (node (lf 8265006124671624773784) (lf 1112492472791433248) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 16040714383) (lf 8781641047976964751372) (lf 16040714383) (lf 16040714383)) (node (lf 16980549813) (lf 130853695766576) (lf 16980549813) (lf 16980549813))) (node (node (lf 9731956871) (lf 86871082631198) (lf 9731956871) (lf 9731956871)) (node (lf 106114751733905) (lf 16577708126) (lf 106114751733905) (lf 106114751733905)) (node (lf 53332555817045) (lf 990869989521752078) (lf 53332555817045) (lf 53332555817045)) (node (lf 1148555360443678942) (lf 9445723866517553774662) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14429642887) (lf 7822320292945868685340) (lf 14429642887) (lf 14429642887)) (node (lf 33538661785629) (lf 8781343808202534502408) (lf 33538661785629) (lf 33538661785629)) (node (lf 140752589652128) (lf 1071938082557263892) (lf 140752589652128) (lf 140752589652128)) (lf 3408153)) (node (node (lf 103914654638229) (lf 135804450734131) (lf 103914654638229) (lf 103914654638229)) (node (lf 98530627489893313900199942) (lf 6936642381429482881036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117020816129425608) (lf 7305703374689027883040) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3342687))) (node (node (node (lf 11208302727) (lf 963877535526600768) (lf 11208302727) (lf 11208302727)) (node (lf 1384615) (lf 11811577904) (lf 1384615) (lf 1384615)) (node (lf 51132995625029) (lf 8559955861018387841038) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872496543863466164280) (lf 120958896275516) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 792721505079378060) (lf 136349106503724) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1098981675520925844) (lf 1153057310265835630) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 139103322218701) (lf 9445804900524521013262) (lf 139103322218701) (lf 139103322218701)) (node (lf 8658034785) (lf 1153052355081388112) (lf 8658034785) (lf 8658034785))) (node (node (lf 101715631349897) (lf 8265042157312772997160) (lf 101715631349897) (lf 101715631349897)) (node (lf 139100905971869) (lf 8781442887394336833544) (lf 139100905971869) (lf 139100905971869)) (node (lf 15638241477) (lf 9445804903823055896596) (lf 15638241477) (lf 15638241477)) (lf 3424553)) (node (node (lf 52229017165851) (lf 1112510063367127048) (lf 52229017165851) (lf 52229017165851)) (node (lf 57729796874311) (lf 8559982881516640485388) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960551) (lf 8560172043696106668064) (lf 7449960551) (lf 7449960551)) (lf 3482023))) (node (node (node (lf 92919001325703) (lf 1135023667417153620) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402121) (lf 999902477677985843) (lf 128104447402121) (lf 128104447402121)) (node (lf 1761367) (lf 87970459942926) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 990899676335702084) (lf 2072701) (lf 2072701))) (node (node (lf 46732801155093) (lf 1144024266179592264) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639465) (lf 5460875831733246869512) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664121374) (lf 8560009907512451268628) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1157564758855778496) (lf 9445804943405474496604) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1286173) (lf 9298023803242437673012) (lf 1286173) (lf 1286173)) (node (lf 141300197728433) (lf 8560181037701221892104) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407143526599) (lf 8560136011600552755226) (lf 131407143526599) (lf 131407143526599)) (lf 3195205)) (node (node (lf 999887088878043278) (lf 1153057303689166860) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 745551) (lf 8781442889593360089100) (lf 745551) (lf 745551)) (node (lf 1657395038999347248) (lf 140748226822176) (lf 1657395038999347248) (lf 1657395038999347248)) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 136352529252472) (lf 1597575) (lf 1597575)) (node (lf 88521223381137) (lf 846761396367941658) (lf 88521223381137) (lf 88521223381137)) (node (lf 5436465167) (lf 9395896332) (lf 5436465167) (lf 5436465167)) (node (lf 8121131093) (lf 8117459201921619902512) (lf 8121131093) (lf 8121131093))) (node (node (lf 1206988891270258698) (lf 756690508969213980) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1958055) (lf 1112516664597741638) (lf 1958055) (lf 1958055)) (node (lf 6376087579) (lf 882783597659455502) (lf 6376087579) (lf 6376087579)) (node (lf 70927023726687) (lf 13288210502) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1237015) (lf 8412471988117571960860) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 8117233999950018412552) (lf 1548443) (lf 1548443)) (node (lf 70925010313249) (lf 8117450179329202356244) (lf 70925010313249) (lf 70925010313249)) (lf 3293453)) (node (node (lf 51131384569869) (lf 9150611991234194735176) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940559313576148996) (lf 8781695088973470040072) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121032777) (lf 130852219371546) (lf 8121032777) (lf 8121032777)) (lf 3408215))) (node (node (node (lf 13221601413) (lf 878307491728326696) (lf 13221601413) (lf 13221601413)) (node (lf 1306097771362959395) (lf 990879885126164512) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 6510223433) (lf 8781695091172493295628) (lf 6510223433) (lf 6510223433)) (node (lf 991351) (lf 8781641067768174051376) (lf 991351) (lf 991351))) (node (node (lf 927828394321764486) (lf 1134993977180651550) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 417811) (lf 17181892736) (lf 417811) (lf 417811)) (node (lf 53332555767837) (lf 120955809267726) (lf 53332555767837) (lf 53332555767837)) (node (lf 70927023841377) (lf 14764703824) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 18143619751945) (lf 9371846795140289593372) (lf 18143619751945) (lf 18143619751945)) (node (lf 11658630518499183001628) (lf 87970057289736) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 7181492323) (lf 127553281785876) (lf 7181492323) (lf 7181492323)) (lf 3162395)) (node (node (lf 121508719763613) (lf 1112470480947937288) (lf 121508719763613) (lf 121508719763613)) (node (lf 118210990497927) (lf 8117234002149041668108) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117020815994978472) (lf 8191147090228696973344) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3375461))) (node (node (node (lf 13355835527) (lf 1116999922857476160) (lf 13355835527) (lf 13355835527)) (node (lf 15503515783) (lf 999895880608145456) (lf 15503515783) (lf 15503515783)) (node (lf 121510330785989) (lf 6493947546356924235790) (lf 121510330785989) (lf 121510330785989)) (node (lf 9445854497302812360888) (lf 140750105870396) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1812111379) (lf 1135006071808557108) (lf 1812111379) (lf 1812111379)) (node (lf 417815) (lf 5903588682303826657288) (lf 417815) (lf 417815)) (node (lf 8265136760400524181660) (lf 7231817312605183361044) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304359002337) (lf 140752253354076) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 828746454143238280) (lf 9150611973642008690728) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581121) (lf 8560136001704948105224) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 8560009910810986151962) (lf 16443547845) (lf 16443547845)) (lf 3424565)) (node (node (lf 86441664369572064459407374) (lf 1071931486091722760) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 44535120437257) (lf 87970325725196) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718415) (lf 8117459193125526880288) (lf 17114718415) (lf 17114718415)) (lf 3375481))) (node (node (node (lf 92919001391241) (lf 1135030264486920288) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416524425) (lf 1112519962461585468) (lf 12416524425) (lf 12416524425)) (node (lf 12618104419007622332438) (lf 8781370833098833657870) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249050875) (lf 1153029265336959044) (lf 17249050875) (lf 17249050875))) (node (node (lf 83418980840614172431630340) (lf 1117015862554853472) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543129) (lf 6936615357632695353352) (lf 4362543129) (lf 4362543129)) (node (lf 140202699579599) (lf 7305703368091958116372) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227907) (lf 9445804950002544263272) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521691) (lf 9371846808334429126708) (lf 51129505521691) (lf 51129505521691)) (node (lf 141300197695649) (lf 990866690986868744) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076843046387410583718) (lf 8117450182627737239578) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162439)) (node (node (lf 18144022470681) (lf 1112492471583473678) (lf 18144022470681) (lf 18144022470681)) (node (lf 1679555) (lf 8117414146134136815628) (lf 1679555) (lf 1679555)) (node (lf 1007667) (lf 8781650066171335786528) (lf 1007667) (lf 1007667)) (lf 3506559)))) (node (node (node (node (lf 872488965) (lf 900827138058944536) (lf 872488965) (lf 872488965)) (node (lf 123705863938193) (lf 10335182874) (lf 123705863938193) (lf 123705863938193)) (node (lf 7449862223) (lf 1152998479011381260) (lf 7449862223) (lf 7449862223)) (node (lf 7852564565) (lf 11811815472) (lf 7852564565) (lf 7852564565))) (node (node (lf 112159850864772) (lf 900805697045331996) (lf 112159850864772) (lf 112159850864772)) (node (lf 1450033) (lf 122052099571763) (lf 1450033) (lf 1450033)) (node (lf 14832853147) (lf 8560172033800502018062) (lf 14832853147) (lf 14832853147)) (node (lf 141304358985967) (lf 1153030364848586822) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10268893331) (lf 963856087935975452) (lf 10268893331) (lf 10268893331)) (node (lf 16778756250) (lf 9445399573259522048008) (lf 16778756250) (lf 16778756250)) (node (lf 141302345490653) (lf 9445615752638705991700) (lf 141302345490653) (lf 141302345490653)) (lf 3244303)) (node (node (lf 121506840682651) (lf 9298276029010826690656) (lf 121506840682651) (lf 121506840682651)) (node (lf 125908377215173) (lf 7305550241306580729868) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608659625) (lf 8781641055673546145818) (lf 128108608659625) (lf 128108608659625)) (lf 3178845))) (node (node (node (lf 1105927) (lf 1116999921246863400) (lf 1105927) (lf 1105927)) (node (lf 15369412741) (lf 1112516662047604768) (lf 15369412741) (lf 15369412741)) (node (lf 14430150867) (lf 5903624714399380570126) (lf 14430150867) (lf 14430150867)) (node (lf 2040055) (lf 107764756545596) (lf 2040055) (lf 2040055))) (node (node (lf 88520417992841) (lf 1008898685172187176) (lf 88520417992841) (lf 88520417992841)) (node (lf 93091568025198314593337364) (lf 1071977664975962163) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12839492374438441861148) (lf 140747018862606) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023808577) (lf 17180917840) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10330428896601853558792) (lf 9371954881531346681884) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559221) (lf 8781370829800298774536) (lf 12953559221) (lf 12953559221)) (node (lf 1603345245998456930) (lf 8560280123490093989908) (lf 1603345245998456930) (lf 1603345245998456930)) (lf 3440927)) (node (node (lf 121508719730829) (lf 792708304630841352) (lf 121508719730829) (lf 121508719730829)) (node (lf 7896134315035445444742) (lf 6493947545257412608012) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980418765) (lf 103364830920736) (lf 16980418765) (lf 16980418765)) (lf 3359079))) (node (node (node (lf 1122313) (lf 963880284506996808) (lf 1122313) (lf 1122313)) (node (lf 10920940896786848227366) (lf 891816085010481203) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 121510330671253) (lf 84671925010446) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523849851) (lf 891820483728162884) (lf 8523849851) (lf 8523849851))) (node (node (lf 14161191059) (lf 1135012668878323776) (lf 14161191059) (lf 14161191059)) (node (lf 1515671) (lf 7305541231908302716936) (lf 1515671) (lf 1515671)) (node (lf 9298167940976408625308) (lf 8559982885914686996500) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304358772929) (lf 130857453863016) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10404098780955983101962) (lf 1135006070465789996) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 70922862469153) (lf 107761266884616) (lf 70922862469153) (lf 70922862469153)) (node (lf 1892455) (lf 96767358402586) (lf 1892455) (lf 1892455)) (lf 3277117)) (node (node (lf 88521357582479) (lf 1112496869495832588) (lf 88521357582479) (lf 88521357582479)) (node (lf 110514274869385) (lf 8781370831999322030092) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944113) (lf 10738073632) (lf 7449944113) (lf 7449944113)) (lf 3506553))) (node (node (node (lf 6198790635083801870468) (lf 1135032463510175844) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521225897) (lf 1112511166905303108) (lf 128105521225897) (lf 128105521225897)) (node (lf 122609976533143) (lf 96766553096206) (lf 122609976533143) (lf 122609976533143)) (node (lf 139105067049149) (lf 130855037943876) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 99516339626131) (lf 1135043455203901560) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639513) (lf 8117206978352254140424) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161129118) (lf 8191147083631627206676) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3547567)) (node (node (lf 33537051025421) (lf 9150593972437638709312) (lf 33537051025421) (lf 33537051025421)) (node (lf 1153027620096901280) (lf 120955406614536) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 7047274597) (lf 9445615755937240875034) (lf 7047274597) (lf 7047274597)) (lf 3162443)) (node (node (lf 53328528777241) (lf 1112511163281424398) (lf 53328528777241) (lf 53328528777241)) (node (lf 1794243) (lf 882782498147827724) (lf 1794243) (lf 1794243)) (node (lf 111830139851395718072385586) (lf 9445804910420125663264) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 107213659177000))))) (node (node (node (node (node (lf 155655) (lf 109964250185800) (lf 155655) (lf 155655)) (node (lf 123705863954589) (lf 846758097833058324) (lf 123705863954589) (lf 123705863954589)) (node (lf 1810637) (lf 8781532961585907662860) (lf 1810637) (lf 1810637)) (node (lf 2056439) (lf 107763951239216) (lf 2056439) (lf 2056439))) (node (node (lf 7379454317793767399556) (lf 1144050657881211000) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1450151) (lf 13288128563) (lf 1450151) (lf 1450151)) (node (lf 9076798001593970114710) (lf 7231970431693979353102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224522429) (lf 9445723865418042146884) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 117110136348821) (lf 7822320290746845429784) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526441) (lf 5682263782215928414216) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329693) (lf 103364025614356) (lf 70925010329693) (lf 70925010329693)) (lf 3211529)) (node (node (lf 51129505521685) (lf 9372081002112122585152) (lf 51129505521685) (lf 51129505521685)) (node (lf 1614019) (lf 8191345235418162102280) (lf 1614019) (lf 1614019)) (node (lf 7047274537) (lf 990876586591518746) (lf 7047274537) (lf 7047274537)) (lf 3244369))) (node (node (node (lf 4630683653) (lf 1035935127148740636) (lf 4630683653) (lf 4630683653)) (node (lf 123708011454609) (lf 792721498770374688) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893165199) (lf 140746884644876) (lf 13893165199) (lf 13893165199)) (node (lf 16712114357) (lf 120958090969136) (lf 16712114357) (lf 16712114357))) (node (node (lf 9961593097067773902854) (lf 1035913685866692636) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12953460905) (lf 14764703795) (lf 12953460905) (lf 12953460905)) (node (lf 16846119067) (lf 8560181040999756775438) (lf 16846119067) (lf 16846119067)) (node (lf 1153061709118619886) (lf 140750776959046) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 14429642899) (lf 7896071240443822080028) (lf 14429642899) (lf 14429642899)) (node (lf 35738221912093) (lf 8117261021547782684680) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709958095008) (lf 9932767252) (lf 123709958095008) (lf 123709958095008)) (lf 3277077)) (node (node (lf 121506572230797) (lf 135802974158899) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 9445372553860781031436) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 9445777885523826507802) (lf 136904835899561) (lf 136904835899561)) (lf 3162463))) (node (node (node (lf 79187223900077411688054791) (lf 900827139937992756) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 15302295684) (lf 1112497971423395888) (lf 15302295684) (lf 15302295684)) (node (lf 14698569875) (lf 81373390077966) (lf 14698569875) (lf 14698569875)) (node (lf 13872528070710259515496) (lf 8560181066288524214332) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 97317584773257) (lf 109960827043884) (lf 97317584773257) (lf 97317584773257)) (node (lf 12685058197) (lf 1153057309192093790) (lf 12685058197) (lf 12685058197)) (node (lf 123709890928845) (lf 8781650056275731136526) (lf 123709890928845) (lf 123709890928845)) (node (lf 8658067553) (lf 1153043558988234832) (lf 8658067553) (lf 8658067553))) (node (node (lf 88520954912905) (lf 7379508364282998194206) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115557138589) (lf 96766150443016) (lf 106115557138589) (lf 106115557138589)) (node (lf 1876195) (lf 9445732846229017837588) (lf 1876195) (lf 1876195)) (lf 3391779)) (node (node (lf 8117414157133615890572) (lf 9127223304) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 44535120453701) (lf 84671790792716) (lf 44535120453701) (lf 44535120453701)) (node (lf 16913301708) (lf 107762877497376) (lf 16913301708) (lf 16913301708)) (lf 3285391))) (node (node (node (lf 9740205152083657170948) (lf 1135017070347386952) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15637749927) (lf 16577429564) (lf 15637749927) (lf 15637749927)) (node (lf 1098995421161226388) (lf 6936696425724523053070) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114816731) (lf 8781541999571487998020) (lf 17114816731) (lf 17114816731))) (node (node (lf 1220629) (lf 1035937875122503752) (lf 1220629) (lf 1220629)) (node (lf 135252279607446) (lf 8559919828922833928200) (lf 135252279607446) (lf 135252279607446)) (node (lf 69825364418591) (lf 720657309608706068) (lf 69825364418591) (lf 69825364418591)) (node (lf 1157564759124410592) (lf 9445732885811436437596) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 10537361555) (lf 1135030259721961516) (lf 10537361555) (lf 10537361555)) (node (lf 106115557171361) (lf 9445615746041636225032) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108608643271) (lf 7231970438291049119770) (lf 128108608643271) (lf 128108608643271)) (lf 3522881)) (node (node (lf 122606218043535) (lf 1112511163147206668) (lf 122606218043535) (lf 122606218043535)) (node (lf 1044945627757707400) (lf 96766418878476) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8657903665) (lf 122056528871456) (lf 8657903665) (lf 8657903665)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 123158389719136) (lf 1204357) (lf 1204357)) (node (lf 106113677910161) (lf 990873288056397844) (lf 106113677910161) (lf 106113677910161)) (node (lf 5436465223) (lf 8191246158425383026700) (lf 5436465223) (lf 5436465223)) (node (lf 1126035163149254866) (lf 8781532981377116962864) (lf 1126035163149254866) (lf 1126035163149254866))) (node (node (lf 1155085) (lf 864774701003046936) (lf 1155085) (lf 1155085)) (node (lf 16040468647) (lf 999907975236206643) (lf 16040468647) (lf 16040468647)) (node (lf 8255152219) (lf 8191201123528620867598) (lf 8255152219) (lf 8255152219)) (node (lf 16980353213) (lf 8781695121958818873412) (lf 16980353213) (lf 16980353213))) (node (node (lf 7822230218758660702340) (lf 8264852999531353325596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622825) (lf 7305577260705321746440) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329633) (lf 7305793440084505690132) (lf 70925010329633) (lf 70925010329633)) (lf 3195149)) (node (node (lf 33537050976269) (lf 9150593976835685220424) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 8560289124092278980616) (lf 1613893) (lf 1613893)) (node (lf 7047258153) (lf 1153006175592775706) (lf 7047258153) (lf 7047258153)) (lf 3391829))) (node (node (node (lf 13221568645) (lf 963877533244899358) (lf 13221568645) (lf 13221568645)) (node (lf 8265006124671624773776) (lf 891800691847618592) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1071978770998018190) (lf 9445723834631716569100) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443547861) (lf 140749300564016) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671497359) (lf 900806796556959774) (lf 10671497359) (lf 10671497359)) (node (lf 105564995911824) (lf 15570108467) (lf 105564995911824) (lf 105564995911824)) (node (lf 53332555816989) (lf 1044913185855504398) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 8560289158177139441734) (lf 2105473) (lf 2105473))) (node (node (lf 7895918115861830975622) (lf 8265042150715703230492) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570810925) (lf 9445426594857286320136) (lf 68723570810925) (lf 68723570810925)) (node (lf 6913040483) (lf 1153002877057892372) (lf 6913040483) (lf 6913040483)) (lf 3473689)) (node (node (lf 121506840682645) (lf 1112466082901360648) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217785703672605851654) (lf 7231790286609372577804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425576) (lf 792721500716531744) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3375457))) (node (node (node (lf 13355786375) (lf 1008913531800387648) (lf 13355786375) (lf 13355786375)) (node (lf 15503532199) (lf 11812134960) (lf 15503532199) (lf 15503532199)) (node (lf 64327672045637) (lf 8781316789903305113614) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259417144) (lf 122058407919676) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 792721505079378056) (lf 138548129792044) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 466995) (lf 5239505895649074839560) (lf 466995) (lf 466995)) (node (lf 139103322218653) (lf 5903651739295679725588) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034753) (lf 122060555403356) (lf 8658034753) (lf 8658034753))) (node (node (lf 6789122479188201341064) (lf 8412616109902717845544) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1135012671898681500) (lf 7231970428395444469768) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1908965) (lf 6936696432321592819738) (lf 1908965) (lf 1908965)) (lf 3457321)) (node (node (lf 52229017165839) (lf 999873890375589896) (lf 52229017165839) (lf 52229017165839)) (node (lf 44535120453641) (lf 9445426597056309575692) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523735147) (lf 8781532972581023940640) (lf 8523735147) (lf 8523735147)) (lf 3391859))) (node (node (node (lf 110511187370119) (lf 1008923977362178134) (lf 110511187370119) (lf 110511187370119)) (node (lf 12416589993) (lf 1044938474622779443) (lf 12416589993) (lf 12416589993)) (node (lf 52232641470535) (lf 8117288046444081840142) (lf 52232641470535) (lf 52232641470535)) (node (lf 70926889361469) (lf 999906875724660804) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 46732801187861) (lf 1008923973939626070) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639449) (lf 5682236760618164142088) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862871) (lf 8781370836397368541204) (lf 140202833862871) (lf 140202833862871)) (node (lf 1157563659344150720) (lf 8781695136252470034526) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 18143888236565) (lf 7822320306140008218676) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197728417) (lf 8781541966586139164680) (lf 141300197728417) (lf 141300197728417)) (node (lf 131407143297191) (lf 8781496940485470027802) (lf 131407143297191) (lf 131407143297191)) (lf 3227973)) (node (node (lf 999887088878010510) (lf 1112470481350590478) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 647179) (lf 7231970430594467725324) (lf 647179) (lf 647179)) (node (lf 1007733) (lf 8560280130087163756576) (lf 1007733) (lf 1007733)) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 139651064135806) (lf 1597587) (lf 1597587)) (node (lf 106113677893785) (lf 1112492472388780058) (lf 106113677893785) (lf 106113677893785)) (node (lf 6375989319) (lf 990868890010124300) (lf 6375989319) (lf 6375989319)) (node (lf 8121131061) (lf 8191246178216592326704) (lf 8121131061) (lf 8121131061))) (node (node (lf 9887652997285959254020) (lf 85771571003420) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1958031) (lf 655411) (lf 1958031) (lf 1958031)) (node (lf 14967087323) (lf 107761669537806) (lf 14967087323) (lf 14967087323)) (node (lf 115457138711704186634747966) (lf 990900775847329862) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 2080579607) (lf 8486258964412544385052) (lf 2080579607) (lf 2080579607)) (node (lf 2056381) (lf 8191020976244990836744) (lf 2056381) (lf 2056381)) (node (lf 70925010214945) (lf 8191237155624174780436) (lf 70925010214945) (lf 70925010214945)) (lf 3326221)) (node (node (lf 88521223397525) (lf 9150620998433449492552) (lf 88521223397525) (lf 88521223397525)) (node (lf 97926681115941660810297348) (lf 9445777875628221857800) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121032745) (lf 140747824168986) (lf 8121032745) (lf 8121032745)) (lf 3424599))) (node (node (node (lf 1220741) (lf 900827139132686376) (lf 1220741) (lf 1220741)) (node (lf 12148088965) (lf 1112510064977739808) (lf 12148088965) (lf 12148088965)) (node (lf 1513262256791076936) (lf 9445777877827245113356) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1040503) (lf 8781650074967428808752) (lf 1040503) (lf 1040503))) (node (node (lf 79724190736521) (lf 1144001176435408926) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 1112511168515915868) (lf 1482805) (lf 1482805)) (node (lf 68725718556701) (lf 122055320911886) (lf 68725718556701) (lf 68725718556701)) (node (lf 70927023841345) (lf 14898937936) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 31337759285257) (lf 8265105201110486532124) (lf 31337759285257) (lf 31337759285257)) (node (lf 11658900736126696718364) (lf 8117288043145546956808) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15504023779) (lf 130851816718356) (lf 15504023779) (lf 15504023779)) (lf 3195163)) (node (node (lf 103914386137229) (lf 693629112828510216) (lf 103914386137229) (lf 103914386137229)) (node (lf 127008023109831) (lf 8559955859918876213260) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960547) (lf 8560081971703559094304) (lf 7449960547) (lf 7449960547)) (lf 3391845))) (node (node (node (lf 13355901063) (lf 1135014321366990912) (lf 13355901063) (lf 13355901063)) (node (lf 1384489) (lf 1044931877552939056) (lf 1384489) (lf 1384489)) (node (lf 121510330785941) (lf 6936669404126758780942) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058410315284664) (lf 8560280145480326545468) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 82814444134824463330082835) (lf 900825488254632000) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 516135) (lf 6493884492663606050824) (lf 516135) (lf 516135)) (node (lf 9298167940976811344028) (lf 693635711844433940) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304359002305) (lf 127558247841886) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 828750302635278472) (lf 9150620980841263448104) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738221944865) (lf 8781496930589865377800) (lf 35738221944865) (lf 35738221944865)) (node (lf 2007269) (lf 7231916395095520575514) (lf 2007269) (lf 2007269)) (lf 3473717)) (node (node (lf 88521357615255) (lf 1153057303420731400) (lf 88521357615255) (lf 88521357615255)) (node (lf 57729259970569) (lf 8117288045344570212364) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654017630414) (lf 8191246169420499304480) (lf 139654017630414) (lf 139654017630414)) (lf 3408249))) (node (node (node (lf 110511187435657) (lf 1144037463741677664) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637881001) (lf 1112497972765573188) (lf 15637881001) (lf 15637881001)) (node (lf 122609976631495) (lf 9445453619753585475598) (lf 122609976631495) (lf 122609976631495)) (node (lf 141304224768221) (lf 120959433146436) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 83418980840616371454885892) (lf 1135030261064368224) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120705081) (lf 7231763262812585050120) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161194702) (lf 792714903646765076) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3252619)) (node (node (lf 15944730714125) (lf 9298167918430513791028) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197630113) (lf 1044909887320621064) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266164902) (lf 8191237158922709663770) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211591)) (node (node (lf 53328528793629) (lf 1112496869630050318) (lf 53328528793629) (lf 53328528793629)) (node (lf 1794253) (lf 8560136003903971360780) (lf 1794253) (lf 1794253)) (node (lf 811091) (lf 9445732852826087604256) (lf 811091) (lf 811091)) (lf 107212585435160)))) (node (node (node (node (lf 1409359877) (lf 1008913529116033048) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454621) (lf 16577151002) (lf 123708011454621) (lf 123708011454621)) (node (lf 6375989263) (lf 120955675049996) (lf 6375989263) (lf 6375989263)) (node (lf 7852564533) (lf 990888681219424304) (lf 7852564533) (lf 7852564533))) (node (node (lf 112160656195725) (lf 954848892573876252) (lf 112160656195725) (lf 112160656195725)) (node (lf 35737416605737) (lf 135804584968272) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967070931) (lf 8781532962685419290638) (lf 14967070931) (lf 14967070931)) (node (lf 141304358985951) (lf 120959567364166) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10671562903) (lf 1144000075715149852) (lf 10671562903) (lf 10671562903)) (node (lf 1548349) (lf 6936669400828223897608) (lf 1548349) (lf 1548349)) (node (lf 123710025212065) (lf 891794095449096212) (lf 123710025212065) (lf 123710025212065)) (lf 3260687)) (node (node (lf 86322065875085) (lf 9372063005305799114848) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172896167502018) (lf 639588118269378572) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835915977) (lf 9445723842328297963546) (lf 136904835915977) (lf 136904835915977)) (lf 3195229))) (node (node (node (lf 1006706695) (lf 1135014319756378152) (lf 1006706695) (lf 1006706695)) (node (lf 12080971908) (lf 1153057305031344160) (lf 12080971908) (lf 12080971908)) (node (lf 14698586323) (lf 6493920524759159963662) (lf 14698586323) (lf 14698586323)) (node (lf 2089207) (lf 8560172059089269456956) (lf 2089207) (lf 2089207))) (node (node (lf 97317584773263) (lf 1026913083681701928) (lf 97317584773263) (lf 97317584773263)) (node (lf 11363716797751741530132) (lf 1153042459476590643) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12839492372788973043740) (lf 8191345238716696985614) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658083937) (lf 1044956066809086032) (lf 8658083937) (lf 8658083937))) (node (node (lf 10330428900450345598984) (lf 9150620974244193681436) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980123837) (lf 9445453616455050592264) (lf 16980123837) (lf 16980123837)) (node (lf 1603338648727339076) (lf 8781641052375011262484) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3178785)) (node (node (lf 8117288054694580748428) (lf 846751500763291656) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486430125394151096454) (lf 6936669403027247153164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16913301708) (lf 8117414157129253093408) (lf 16913301708) (lf 16913301708)) (lf 3408231))) (node (node (node (lf 40134926082057) (lf 1008916280780783688) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920940896786378440712) (lf 1112497972228702268) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 134704470204565) (lf 8191048001141289992206) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615723) (lf 108864805060676) (lf 8389615723) (lf 8389615723))) (node (node (lf 10403111059) (lf 1144019868133081152) (lf 10403111059) (lf 10403111059)) (node (lf 2023609) (lf 630578719991365640) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 9445426601454356086804) (lf 1826911) (lf 1826911)) (node (lf 141304224751841) (lf 140753058660456) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 85232590831888008332066826) (lf 1008911876090232876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96718788228421268288241712) (lf 8117450172732132589576) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 57731273482311) (lf 8117360110635189665818) (lf 57731273482311) (lf 57731273482311)) (lf 3309885)) (node (node (lf 122606352326807) (lf 1112497969007476748) (lf 122606352326807) (lf 122606352326807)) (node (lf 128106595147913) (lf 9445453618654073847820) (lf 128106595147913) (lf 128106595147913)) (node (lf 8657952849) (lf 990879885126402080) (lf 8657952849) (lf 8657952849)) (lf 3539321))) (node (node (node (lf 7379382255801213173892) (lf 1117019164512288870) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289417) (lf 1112516664463523908) (lf 128104984289417) (lf 128104984289417)) (node (lf 1108007568553951430) (lf 8117360104038119899150) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249050869) (lf 140750642741316) (lf 17249050869) (lf 17249050869))) (node (node (lf 117110136283283) (lf 1144050654458658936) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 8190993954647226564616) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918370892693662) (lf 8560081965106489327636) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3358983)) (node (node (lf 51129237069837) (lf 9298167925027583557696) (lf 51129237069837) (lf 51129237069837)) (node (lf 1153027620096835744) (lf 122054918258696) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 66527500755045) (lf 891797393983979546) (lf 66527500755045) (lf 66527500755045)) (lf 3195211)) (node (node (lf 10625756950164884652056) (lf 1112516660839645198) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 119860593524930) (lf 107761535320076) (lf 119860593524930) (lf 119860593524930)) (node (lf 2023669) (lf 7305757426680649449520) (lf 2023669) (lf 2023669)) (lf 13087408172))))) (node (node (node (node (node (lf 548883) (lf 116561319952468) (lf 548883) (lf 548883)) (node (lf 88521357598865) (lf 1112496870032703508) (lf 88521357598865) (lf 88521357598865)) (node (lf 14832738445) (lf 9445615748240659480588) (lf 14832738445) (lf 14832738445)) (node (lf 2023635) (lf 8117450194722365145136) (lf 2023635) (lf 2023635))) (node (node (lf 106507) (lf 1144052856904466556) (lf 106507) (lf 106507)) (node (lf 1450127) (lf 16577511494) (lf 1450127) (lf 1450127)) (node (lf 1794139) (lf 7305757407988951777294) (lf 1794139) (lf 1794139)) (node (lf 16980549853) (lf 8560289157077627813956) (lf 16980549853) (lf 16980549853))) (node (node (lf 6641530511650192507012) (lf 711654505984540700) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526425) (lf 5903624711100845686792) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051105) (lf 8117414150532183326740) (lf 53332690051105) (lf 53332690051105)) (lf 3227913)) (node (node (lf 33537319477261) (lf 8265096218100487585864) (lf 33537319477261) (lf 33537319477261)) (node (lf 1630403) (lf 8560280116893024223240) (lf 1630403) (lf 1630403)) (node (lf 66527500754985) (lf 999883785980477466) (lf 66527500754985) (lf 66527500754985)) (lf 3260753))) (node (node (node (lf 9463472261) (lf 1144021518205829148) (lf 9463472261) (lf 9463472261)) (node (lf 7084274890716363292816) (lf 1112485875721568288) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 16040845519) (lf 8191345237617185357836) (lf 16040845519) (lf 16040845519)) (node (lf 16980549861) (lf 122057602613296) (lf 16980549861) (lf 16980549861))) (node (node (lf 1216014781350232070) (lf 1116978479159509020) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 11879653521) (lf 16577691740) (lf 11879653521) (lf 11879653521)) (node (lf 9224371956933029675162) (lf 9445624756539425865742) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153061709118619870) (lf 8560280150977884684358) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 10671546503) (lf 8265006121918684200988) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311917) (lf 8191047997842755108872) (lf 68723839311917) (lf 68723839311917)) (node (lf 1153045214564941984) (lf 990873288056635412) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326229)) (node (node (lf 121508719730843) (lf 16576544819) (lf 121508719730843) (lf 121508719730843)) (node (lf 56630687899719) (lf 5682263784414951669772) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474212521) (lf 9445804907121590779930) (lf 128108474212521) (lf 128108474212521)) (lf 3211615))) (node (node (node (lf 9597689991) (lf 900827140743299136) (lf 9597689991) (lf 9597689991)) (node (lf 2751782947) (lf 96762392371248) (lf 2751782947) (lf 2751782947)) (node (lf 8043744303020015894674) (lf 8117234003248553295886) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 113643749955258445950943288) (lf 8781541995173441486908) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 720655664502898824) (lf 123154966773804) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443220149) (lf 1112519965414375528) (lf 16443220149) (lf 16443220149)) (node (lf 139103322218709) (lf 8781695092272004923406) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067521) (lf 1071984262045827152) (lf 8658067521) (lf 8658067521))) (node (node (lf 101715631349909) (lf 9371954882630858309662) (lf 101715631349909) (lf 101715631349909)) (node (lf 139101174472885) (lf 8117360100739585015816) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789637) (lf 8781695095570539806740) (lf 15369789637) (lf 15369789637)) (lf 3375401)) (node (node (lf 1302559) (lf 16577003528) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 8117261023746805940236) (lf 57729259987013) (lf 57729259987013)) (node (lf 16913301708) (lf 8117450185926272122912) (lf 16913301708) (lf 16913301708)) (lf 3441009))) (node (node (node (lf 92918464454791) (lf 1144024269602144328) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318121824393) (lf 990895278289027123) (lf 97318121824393) (lf 97318121824393)) (node (lf 9003002017000365523092) (lf 7231844330904412749838) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089211) (lf 9445624786226239815748) (lf 2089211) (lf 2089211))) (node (node (lf 46730922074131) (lf 1117002668415320136) (lf 46730922074131) (lf 46730922074131)) (node (lf 1515577) (lf 8781280757807751200776) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664186958) (lf 8117288049742616723476) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1157564759124410560) (lf 8781695135152958406748) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 14698143899) (lf 1144050653250650156) (lf 14698143899) (lf 14698143899)) (node (lf 141300197728441) (lf 108860778528776) (lf 141300197728441) (lf 141300197728441)) (node (lf 131407277777095) (lf 103364428267546) (lf 131407277777095) (lf 131407277777095)) (lf 3547567)) (node (node (lf 720663361889681550) (lf 1044912086343639052) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 127556839325832) (lf 8117360102938608271372) (lf 127556839325832) (lf 127556839325832)) (node (lf 7047094321) (lf 127554087092256) (lf 7047094321) (lf 7047094321)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 125357412974692) (lf 1597573) (lf 1597573)) (node (lf 123705863954577) (lf 720660606197432346) (lf 123705863954577) (lf 123705863954577)) (node (lf 6376005711) (lf 8560181039900245147660) (lf 6376005711) (lf 6376005711)) (node (lf 8389599349) (lf 891809488611885104) (lf 8389599349) (lf 8389599349))) (node (node (lf 1206980094170578948) (lf 900803498022076440) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16040468623) (lf 1112511167039520838) (lf 16040468623) (lf 16040468623)) (node (lf 6241869851) (lf 8560136005003482988558) (lf 6241869851) (lf 6241869851)) (node (lf 9445872513900345000124) (lf 9445777908613570691140) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7822230220957683957892) (lf 9371657643955939688476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622809) (lf 666607517010395144) (lf 16711622809) (lf 16711622809)) (node (lf 70925010313297) (lf 882786896194338836) (lf 70925010313297) (lf 70925010313297)) (lf 3244301)) (node (node (lf 51129237020685) (lf 9298167929425630068808) (lf 51129237020685) (lf 51129237020685)) (node (lf 55531042054213) (lf 8781650052977196253192) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 120956614574106) (lf 66527500738633) (lf 66527500738633)) (lf 3473749))) (node (node (node (lf 10000375941) (lf 1008913529518686238) (lf 10000375941) (lf 10000375941)) (node (lf 8265006124671624741008) (lf 87966299349024) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5436465225) (lf 8560289126291302236172) (lf 5436465225) (lf 5436465225)) (node (lf 16443547829) (lf 8191345257408394657840) (lf 16443547829) (lf 16443547829))) (node (node (lf 113810124972175) (lf 963857191340261406) (lf 113810124972175) (lf 113810124972175)) (node (lf 434227) (lf 16577790056) (lf 434227) (lf 434227)) (node (lf 51133398294557) (lf 1071934784022380558) (lf 51133398294557) (lf 51133398294557)) (node (lf 70927023841401) (lf 9445732873716808532038) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1253401) (lf 8412616103305648078876) (lf 1253401) (lf 1253401)) (node (lf 68723570810909) (lf 6493974564656153624584) (lf 68723570810909) (lf 68723570810909)) (node (lf 7181475939) (lf 120956211920916) (lf 7181475939) (lf 7181475939)) (lf 3490073)) (node (node (lf 103914654638221) (lf 639585921863368712) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217821732469624815622) (lf 666609716033650700) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 96767761055776) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 1026927930309902400) (lf 10134610055) (lf 10134610055)) (node (lf 1368199) (lf 990888681219186736) (lf 1368199) (lf 1368199)) (node (lf 51132995510293) (lf 9445399576558056931342) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956185273) (lf 127555966140476) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 792721505079361672) (lf 900818891184865332) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 516147) (lf 5460866824533992112136) (lf 516147) (lf 516147)) (node (lf 139103053717661) (lf 6493947549655459119124) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657838145) (lf 127558113624156) (lf 8657838145) (lf 8657838145))) (node (node (lf 720660063086346376) (lf 8486403086197690269736) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8523358271) (lf 103363220307976) (lf 8523358271) (lf 8523358271)) (node (lf 16443580645) (lf 87971265249306) (lf 16443580645) (lf 16443580645)) (lf 3506473)) (node (node (lf 52228882915343) (lf 1044909887320383496) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259986953) (lf 6936696424625011425292) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523735143) (lf 9445615759235775758368) (lf 8523735143) (lf 8523735143)) (lf 3473779))) (node (node (node (lf 110512261111943) (lf 1144031966183538774) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879653513) (lf 1112516663926652988) (lf 11879653513) (lf 11879653513)) (node (lf 52232641372183) (lf 8191075022739054264334) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727329235005) (lf 1044942872669454404) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 83417800140907063963435012) (lf 1144031962760986710) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120639541) (lf 5903597689503081414664) (lf 8120639541) (lf 8120639541)) (node (lf 123710025097375) (lf 9445453623052120358932) (lf 123710025097375) (lf 123710025097375)) (node (lf 3162371) (lf 9445777922907221852254) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236557) (lf 8265042163909842763828) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288670369) (lf 9445624753240890982408) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266394310) (lf 882790194729222170) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260741)) (node (node (lf 999886538786652302) (lf 1112477078420455438) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12175328519692063621130) (lf 7305757406889440149516) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 958563) (lf 8781641058972081029152) (lf 958563) (lf 958563)) (lf 3441023)))) (node (node (node (node (lf 106662426886276) (lf 878287699444989976) (lf 106662426886276) (lf 106662426886276)) (node (lf 123705863938201) (lf 891797393312735258) (lf 123705863938201) (lf 123705863938201)) (node (lf 7449731143) (lf 1044912086343876620) (lf 7449731143) (lf 7449731143)) (node (lf 8389566565) (lf 8560181059691454447664) (lf 8389566565) (lf 8389566565))) (node (node (lf 85771571798148) (lf 810733704497758236) (lf 85771571798148) (lf 85771571798148)) (node (lf 16040386703) (lf 2023504) (lf 16040386703) (lf 16040386703)) (node (lf 14832853203) (lf 8117450176030667472910) (lf 14832853203) (lf 14832853203)) (node (lf 115457138711704186634616894) (lf 1044943972181082182) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 5838675991) (lf 9150341751067296202780) (lf 5838675991) (lf 5838675991)) (node (lf 16845873307) (lf 8559955857719852957704) (lf 16845873307) (lf 16845873307)) (node (lf 12987084341976450695200) (lf 8560172037099036901396) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3162383)) (node (node (lf 88521223397517) (lf 9150593983432754987092) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953940565910645915652) (lf 9445804897225986129928) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047028777) (lf 8191345245313766752282) (lf 7047028777) (lf 7047028777)) (lf 3473751))) (node (node (node (lf 13221666949) (lf 1026927928699289640) (lf 13221666949) (lf 13221666949)) (node (lf 15369412777) (lf 1112511164489383968) (lf 15369412777) (lf 15369412777)) (node (lf 5839167571) (lf 9445804899425009385484) (lf 5839167571) (lf 5839167571)) (node (lf 974951) (lf 8781695110963702595632) (lf 974951) (lf 974951))) (node (node (lf 88520417992845) (lf 92368640770088) (lf 88520417992845) (lf 88520417992845)) (node (lf 33538930286613) (lf 1044956066809086003) (lf 33538930286613) (lf 33538930286613)) (node (lf 12839492374438441861204) (lf 127552879132686) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658083961) (lf 15570108496) (lf 8658083961) (lf 8658083961))) (node (node (lf 31338296188937) (lf 9371909845535072895004) (lf 31338296188937) (lf 31338296188937)) (node (lf 11658900736126696652828) (lf 8191075019440519381000) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 126459139875010) (lf 140747421515796) (lf 126459139875010) (lf 126459139875010)) (lf 3277083)) (node (node (lf 121506572181645) (lf 1112473779482869768) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023044231) (lf 9445399575458545303564) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255299691) (lf 8781442900588476366880) (lf 8255299691) (lf 8255299691)) (lf 3424613))) (node (node (node (lf 13356032135) (lf 1144021520621748288) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663433) (lf 1112516663121346608) (lf 26940786663433) (lf 26940786663433)) (node (lf 117112149942421) (lf 7231817309306648477710) (lf 117112149942421) (lf 117112149942421)) (node (lf 1121531563521933496) (lf 8781641074365243818044) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10134659219) (lf 1008911879311720512) (lf 10134659219) (lf 10134659219)) (node (lf 319511) (lf 6936606350433440595976) (lf 319511) (lf 319511)) (node (lf 9298167940976811278492) (lf 84672327663636) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304358969569) (lf 130856782774366) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 828750302635262088) (lf 864790088797028396) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 70922862567473) (lf 7305793433487435923464) (lf 70922862567473) (lf 70922862567473)) (node (lf 1876165) (lf 7305703371390492999706) (lf 1876165) (lf 1876165)) (lf 3522869)) (node (node (lf 88521357615247) (lf 1112477078286237708) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729796874249) (lf 8191075021639542636556) (lf 57729796874249) (lf 57729796874249)) (node (lf 8657952873) (lf 8560181050895361425440) (lf 8657952873) (lf 8657952873)) (lf 3424633))) (node (node (node (lf 110512261177481) (lf 1035953271707844708) (lf 110512261177481) (lf 110512261177481)) (node (lf 15637749897) (lf 16577495108) (lf 15637749897) (lf 15637749897)) (node (lf 122609976631447) (lf 7231916388498450808846) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980599005) (lf 122058944790596) (lf 16980599005) (lf 16980599005))) (node (node (lf 83418980840616371656237060) (lf 1144037460319125600) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825541145) (lf 7305550239107557474312) (lf 3825541145) (lf 3825541145)) (node (lf 8265145767599913156766) (lf 96766955749396) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326211)) (node (node (lf 33537051025429) (lf 7822320312737077985344) (lf 33537051025429) (lf 33537051025429)) (node (lf 869298094524989600) (lf 1071931485487497224) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9076870067985174806694) (lf 8560172040397571784730) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227975)) (node (node (lf 35736342749209) (lf 9529876494) (lf 35736342749209) (lf 35736342749209)) (node (lf 1695939) (lf 8781496932788888633356) (lf 1695939) (lf 1695939)) (node (lf 811059) (lf 8781695102167609573408) (lf 811059) (lf 811059)) (lf 107212853870620)))) (node (node (node (node (lf 4630585349) (lf 878307490923020316) (lf 4630585349) (lf 4630585349)) (node (lf 106113677861009) (lf 990876586591281178) (lf 106113677861009) (lf 106113677861009)) (node (lf 7449731087) (lf 122055186694156) (lf 7449731087) (lf 7449731087)) (node (lf 16980582645) (lf 999895880608383024) (lf 16980582645) (lf 16980582645))) (node (node (lf 112160656171140) (lf 963856091828633628) (lf 112160656171140) (lf 112160656171140)) (node (lf 3288703017) (lf 135805256138832) (lf 3288703017) (lf 3288703017)) (node (lf 16846151899) (lf 9445615749340171108366) (lf 16846151899) (lf 16846151899)) (node (lf 141304358887647) (lf 122059079008326) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10268893319) (lf 7379508363183486566428) (lf 10268893319) (lf 10268893319)) (node (lf 35738221977645) (lf 7231817306008113594376) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345490593) (lf 108861583835156) (lf 141302345490593) (lf 141302345490593)) (lf 3326223)) (node (node (lf 103914386186389) (lf 9372081032898448162936) (lf 103914386186389) (lf 103914386186389)) (node (lf 7822338331541218279556) (lf 78074720927756) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835915945) (lf 8781650062872800903194) (lf 136904835915945) (lf 136904835915945)) (lf 3244381))) (node (node (node (lf 4764803079) (lf 107215269134380) (lf 4764803079) (lf 4764803079)) (node (lf 15302295720) (lf 846773490995847216) (lf 15302295720) (lf 15302295720)) (node (lf 14295916691) (lf 6936642382528994508814) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 8781532987974186729532) (lf 2023655) (lf 2023655))) (node (node (lf 88520417976457) (lf 1116985076229275688) (lf 88520417976457) (lf 88520417976457)) (node (lf 12685090997) (lf 1153057309057876060) (lf 12685090997) (lf 12685090997)) (node (lf 12839492374438441811996) (lf 8560280120191559106574) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8658083905) (lf 1071977664975962192) (lf 8658083905) (lf 8658083905))) (node (node (lf 88520954929301) (lf 9298275991627431346204) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685058205) (lf 7231916385199915925512) (lf 12685058205) (lf 12685058205)) (node (lf 1603345245998456900) (lf 9445723839029763080212) (lf 1603345245998456900) (lf 1603345245998456900)) (lf 3211553)) (node (node (lf 8117414157133615939732) (lf 1112496869227397128) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8486466154191170060422) (lf 7231817308207136849932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2064612) (lf 8560136014899087638560) (lf 2064612) (lf 2064612)) (lf 3424615))) (node (node (node (lf 9740205143286557491204) (lf 1026930679290298440) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 89464347826477860678582280) (lf 103359462211635) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1098999269653364932) (lf 8559982882616152113166) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114833147) (lf 8117459212916736180292) (lf 17114833147) (lf 17114833147))) (node (node (lf 14161207443) (lf 954873081829687368) (lf 14161207443) (lf 14161207443)) (node (lf 1368215) (lf 76974940848136) (lf 1368215) (lf 1368215)) (node (lf 69825498701911) (lf 6493974571253223391252) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224751809) (lf 140753461313646) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10404368998033204142090) (lf 1135012667535654956) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 96718788228421268288241696) (lf 8191237149027105013768) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 61029942616135) (lf 8191147086930162090010) (lf 61029942616135) (lf 61029942616135)) (lf 3350935)) (node (node (lf 122606352326799) (lf 9395658764) (lf 122606352326799) (lf 122606352326799)) (node (lf 128106595131529) (lf 7231916387398939181068) (lf 128106595131529) (lf 128106595131529)) (node (lf 8657952817) (lf 1044923081460154400) (lf 8657952817) (lf 8657952817)) (lf 3187075))) (node (node (node (lf 7379454313395251101828) (lf 1135033563021803622) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160329) (lf 1112519962998456388) (lf 128105521160329) (lf 128105521160329)) (node (lf 1108007568553951382) (lf 8191147080333092323342) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224719069) (lf 8191345268403510935620) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 99516339658901) (lf 7379400274593406222360) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622761) (lf 8559928836122088685576) (lf 12416622761) (lf 12416622761)) (node (lf 9371950412022486253726) (lf 8781442893991406600212) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3424519)) (node (node (lf 51131384569883) (lf 9371954901322555981888) (lf 51131384569883) (lf 51131384569883)) (node (lf 1153027619828400288) (lf 127552476479496) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 57731273498665) (lf 108861986488346) (lf 57731273498665) (lf 57731273498665)) (lf 3244363)) (node (node (lf 10625756967207516225564) (lf 1153057303823384590) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 14832738501) (lf 8117450174931155845132) (lf 14832738501) (lf 14832738501)) (node (lf 2056437) (lf 103365904662576) (lf 2056437) (lf 2056437)) (lf 107214464483380))))))
set_option maxRecDepth 524288 in
private def p30307 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x108c1fe50438932410a836c539048141ae0158016a0d30c64306506787e20fe42695065817a075c7ac822d01ba0dbc831c28b05c93f762148fdca0c30ffc82fc38507ce0e8282ec429092a14747ee504d828a413282dc36f209d416601a8240a09f012482750578186415620381b10139414e015905184de0902825c0bf2095413e02582e4a09b41340844ff7880e3fda826c01100f53d867b0825aa097101c0d8802701311c263af8708a093066c7ac408584fa020e041800b0109411e01f8feaa08b09d41725043892e183213fc27f05c91cd63f087349eef0c141bb479d9eee1e72820c5390ab616be1f185aea06b12840f190349a9b35345e78bbd02e62fca6a6cd4d02de06246b44d4d9b7a05f46a6503f84b2018a81ec7050e1b1f84386503b87120ff281cc38500720e8281bc01b20551f161ad8e528f431e843e2876ea06b05a4613c01101652f2681a8c2702fe2f2281ac17b0326365a819c1d71ffd40c633286a69fdb006c7f6502f805201ea5dccbb9030e05c40c58bc6977340bc0c9817f177140be5ea817b1aa1120632084808f7f1f643df502d88761832815c2591e411f363e685faa047408c306502982e2060c66a5027a0061e0a7fdc1e31ff5019622484d880c7019400080629e9704747a5502581ea1c8e3e887228e671ccc3ef87688f2b1f643ca502387160ff2810c38b002d407e39987df0e79407618782e49f7f12547df501b84021e243a1c75f0e8540661aa81fea02f090c16082e4a02b07647fc5013825e04227f4c51f1fd13d5e1ff8f56a02300c404f500f871618327d7c1971f5e02623acc7e10eb140361838376a017141425d4faf87ea05a21f6c3ed07d63eba804c14500f9401e12c8adaa00b00c411e475b8f8a1d6a38ac75f0e291d063e28740a0071f843ce5001870a100c019855107413ffe06c8f589ffb011c05d80b29ff703647fcc4a102d13fde0d880989feb006c0484ff38c8218f427f4ff187ea0fc47f7c6410c7a13d27f6c08f0e161c343ef87e10e661c140ae800500c13fae00d80609f5305bc7e680d31f511cde3e287369fd31a7c27d4fe786e60b927f2cecd0a2237927f1c56707b20ef27f0c50f1cf93f7e34f86e49fbb077c27b4fdb8f121e8c21a83eb09713e960118fa49fb30f147524fd7801a3f56204809e9fa709fc0a480809fa300dc1ff845b073d3f3e20283fc9f9b021c0108181011d3f2e0ed82e49f93092477a44fd8616055227cc4fd07f213e27e3c12508fd333631e8ccc8d4f18f43534fc5861a0a0207fc0ff1f870c041654fc180be1c5e38b87df0e053efe28e84d69f7b1dac3c14fbb804602447dcc4351f6f1c543af87888c0718ec30147078fa21c1a78fc63b1e3d3ed63b087eb8fda1faa7d9c63b061a194a7d8c493039e05727d7c0d302b93eb67d180909f571c643b5c7e10ed53ea60ae8fa79e161c2a7d2cfa5011d180e2d486029f4b0e447d1c7150ebe1dc27d0c7770fa21c6a3b2c7650ece1fa23a9c7d90ea53e7e07582ba9f3b05f46694f9b9c42385c1e28e0a9f3309342b94f978a8218327cac119086e11ca3e4c63b061a1f227c9c63b0b4a194a7c5c63b0f911e4631986131e0e192c7c587909f23064c684475783222f1a37dc6fb0ead0aee15782ba8d4718f432f86a28f1b1f943c64f8f868e0bf47c6c62b05953e2e3f687d28faf1d8c3ec87d69f030c7c7c04f898c4e1a3a7c3c13d1f0b1be43ed4f8385fa0b2a7c0c2f90c660abc30a864b05723dfe3a887d49efb05e45dc4f7b83fa3de63868f778fc21cfa668ccd102fa341a7bac62b0d1d3dce37d87649ee33664614816f1bd91f063cb87cb0f813dbe31d86211ece0b643294f6d8c76189418186529ed73d7c3944f698ea21caa7b3c5350ae51d463f28750999b199c353474b8fb21d2a3ddc7ed0f751f2630f86528e9b1f2c3e4472d8312333212fc2f704be04f43a687cb0e593d9632f860c8e5f05f40b78ce68df31be43974f638c7a199c3064f618f761fb43a34f5f8fda1e427aec65f0d492b7656e8ad9078a2b6a7adc12102a51c963e287249eb3126c0b44f398c82048421d847e9e6718ec3108f3882af18ec799414f82ae0b6c0a74f57835a116c2694f5583b23d4e06c81689ea300cc04c46db8db61a9a7a7c30b05013d360d4802f01313d2e183820902a90dc61b882e49e9310247a3c03101351db63e8876c9e8b0c141bc4f43880e00bc0db80988cb30c2432c43bd870e0ef27a0c63b0c053cfe01984030135180e186865888d30c14185822e88c3118430184689e7b17fc304845e9e77048c7814f39861a195a79bc10308c93cd618786589e670c3c32b4f3184a214d42b84f2f8c421942790c3cf1e411bd6048870f0dea1db41c94f2d85fa0dea795c7111e531f143d04f27893a1832792c043014d3c8e25083fc8123021c0484f21807e018278fc61f0ca9029e04480a69e3b0c1c1bf4f1b88e217ec3c987e50f991dce3ef87729e330f247524f1784de01fa78ac13303f93c4e13b807e9e0b197c7824f118e163c3e3ef87169e1b050c1724f0b8fbe1cca784c7350fc21c62783c43708e13c1631e84f10da61a9a781c63f049a0b92780c66706353bfe11c80169dfb09442bb4efb849a15c277cc57b0a5a14ea77bc2e9055e0c7c15c426984f609a41724ef58a5a1582322c6330c89240e17482f31205) (ReplayFast.packedGroup 6 0x10dc23884510f1a1e4a8add01f03f9427624781c9213a0572837c38720dd45668a781fd22af1d0438e4f0783423c1a8aac02b00fa020413780caa2a7015c172514f883a453a1f6c1c907da02928a8c0d301e1453e0e680a4a29b010c20c81c902de452e0528f11011d45267c7823ca28f155c2e0514587b600dc22d8109021e04741808154a28700f402f5141a24a023a89fc13300bd44f6125829884f3108c13c513b804e02fc04c51398812404289bc4090186027289acfa320fd44ce04787250e2144463129110a26310042a59078a247448c83d4085818a0212855c02b215544be20e81cf015144b606c8016a257041c31881089ffb077c2148ffca25310ac14b8fcb1ff9449e29084d6a24b3e8c1c951238e3244863868090a23f10142e0511d81a605d43db511b847a09042aa82ca81e71a042e140d181a208f415a80f2a0a300b42ab9050a1ff10ac2a690fea23314e41c95117870a10041fe511584aa018281cc4012071444e2b28536a2230c0c32a510f883e029a81cc5572071443682c82caa2173c3c83d4111875a3e8483d410b8222003408550ff8ac643fa884c49909360c6a883cff5207a3faa882c6770c19440e251860ca20314b412485610c361ef63de87770a7543fe20285bd20771a1c33b90432076183287ec1d7211143ee1389058a1ef43dc81b509b82ea426a87cd03d011d43de81e8ff4a1eb063c22787cea1e7102401380bf013543c622780f0a1df03ac46750ed9e2241ea875c67d0c1943a620286810b79439e20083db0aae41e2872c44f0721438e17f86310595438601c85570745437e33386aa9f2f15247cb50dda19a0e4a86dc5350ae117ee29d877f0bf54366368868ea1af0fc42e050d58166013c17250d38cd612f2868c43b08fd433e20f8f36a19b14e42e050b9807210042ab83a32176091412082ff2171432e24781609f5300ac062826f055a0a347868fa8a193122425c4f0d82963c32863c47b025943163b890c38e2a023a860c7730ed142fe1318298a17b15342e050bb8802154c2e28629074542e608282caa16f1dd485ac70d011d42ce314868ea16312542108fcea15f1dcc38150ad8802152c2e047338e664292855c27700f542a634f85d4a14f1a7c27a50a581a605e40ae50a38cd20c6a850c2e5024f048c0938016a13f3c3c052509d8e6e1c74052509b81a6057284cc27504811cce399907e9e47109c7915097814e1c6439a9034a12b41cc1c950938062025a848c0c31e7d423e827807a9ea3100c7a8508d818a08ba845c58b0b1a0182844c1951ea5421e30484808b331664376508588ae1832841c18f00420252840c037074515660ca8f068a8f151c2ac860c8f8712843e1507f889e0e5a83ec69f0dd141d60a18266a0d700d483a5035891e034c0b050338abe0eb2817c02b04de01ea7f4c01b011d3f8e0a2902e9fa70ffc01b845b07453f2614282e49f6300f40524fa9a0b601ea7d2c13f028e0b927cac4230775158e2a185630a6d3cde01e80a69e0f03640844ef580ea0eea3f6c1cf0f6e1f9600280a484f3159c1de426784ce09e417247e3884a014c05947e1807a1f7e38587d99e1e029a3e8c04d070e41aa3e7c0871f491f360458fa88deb008c37a47cb80523f4a3e1c4271fd11ee631c8f948f6f022c7d847b58c6e3f22397c1750e5d1ebe3188f368d2f18dc77a45618c6e15821c8c38107210e561c08394872f0e041cb439387020e4a238c63908e1192631c8f068c6718cc324464d8c661932323c6330c8d192e319864a88e718e423946358c6a1a5a34cc6350d311a5631a869482b7022c0ad4161811605820afc08b02bd0ea61c183a8875f0e0c1d743ad87060eb20aec08b02b902a604480a885730abc15c42bd855e0af2051c0890145029604480a487570e0c1d5408f810e023a049c0870125025604380948f53065481947a5885240d23b3c4231fc51cc63b387308dff1f6437f475f8fb21eda37bc75f0ded1ce63af87388e4f1d7c393471f8ebe1c7a380c7e10e0100263f080088de31ebc37847998f5e1e623bfc7cb0f711df63f287cc84671f94119477b8fca1f8a3bbc7e50f6916e63f685b881ab1fb406a40458fda01123aec7a90eb91bce3e886f28e8b1f443bb46fd8fbe1bf2377c7df0ddd1c863ef87a48bf71f3c2fd45b98f8616e21f7c77f07dd1c063be83ee8dfb1dec1f742338e8a08ca06ac72101a9011637e80448dff1bfc02246f18e020112004c6f100111bde37b80088de71bcc00446ef8dde002283dc4191e4941e601683a09f3318fc7cc4fc788863f1a7aec63d1eb93e4e1868f929edf16647b74f678c7e3d9a36dc63d0db53cd631d8f349e5f18ec79746598c761962798c63f1e610f061c383c087730e1c1dc490385ea240a355c63d0d551a9631e86a4888f0e2422346578c76195a329c63b0ca5194631d8650873f0e141cf46a98c7a1aa232ac63b0ca915ce31f85729dfb18fc77e45778c7e15da2b7c63f0add3bde30e8ef69df718fc77d45718c7e15c22bac63f0ae90efe1c383be87770e1c1dd4537871614da1cec38507390e8e1c283a287430e141d0447d8c8211f2242c641090911fe320847e890719042414459870a11627e8c3851fa13cce2d28f32a0ef1124269507585ca051c1608106a0e71dac382507184e2090222cc03907fe11642ac83a2a0df)) (q (ReplayFast.packedGroup 6 0x86c10287e28263103409852b787ea170295ac3010206054a959c3510d3146c600f87830f021e143b587730e0e46c41c95229883248a2958c26705314abe2db85faa55b1534955c4090b814aa6247817302b94a9e00f83d307214a96011839089d312243908f0f0a0e453c0e6803b09d148a63b98f0f0086484c052846b24514a8e01f83aca0ef05ac83b40658cd60192950c391253f1e8425b529d8a9a16fa94dc189218712ec86187a2a533128423a80e1088d4a5e3148462a52b02dc949c1df0fc54a467d3808ea51f1a0c2df528d86c609b41565121892a146c890528b882234d2944c1190c9118ce1778632a2a701548a9528788060e7a942c30b02994a0e3f6870aa503047427b527f807a104c3ef527d82f61fb293dc033074549e601e8413237f46fc02f5277807e0f2402f5275881a4812939c03504891e1e3c38434a4e307a416d837a9f733ee40474717807a104c7d88717249949be0b79200a4db014c21283baa4d70c1c1bd526982421202933c3d3086949960058242a4c7106490952619112225c075889ca4bf104c21a525d839e3ec292dc18d011d4966309863292ab101c0dd809e92a30fec015804b002d253e4aa89510b02253a92bc03d23aa018292ad2551d260f4c72e525587920f347345253953e0f145495251803e4254926411b823e046c00b524f9f7a10d2926c3d3003e017a925c0230121492620980a6a31b104c7e0c03d1f82029a4a9c953231a2d62342c1b30d0a13523f6cf0b1e1e10743f652478a82410a922c3d12283008c8a05243824a005a920c56b078119fe33f862d09a91eb63f587aca47f104c054518d87aa0f3c72d495387a20f2c1eb8b56929b254c4a6499587ea16f23f4c61523191bee37d87e892ab16542c289948b07160c2c9859712a93eb60118fad072148f61fc923b8c7e18f42ea523987960f1c7345237807a018291ac055077948ce01a81068deb0e0437a5231879a2dfa3dbd12f1e121eda917c035234e0422916c3d1079639724a9c5930b2e162c4a94993a09e02024a6c94d0b1a16544c9494d92a216244a6522b801a002c096509f807a427c3855229838e13da913c7e502b948960c792071e5612e2911d20b078a48863c1921f8ed6439290ec29305c9486e244840f0e01136e02183ac89ab13541fa84da87db05b41f652098e1a3c3c904808ea433008c8eb52179e5212fa8bbc02722ed485634984eaa427010c1d552118942076427b50a5891e429239cc7390f45483e1c8920d8f4212e2905c3c52381482600080a4a40f00840c7808ea40b00fc1d5520382fa4806011808ea2ef10248bb51ff8bfe19523d8c3c507922dc22b8c2510ae11cc616f85728db7197c27686da8a3304f428c87310f6147f633083fca3f715f434b51f9801609128fbc3c5086947d630a864aa3e7196c34a51f18c2604e47c2863286bf1ad41a7835ea3df0d2c07f51ed822a03ac09c51eb8cbe1a9a8f4c00b0779402e244900aa3cf12548f2c42707f941c601c855120e1418601c9060a36f06248db91c08f7f19ac2e147958a1e17d62f587c70f7e1e542b085f508e1478e383848c891700fc244848a8e93096c3a4853a826300fc87c801f07021c143ba878300be0eac21a81310a1607ec04787cf0e1e1e343b6861b072541960cd90648eef066c24d84d28e931ddc3a451e18c8e1f5c1ae51df8a36429a0dbc02f036e027a89fc01d227d421622e9084a3bb06747a951dba3b23edc8e051d98036475e0c4808ea37f46fc21a45c7899e171a853c427214d475684f87029eab06547aa50fb8a9a43ea8e9c63b0b5947462a58fd2a39f1bcc38751cd86ea0ab28e5d09f0f01472628881c90826470c21a51c78e3e1e228e2c0c31e99470e3c08f0f1f6147062888434a37f1c243c451bd8d3e13e28d8d1b1075946ce20691b2a37700fc87cc01b21f1448634084d0a0c3155c8304c878826321a723c40d0036448472351b98e8a1e128dbcfb7011d391e01f87050eea391a8dad027097d46ce01f808f0e161c3c3b987071c8f0eb42c290469bfb123c3804c87881a10447238dfd051e321a8d8c57f1e4146be28d84d6a35b15a417251ab8182424a8d4c01f08320f247d88fab9f560e4a8d3c0d705c9469629c91a38cd617128d0c6630635467e204809aa33b3d3c086519b802e03ec12251998e1201828cbd0c1072507960f280b2a32b1dac1c951938a6a18328c8c49f07f9151e24f849d0a8d404e02184190149123600f83912026017a245c48d0916007c1e483ab00be045c8c850138892404a8c8c39107260eac1d6844d0a5a3c6a898c3df226113a6274846b0775463e22790e50f4243228c6c2ef0c8d462e3b787710e4a1c248c4c0f1000a017a8c3c0d322c1461633386a4a1cb00948725183839a141c8ac517d8066100c8be5181807e00741e78417215e44fa8bfc71f0f450fb600e803d227e1c1438187351e1e0fb28bec0b9013545ee2019010a2f300cc20191778182026a13fc1c71ea509ae135827ea2eb12547e7517388361bf28b8c29705c945be14882e4a2db0794172516b88d60ea28b4c4430901432628390c8a2cf1c143868fe8a2cb11dc223516381b611d422351618396124c0ae50f9830243e489f515f875a0ebc20a8470a06710048a34417882e40ca8aec3871f9d1e3e21b852d08a214ec3bf878e8f1b) (ReplayFast.packedGroup 6 0x1a340d347cb8d1a17122fbc40525c916e68678289156109e613c85b90ede1c944e28a0a84f316e43b48f0b0bee286c3e580290b721dc438a9201032605ac90c87691e1617dc78782791562107c1c680a9038e27340a292d28f9716e43b887152402064c0b592190702008c04482b305621da4377803d00863c2c2fb89b5138226844dc89bd01b226c22dcc5b9266a282a3d9c70b0e4213aa2dcca950b72008c9a187b300520e3450d89a9150a01343e58a31032a05149a092d3089207541c883c307a202041358aac8f9716e413c8ab1083e2a1402689a9005248640c485110e221c349a287410f0610d41e885e1155a292c13e87cb010204bc0a081fd039a2aa421091ad07792736507831314512716227933a8f671ecc4e249b1806a4ce23d9d3430702022401e91cf1436064c1898a608bef05f499f43ef824211e4968433385060cca13cd34314364cd45058a950b7226c404483ef0bee09e41e887b324021c343c1930114611ece0c48a308bef0e0401d804d239e062451645b98826008c1c0808905660ac402183c50dde473c3b48781072212cc21a427994be2a1413c8aac87df26c454a8a5f0b92008c0a293411eaa11241f7803b0086402406285b907a20e443b68785262e179c52945b98052020499e827715210fbe20980230702022415985f30be217dc15886ef0de61da438d8391072e02941e881c72112121c1f785b90f6614ea4d8ca9514d64d0c99a9349136227344da4a6b8826008c1c0808905660ac401e86ef239e1da43c08a6aa6932a5420980230702022415982b126921bbc8e787690f0206244dc8a6ba54e12cc93349cd952a297c1c080891eaa29ac0c991cf240200ec021803d0e1a27044e6878304f24c5c1e889ce94d72a5401193491eaa0e0404482b305621bbc1898781137a29ac1e99316a68f00a4896534382fa480c7d3933e94bf4d1c9a5818902fa063c1e18a5f269a4a942249342a69b0f0c3b68785262e282c50d8a311eaa2aa252fd347269606240c9817d031e05ac5178a091432297c0a2802901b20b14083534b82fa063c0b583c300460e0404482b305624d2437787030ed21e0495284b324be282450c89c301b200d42465349807a27129a3c3c3070202249a291cf24024cd401e870b0e1a270c4d88f0b0f06104c98b91c1267e27344dc8f5513694d161e1934524321c343c1930115294d161e183810f9e480499a84490e163c2c99f93439436282c5189341805205142ac533f8566432a8e7c2b30562008c8e79200a67b0e1c896533b85660abc010818f01e94cd601182b3055e481c2279334a26b008c89a9206a6730b1497f93379f4a48ca99ac18f204b40943875077a54a41dc900507987021f3a7ffc1a11ffd0f6e1ed907886670abc0c38355066544ce15982af004244ca926c03f24994cce91091c0a66310341e692a2834f126c0d384d8a31f06148c75075a66201f483a807ea663012c024932f9e1a099c041532d83b212840cc8168a01300a4804532b828a40ba3d5c04308321eac7924f1780563c5a994c02b04ee420e2a682409f473e8c8415327861e1952992c42107f94c8e0b483f90165415605b9054a6431da498fcf0f1e6d4c7607c8016a63713041fe5319824a0f0298bc40f0a0610d2981c40f26054c5601e914ea627122425d500f8712403a0dbc407036d461e0b6918681db03b44805311833a0364246530fa34612ea7edc3eb08691c9e28883d3003e113c09981851fb61c243939188a61b06747fd515182da4542985d10b0e054c261c18489082a1bf282fc03720bd4c1e082823e9eab12847aa47878972103c794878689d3107427450e1880243821cfc02d07b60e7a8e1c41323864702982c7d90ed1059e0b390a2a607142c21a52138792484a980c413238146668cc8770a2e712248b952fb8796105a8acc1cd22b1131621084270add0e66262839908c13dfe97d8f7f0fd14bfe1c38057002d35360618f488ecb063c0c68b508ba7174c1fe435f8cb61d941af4bb99772353297ec63102063f0a2c8c6110b220be4323525985f649628f0c2f90b2a19327dacfb50d31185617885950c2a1b348f047658eca19c297dc61505714be636f83091e3d4bde266852a8c67185431952f58cb618d2979c413213f427c7f440a382e6028a8b3c01b007a459c03052f18a724502976c62525d94bbe18182caa5db0c0c32b52eb812a0ce43adc75b0e214ba69748d4f02fa378a974c16f0312363a973c6830b851d2e3a5825aa5cb1a342e15133a26603ba5e2c17917893e8640680168133075c0cb8faf013200441f880b28f573e8420b471f8e3e1eaa971c30b05c94b860e4816f01521c643868735011e000c0ad52df80560afc139823ca5bb06ec80852db834a027a345c68b0c194b6678084f8a5af0b1401a823ca4bb135c26983fd0d1619ec22a900e9e2b107492e49278a2a249a1abc1851e290cde1ab8336a5ab010c20b5027a04e12ea8ead1d500bd4b4e06c908909463d64968d12b08be0422967c00b04814b360158240a59701341de50af8a6a15ba790c03f079e3c848578416866f19b419b52c98e321c3490340a3839207fc39f873d0e6a3c3c05480a307d600140ae52c781ba07540b452c5835e025a961c18b20314b060d5836d06994afe131823ca57b09bc06282aca57715542a2860ca573))) (q (q (ReplayFast.packedGroup 6 0x74c99a8ab683a7008c04787110e8217e416982cd0be617c4228813b0a22074c100835b0ce1284612289c10b8928065238e49140228ba506d0fd01b200d4502c3fb002d1d6e5238e49145e48643ad83329407008c048808f24320cc451449b994224d0c52747cb880a1f2a19cd0d500ca4adc2df866b1372447c19c8a33143e291c5068e4886730ce49a193351406283450290fd1425283615780231419280e50890fd1405287e15780231466074c5128a29141b0a0c0c992ea86730abc0118a67149e0a0c04887130eba0ce40c6817b141a43f450f4a338046299c5278a3314030a0c199875b012126e62df92b70d1a26e45008a9926864cd450c90fd1411280686a8a9b26864cd41898a01154300d4162824495372af42df49b98d061a3433589b915422a645179343266a48640c48a1914121c440cf8f291ff6402c54d49b98cd643540328abd268626e40e9d219031214440e9871107a6476c79483eb0975074e99a934305a60b3416882cf0702021c90c81890a221c4438691cf0e823ca43c184bb1512122437f80450e761ca40e9813b03f92af6341868d149e17a455e50f5a5fe41aa86ac065050e27da863c00f047942c615f823ea13b0fc42e2508d9f96435283fc64102520b9283ac1630699409631f91d2941f283c9a18a32a01306240b78a1e9f8f101434681b31f7d3ef629c9052956f153455b4f9387263dfe7de93169c8f04740a84ab18a722ab633585be95530b1411f43ef824a0fba1afc6b506bd2a960b9909c8e6700943994a91806a44b2546d1451fa118561518614951310349054a8587a6494252dc01b2365294e17d91f085db0bb48f64a43884e42a2518c419242528b61778f7e942f009492d494f879648c22c1c583129d282e1e78e46939f015486349c9870243d206ac2b301a908ce1588232938b009483f49c380564afa04cc0b70131136e20c84da8d0b148434249c1868246824ddc2ef23e91f0e0ec87c2936b05e481a47b58afe1ed24d5c40725b900ce01992869353100c93d49a58c5647ba4d1c6411f8d16e63108f9284f3101454c406580ca09e401189a3135216e42fb838101120acc1588a4f156e26944e445b9934601942fb85b8934701942fb932900ca09e44d58ab714162a24026802b0fa24b7c4d18ab10bb22a624d1c3150846487409280df24824aec30682c704891bce06281a786d20ab2032c9a3150a282c0328405138629840d380230702022415982b113820e1c4dd828301221c2c377803d139e26d424d906f0de62ac24ddca111376126c01e8fcf081628c24e0c38101120acc15889c114862a444d2c03d07aa0964377870300c1268e54280651386069c05089a51346271450c85e714412716202849b14b641bc85f49a38fa2101450889a30936271406e906f04c64ac24d2c02b141601944e18a61034e008c1c0808901420acc1588a17134a290c24d828301221c4c385875d0dde0ccc01d8a2d14a6066c1228241258e0bfc131921d25612a16133806494d7443411f4065938629840d3827900460e0404482b30562287c527828301221c2c377803b008600f454489c900ca0f7455b85e7153101961c3934700c9270e1448ab1135229ac20f8023070228c401e89cf0de717644e145b984f2008c1c0808905660ac44e4803d0de61c6c2dc4417878e105a535c9a9034e008c505826f00560e0414482411562107c518803b14a6296c50c85d91441297e7de839294b71f4401589c501b20b7488d4a53942e269418c92bb0712038400b4a3181120acc15886f314371c6c0534a0b80460e0404482b30562010c37989cd8e3641ea4e2c02b0fa203841208319257526f613e802b210526a64de8267880a42f20d3c1a702f629820d3d2010e161fb40d38aa904f2097c55241a7856648043858f0b02c2121c0ad81c70fda1c4c3ae80890702473c01e8043034e09e41578a5b1512270454684050a3a099c5058145035a08ac26b83530cd60cd2133c2b324021c2c7858161090e056c0e387130eba0abc4e29133089204bc268866b06720cd41418353211a290a0d3c2b3034e05bc0bd8a2884bf10841c39174834f48043858f0b02b607245184065941601940d3825f03020634514425f8142282c032804d0046023415982af24021c3c39180ef025e45520d3c279154a1a3413c8a310302271422481a680cb0194505827904be099a318c49b0336135a133c27900460abc5528a4b1436101424d819b0626298492d818d05061c4c4e2875d08920ce433584d8834f2a9450d8405034d097e062829b03e2016c011838d05a60acc16882af154a286c0cd826724b60634387889b0e460f44077825f155a09f4449426789364b1c20280c513522984346836909ae13641a6863108ca099c21f808304164122032c0651415271601182b3055e4094900406580ca291c13c8a99070e27148588a9a938b273413c8a99134e126c14289c50e321c349008fcd02d628bc96380c5265d271620e89a70152071c0e68a2f018a4124006907480cb09e454c8405070e008c15982af14a6102c1fc84211536271438c80a9225e073450c8a2f03360c4c724925b031a0a0c389870f0eba1c8c19c806501e9294e13c8a9922ea3f3c54d849b139b271450c8719225d2716011870d0e6a496c88e8e49062628624dec279154926e61898a0e9343) (ReplayFast.packedGroup 6 0x2a46647831318bd03be5508a910635018e011818102663f348a0870f0a721c1c3918063241a03ba88cd1190f054dae1448de8a6d30c241bd51198ed644620f9c4130f061e043c2870d1e1e1c1c7f48fb103e6450a9b3c3d516f14d961f08082a6c71dcc9025361832605ec6c25335832a4cd29afc3c51d454d7675c83d317014d6e3d8838d26b349545b353579d6a0f4c5be4f199e322e0a9aad35526ae0f1c5b3535796fe4d561ea83c91d4103de3b7872501ed469e1368261234d4d4e3178fc29e2f031478b535184e24b5a9a7d15308f60f029a6c50f14a54cae062932aa6974ce47295349831a39527c8cf911a754d1e724818d1a514d16729818d1a91475601e91d4a6872d4c0c98b86a63f4c7c3c0533d8e323cda99dc50124bd4ce60c681931a7d4cd606c906a810b0514042532f8582454a991d05b25794c4e0c68094a5d7430426d50f589364b1c0d6803501b243d2972ceb7078e3a4a96ec63b0c7a1baa96dc04d07c14b4e20f87e0a57f4afc11852c59e6e107c76352bf823a08b2958c32311814abe759844f1a494a461ba92bca50f153c315823ea4f7071c115525b9f4a48ba83bc70d0ed641da928c2710559491602983ba94db05bc0e58a6ca4832c642278b88948f0b14523523182ea023a068c00d01a13f2e05d8047203e00ac7fe8a031f95485e2839312a427011c05d8f12a253011c05d901f2251483612a82b5047d482e1b68199045513560d684d49e430f2482340e781ce017a3d6c2591e4116de0b792910f5912462db84910df91eb60b791608a2f18d43d68516a3eb14e455051f1836613528f7c5d109e947b62da92aea3a70bf41724f1380563c4a399c48f0e65462e01892c48133462c04c51b38ba216b239cd16b0e7242928d7cf3d063546b62818a53a1ca1e848b54115822a294a8c5c00b001a02dc0eb8197264545ae247844f02f212e2085c2c102154516320863d09f109ae3c1931683b710941de87e30ad2076c1358f0d0105192601f801f00c248141d6924d022e1922899c6d51eb944be0eb9048a25b0e2421f80169f970e1c21287e31f96005c128910d93460f0280fc02b0296097255dd01f1575440e0998d2489170e043b9848b0df93c6e226844b1e35440600f813321ca113c0c2918aa1e310447154f618f6a092409b8f60a1ab43942278185208b485c3b750258ada0f02228c03f081a007c3c187810f0a11443b587730e0e4a9c1c992a3220201823e0c3e90779192632487c10f69402612b85609f4712548d747bd88222e02377c0310481039e07386ee8ac314b43de856099cb095412041498292339206ec0dd002d3b962888e2e9b7b156c8b54d8784e6098c1724d51823a0b92672c2c12465338600b80d722dd309e0a080d702592aee0e58aba957b142c7f24a55805609cc52a4abb82e24062501c42514052ade0b9801f0266034c8784a9b9346005a54cc48f02e612e254ac11d01ba3d62538c40725b529b61ad850d03fd299e132904494bf069424d84d894ab0b0411e4a4f880e292e0d29010948f03640cf9232947f268c3e8409b816a009c04d4a3987a20f147504a33982e0f1c6044a2f8a2628a61ac81fe8e5f061c0c68ce48e5b1cbc3968181031e3542396c72f0e5a3362512c23b002d288e11f8f8f055928860068240943f09b4160823e94333cac04a41e5809e0792507c2c50356283a509c38707ca2012507c369069928261fa85c2940718fc320805307812806500817b0326366a500cd6d02fa395a13dc54d04e2409413d49f793ee064c0c78ce093ef36f40c68ce6937337040c98dee934f113c90690e4928717642ee8ee8928310442068b6c8fcf140c2878b9084f702f486b828b211a0dbc13d82ac8fb73e8c872478b9676177459e475b8a06143c6fa473b9bda063c67546ff8c7e0f02378c3e100fd17e65c085f38bba2e0a2f8c3f10b851146206803f23610ce652f93028667103c24986fc85a73adc1ea8b7081df04cc89f800501dd0b4613690b0859f123c2448d8682bf124c0e5815e859b12ec25f83eb071e10d2091c123023a48ca157c50b0a2a3b92032d00f002d0116032804513ed09e60cd81d7184e3d6212ec27300f5074e3168464827b03640cf813c83a3036409ec035058a043a022ca9504f2074c0f883390a72435403285f905a60b3415982d1059e17c415882af00460e040438a4b0fce0f4c1e883c513720a0c048870b0e1e1bbc391876d0dfe1bc402283970e761d3c3ed87290f160974325813d03a21d6c2f984a902f603bc22841d183e205640eb81d112823ccc4a1427983a60ce419985550a8a269c13c92e51531269e4d39343266a286450490fd094b129488143338bee0ccc2f08313052a2aec9a18a228eb717cc9a18ab68667435452541d38672435401181d3140214e486a80230eb61f9c1e889b905060244389875d066526e62a68a6c8fcf008c1c987710e2a02442f08283052a29c23adc539147e28943f381872489074e2fb81d28be7153451041d3867243542f98a330eb628cc29c80650046287c50187130e1e1d743b68397072612d41e887e703a60cce199854d1471074e0e98a288fcf153452a45f38672435418e83131372283c80481d315324d0c50c41d38a72008c047870f0eda0e5c8a080870702473c03282d305a20f4c1e883c50dfe01143f387290f16)) (q (ReplayFast.packedGroup 6 0x2dcc12381750626361209ac1f301de018c04681351446031c2454a23939231945bd829b14460dd4646824780460e041234c8d9392063472985dd0512395a632cc65080a07ec0c68b4e98cb10142098023223104d60f980ef00c6319464685f70826008c1c0829b26420e4c1c8813506261cb2646c369144631962fb89c918ca450429c928f17161774643c289171131960ba83131649288e011925b02d643ec4f9c39101d24632245c2710a9a288c94e40639392018c65584050bee321c72440639392122c4f98c6515f6018c6364c6598ca4cdc8a04c658302063463249f3891627244f98cb2990f06340fd49f3880a07ec011829b02ea063462a849b13e6102c8ae8c8693e727cc20285c10b8614e42a085490d0219dc1c9860d1ca61db40708785209210d40ec85091919122e4e485f7196507ce24580ef232a34946738267258a104c0f9937313ee49ea673c5f719ce4b1658393731625339e2fb841300464c841c98539251e4c7c92f81f326e6143c67741f38826339c0f9927b804642d28cac267232a34946828b111a5e064c92dd27f1fd1465613391951a4947561a0823ea32b0da40118413162234bc93f931f011e497c0b584b321f60e42166c4050b7e282416684d6891703bc6224451881a499c2068023010e1e0c3c087850ed61c1c22883930722122c30d844b23d91f3e27683c0848f45043e78135811e1c3c383870b0c36021c01e91672286039c09a8246a1f700f43b487710eda3c3c384878524f5402e07483909f7b05f43f647e78fce2e142848b8a9433008c0c98a191bbf19b48054649881a4cc432485cb09152dd628a8fba9673072c62c4a91a66e0e4a50fc411198927be0119122848f091c298874892f349fc7fa43358d8e25e20e8c5c3047a19ac15a833481df074487d80ef1f7a2a44011816b030e064c82985390aaa15141c987690eda3c3c3c2907b13de28ec6f691951bbd27be137932b13de013454940ef9f7a43ec0e880ef030e2ce2077c0232282023c29c870b143e3c3c2df803504821704331825507e603bc83d916713a2454c5b54b39a1f63ef40e8831d0046064c5ba8ddf167237b4209840522334c8486e4b7582d6008c14491190a7215542a283930ed21db4787878523aa4b145ba51d582d6104c79b89d1232a4d0a88cc285006a09142e092b70b7e270420280d9258e2ae48354fbda1f632da4f7c02913dd2a467de9140942b10748ea42cd82d64bc20fdd2f10b8107460e882cd152207ec7278a151d6d31460e492a8942b17dc9b98ece83f7008c6288e4926e607ec0b59141011e14e438685bf0f06497c28a8e530d02392a0fdd3731c96008c1c08405142a07ec0b787cf2282023c22485390e1a4adc3c1933b09a52856202849b0b8214e41c9876d0f0a497c280851524b6135a0fdc405004628540fd504d87ba0eea548c2cd03a22a44727838d209a377c847c0c504de416e0a2802901064b6c03d504d9bce104c0d580c5028a0da41138231038e140492f8781191f3c3c0544a9184fa314472484131b7600a401180c5028a01ec01d80a70e321c343b5808f072205ac224904c859b0744166905b195a2a44647505b98a244647244c5184fa153455442cd83a232dc014827d059a31944f989ef818a051403d905b05590b364f780c518d2314416649ef84fa00a437982ad13de0d8c84781411f910b3613e80232282023c29c87110e1a3ca43c187cb0de616fc636866b0d060b342878c7498a309f43798c5083a3008c0e890fb26da39245a98c8f08264cf29b6d0fb03a24e349b68b75272245048b3853904aa2aa29c8c1f102d605bc0c492d71b123af45238a9509f94db69b684130046450404785390e161c34787878326021f2c79b8b86a6db07cc9b6538da1f607446568a9180462a448a0808f0a721c4438687cb1e521e0c65f8511155b2ab41664a9182de2a4299ec1f3216b42d499e525b8d02394a0f9c413004607cc0fa9266a233008c88c9141011e14e4388870d0b7e170479487830cd6101492d8c8aa23327cc011816b0312322c20281fba71a44642e041f583ea07ec8ea525b8a220b320e8c02303a2392487d8b531b7e29bc6478413267a1c343b5808f07260e440b585390892287c01a824104c2496a9c7c6730c194e3620285c10a8215248ca53378a72447a8cac4052086170c33b860d201e11547e784d30816317e280843483a3008c162935103a231c46ef91951671074662f82c5004606ac50783690d061a340e8866313fa49cc95d82ad01b6098499b4c5f858a008c04680c70356283c33186830d1a317c0e8d38d16ea3af496b938f04aa1c148b3876b02fa0e446c4844903a14e36162802324e614e41c987710eda1c243c2925f271a4e3e01192d704aa48da62fc08d018e00d44fe8cbf24e64aec29c80db228248cc087817d040e10f47a98c5ea32b49cc2098539232a4cf293dd1430826497c052812f0a0249ea9c6cb870a1e2e529c5c03d249131462fb8c50a713181c22f538788ee13da628cc6d02fa0c4c6285215883e124c0e79214a70b07348095383a222195431082428e5f1cbc7245381851a0b929bfc19f1ea54df631f863b0b614dee1b582aca6f310a40f180b2a6ef0dac928537584de4b5a9b9d30126e33edc90c536fa3ea0e4a9b6c16f06262ca2906c53920b1405e01a804f202d) (ReplayFast.packedGroup 6 0x453a4e6c409237d16be4e6924517e216bc2f393c8a48b43b47fa89cd079a1c1c2d7829f208d16be2d7924517e116be3a293310ab61db438383cd074a016c9fe8e3b003e48dc1c982550a7215fc2d78e4ea7fb37fc9fe90911b754ff61e6803f227e34140db8e4b238647240e381cd1ace47742508e4ca48b1d1405083cd007e37fc1448e5125f6393c03190711c75341e0c481811a0d456e0e5915aa24f10148935231804248c25bfd24516fd2af60f88abc8eb714443ad4a5b87ae296a29bc5450a6d45a620492e6858709d41615163893a458a613c049184d04960929168a12f05e484b525d837249724d8c1ab13613fb60458feca31300748c451b187aa46c2098c68b0261466e01a919a866b0cd44c753fb81a605e43db4f798c56090a7abcf792401116e24d803708b63ffc7ab820b0ab141260e39048a397104c01e91cb24cd4fe6021869f084e04462ea855b02214d8e1e68415092648c47d3870b09c24d8a846c2972119456e8c3850b02da04cc8ad4d659eaa35929fbc70b0e1e1dcc3b684db0af60e4a9fac02b008e0e149e2855721c242ec00b8273223e10fc670846287bf0f7c80053f3816a3d229e8c78327a21e029f8c1c9121915ae1c987a1097514de2b58536955b14e438687830e223ca4288818915594fbe3408a09224d4fb620381b120214fae2889278a37f059c1fe47678ece002c1d05031881a0f348df460ba0621752300c60b0c02118a91ac41f015140fe1ea903e88ff11fc1dd50d1877248d486853e99eaa39329f3cd551c12073c63b499f8d9a267a4c0c6b70d7e1ac44c0499f8d8e267a9f2ced31cfa113c69b53e39c0a38942278cf6a7c30a947a2518d8046463404a50c5804643141cb53df88124f629eec18523054f6e0e790a51e12404a84dc50d0d261aa447b4fa78042426c7d39230951b03645464f7b83023dec7e651278d02449a9ecc197227508061ac820081cf00740734535809a14d41de532589420e1c99253d7805e3f529eac02f27a706a47ea53d18e6a3c3c3f253cf80460e04043848f0dfa1c2c9de519383b2412283ec51f20f917ee24e849f084e1a7c2e185c10baa19f48c9452f8a5e19742fd538982fa3fa2895c01b012944860d190109ea310148904f3d8392404a0a4c1a9029119561438062829302fc7a8410386121884371865480cb118406c814927123cf4015904f00ca040c0a08d870486005c316900e80cb118406c93891e7a44ac03253898bfa4e224ced3cf27a225ec35f899ca7a31af43678982a79f1b3436586b712fd047e08e811f01654f365f98bab02f22ef2282c5051da6140c75d45058a0a14247594ecd9db23ad42878ecca79717641448e50a7934ab472753c7878e1eaa673ce530bc6339a1ffc38507fe479a39dd3c70e762f629e3d3c71852060469d53c7830a06245da53c58aae00e412053c38056090417f8d87209e03729e0c40501e54efe0d4913aa77b05f404753bb82f60a0c04a53b98886049407153b78c4619529dac053084a0ef29d9c73502b94ec60d79138a75f09c42a6823ea75b102405b8f4ca75710148f343a18802152c1ec83a080e323942e788ea80d701c40358016a75310042a585bca66714440129333089e0fac90753a780864e72911c40d24454e961e6913ea4131e0c9048780a74700a413e8080873b10041ec839ca7431014837415f82de3fa43858f0b02bd3ee60108fb8a73f406c933539d81a62a929cdc1090602043a9ccc2710a9a4a741a5823ea71b09c42a6929d047e16cc34392eea48b0f4c9c64b7f96b60f445bf4a9b80a610941c38a9b248907f639e81fc8c9f1bb432782e4a6430f649905391a7223ad29cbc5250dd14e56317860ca7273b042838ec4a643154499053918a0e3aca9c6c3d71cf10b0e161854f047d465e8cb9204a6e306e426c52478a92491a9b6c3c516b54d0e2ab905ea67b0fe426c533b8aae100482f4fd3a08e095496b4fd19fa23f4c2a883e686e3186c3c64033889200ca134c26906e20ab28c6d18d0e1d4c8601c83ff07414bc62ec8c20a5cb15342d752db8f061e14386876b0e0e3fa495380e924994b1634092a98aae16fa93dc3e72071496e33584bea32b072c8c38493232946ee2149174873b152c1ce45b7879a46ea199c1cb09d5001e24981cb02de021c20d85b7011e001c38587210666173427551f787e203ca8fac3d1078e2a0a0f2c42903c9465639a87a709d546363b68396946728cc1e283d1181d28e651c92e497af14442818bd6a2bb178c61b514997ea05c45ec4d6982ea35a288cc34d20ea06f2668ccd102f6064c66c4c6580461dac632468ba6e22a2233dc67b0d150abe28882aea1f7181417250f58e321c6c3b5870721160e4a72cc03d227d32360d690f4944709bc379426184da098417247e583921f94954448da3ea4502077ca210919018e0778063144634cc4e48ece9447288c03180ef191a447c29c91411cb206040c681751b7e0c4c6a94e5999d6061c0b78d090626336a673ce590bba394a646c40504de00ac95e91490b85288e077806314463adc2098d3316fe49ec0c685f71c9d31961c985390b7d288e0318cb6932f1b044cb42478d020b320f9c40d23ed018e4de8062826b005c12782e480c707cc031829b139204d45118e49031a45041238539223e2dca511c13503e6018c2fb89c90536)))) (q (q (q (ReplayFast.packedGroup 6 0x194a49bc0350c490ae630c832305711fce18189368f33188c993435189ca0d4447692f50f321fca312c62525dd04ae09592429e6b046c07c44739e6a055c30f86e88277045c21b80eb08e63dac09d4f53868646827a5c6a30b853b3605c8f468b8f44e420385570b8e43820ddc1bb212535a61e480629aa7131c22f4cd18b12239a5ffc4890a06430a5e2c03d17892fd64c0899f13091f0602984250f812f2e3f08ff49793010c97d40918036024481e8f20978b3c3c9244bbb807a2a1248bc8f311ea1abc47b4911873611822cbc29f1c61164e2c989170b2e24c22c9c5950b262442283cdb30a0e36c2560c2a906fd03de01289c5089e03da0b6c72d15822f1c5d9816d17a919963328f26974f2efc5ff81791759181e303846294d700ac5354b2582e64fc24a9c7f126aa254a560cac11efa2ea2560c18502e62e9a55ac1791775025e013809692cf09bc51b46c38d861acc4b34aa78392482254ec5b31e0616aa535c263048129a60138fd4946f00ac967807e946b3dc46c8817302fa2f62497c44f19ad244e489817d02f22eda489cc2d02ea34fa465cbb1178a3072410c3f30b890e8e20083a281f30cec07c45178cb6138c1a885168fdf208400b474d8e9a17aa3a5c74b0fdd23264898597125d163e46288cb0b1e2322283c5070a0636b2515c4090b7927ee1f8933c93cb2af46f148ef9bfe063467c48b5964a2b840bd8b50915f0fc41fa84fa8f231e4447788b509be22ba4f1cbc91c9923be27084e311dd14162828ecc93b3015c211902493af327c0318ba492a30a1c5d0893f8caa326a49ecbcb17ea05fc614493987e60fec26949378c4a29aa0a6c14d126e33440c78d68926f05349e6493582f6064c6cc49159a122fd40c78e54921b063c68048ed89ca4a223fbcb7f1cde0b4e5bf82d28f2323dc47684e511611d5e3ab914917951d5e3ab8d6b030e354a3abc17b02de36fa2d8cd771c7a05ec60142c98c7618f437242098a9a16ca0b3c1670d8a1ac449d4167927e1b2c49c415582aa16542c0891482ab245c2c2893c820314e42c48100829b05340aa8ba702fe2eca0aac1770ead05360c68cd0820320ec2c6887881f30c0407c837702020a1487d410181f249ac08081670dc20c041bb814d0592082411b81550b6201b498e85ff87e6170a2d8c63b0c7e16c42ff4101860203e41bb814d05920404807931d209e3d2a0b3c0f906020ddc08081670c7a18ec170863f029a0b241048237063649ac143854d0dca07b42dd8fef264a0fdc98e805900da17fe2c18aae84130ddc535905309f90406080830101f20a141bb4101860203e41bb926b25fa474c87d85fd06360b2c07f8fff1ea60fd4250828702021b845044101a022082431e86411216438485e8100841308244eb89e303162762104c20914d2061c51a42098312064c5154101946e279455a89fb153a29ec56083d126e503e63c882090bfe03e4080821f06021fdc8e990fb06363ebc4f047f78f2217fc0a280f90202085410f92ff2126092c1278241263a0e142a68a1324aa2b723c8d2fd044608242ff895101f2040410a808d0f22243449a92ff154e1fdc5e489371ea52a9e7aa8aa7210e0c6a553cf5525b11fde111821f041208542ff890d126a093c3fb931c926f0fec127931c926b474c8a28aaa921b1e4497e8223041217fc4a8821509ba2434a05890b032624d455391d2926b242c0bd8193049e4c741fd8f531b1d24362ff821504121904a0691d29217242c486893509ca24ea486c4e309c224da485c90d1216137c4874791a5fa088c10485ff12a2085410f8a6523a6093c3c849519ffe468426a45af991239042d78b4e8f2303e408092fd263a3e8440387f70966392a17cc2f90f2117fe18082cb0bfe17f418d862f12a200549e1815292a3082410a8301059617f48e985ff063605a44a88152a81b040407c92ff090a18242208f530635053618082cb029a18bc829540b85fa18f490e90dea63b040498e4033878600ca85ac01f083a42d2a04c18f14b53e9e2498fa6a80f122428182b2a41f1224281920e83fb07243f681fca71f0734209871901514b8e294868118c9498e1e68fb8a41f063c01083c5089e483a50ac1cd142948962e592a2a3c317042e185550a8a4684331900f0c1a128c1fe5125803e44947fa41118086106408842978ca23cbc30f85bc823f10ac023829700fa01fc08f92e29f6b104c3b4876d1e1e1dcc3c2901324c6138421a4633914e18cc91288a286c33ed41b04633914e18cc8f088928c67229c11b8633112d489630885890c8d1bde20284950d023d4426b844902d641e2159c44f24490ac615882b30ded46d621583fc8a9314448da91c08a8317042e185490a824e3a3f8d3551cf11d363a687f0836b06d49eb540588264f449805403804643b49de5401a026471c0f953ff83ba361a85bc01b216e136a9fec427222d478e3b591e2a7930d042e243a1806e0e82941c16f2505001e2858023000d4a0e3f6870b24dd447605f83e292d744747848f1492bf063c7dc491f807e40c247fc05f20ee1c123dbc0d302da1eda076c8ff01d203b247fc8ff01d6247a4add0ed011d255e0e680a886534ef40be928286430c841948331065625aa194c32112be0cbc4ab4321864a0ca4190895aa48b0bfc17251bf844a0dda3ebc35d0fae1fa28a7d303238e) (ReplayFast.packedGroup 6 0x74c1ba818102ea353c51181d29a0b0db483e4cd7a48e43a20e9c175031a359c0b5818d02ea06046a78a9103a635c434692a883a7359c1c680e503a532260e3940081ab03545f8c1751b052f16320863f07710356548818102ea353c0c685f701a9074e3468405178a47c426b849703a626525e2c5211ab617a46ca4aad98ca1e0a548c175031e363a532cd2f02fa335a531c2db03d929862dd83fc94370b6c102816303d1151e2a393fc941b0bf4182824292cf0fcc4b385c29043259c4104a058cc618324f9c6730cfa403a4b3c6790d12403a40bc3d325b243723e1c0b723151efe87287691e1640d23cfc40d079a47023cac31314211e1e15392d68ad7170c2e0866b0a7215aa3bbc76f0eda3ca43c28fdb096d1d9e22784b90f3e1db486689c48e57400c394c7bf09751bde00f803f00c2161499845cb8a0612243c340ff84de259c041823d0c5e03fa2d7d10b0ed10dd61ba8e488a6705a40a6437580122d3c9e5837488df05148554375a652393a119c04d07ba0202092d1f71f9d00260048bf122721bdc85c8e3a81ab1bdc71d800917e203540618dff00b602dc23785ae81ab1bdc71d80091e7e2fc2004c0d51c9e00242f193c11ca5035637b8e3b01aa41c402d85af001237fc53285e121fe394206ac0090dee4c8471d400980120f5c72786f71c7641c400483cd1c821bdc71d846f1bfd0026004841308224bd464440099c96006c04686f71c76476c6dd82330a02143c72980d508de37fc0048d6727121c2c38781251e161c1c68281c3214a071c1ba4009a3b636ec0048e4d0466143c72986f71c761f0c72885d9215a393a06ac05b01aa16ba1bac375045a08ac05e812f22863222237c5e10bce39443b38e4e824b1c2c78780091c9a476c6dd86f71c764e2c64481df01aa1f8c05e8dff0bce0e8472740d5a3b636ec0048e4d03be10a4119850101aa049427b4233801239348ed8dbb0036257c21a8d050f063d5438693bd1acd0496720801b08d6049490287750e1a023c9de816b02d2359a06ace41007e0e0c0048e4d0036021c24384a11ace4e240be870b0e1e1c3452d87730dfa1c1c3c192052546411c02f84352452045c2e582490f2900268ed8dbb0036021c37b8e3b0a064c5c4af87830f021e14682870d1e1e1dcc3838037277a4e2c6b38c8901b243f43bb8e41070600fc8189205208e4c2495182f708da11bc124853302721ca439580d5046600223bbc05314091bde1e98777191227cc5f888171b761bdc7258a6114c627240298d67141a341237bc9f317e2007c37b8e4d14361e0c3b583d31521286e20783d324ce140428482471ca51bde3bb8c8913e62fc420288171b760f4c82e851d092a11ac37b90771ca61dd42ee8e51274249d4720481783e227cc5f883d300b62ab450d8d05029e1c9c0998181102e392c83c8bc508923fea556c9f317e20f4c0b590791fd24504224870d0f0604c49818e411c9a0e1c7fd8aad1c953fee7a893ab1ca617747284a1b93e62fc43bb8c8907a6286c7258405178a3fec6b3816f03f52f1620281f113e62fc41e98e4d02be4c0c6b3878309364b8c83b4a1b93e62fc43bb8c8907a6298c8ed8d67081e3fec72649f38eee32241c692428eef007c1e992d9072614e4955801f07a6286c3bb92d913e51dde5f88bc51c9600f41e98a1b21f236ec9068d67082641e47dc84490a0210143bb520d807a104c3ef92309437341401e84131436007c1e987070eda48dc1c9825524192f161e98a6326e627246b38dbb1a0a3d547269317178a1e02531ca6319124bec5f8927f27114bee1e98a63191247246dd92d921ca4f5468252d9807a104c9824a63871a4b62530c38d00b616bc53092d91acd298672083d314c6298497d8dff0bce4bf45f889c90d1611446828dbb0a064fa297ec3d31c8200fc02d85af013236ec3938a891a0a1e0c3c291e381b2067401791e2a5f7016c14385aea5b3490c96c8dff0bc24bd296cca6114c638ec0458bf107a605f48a093890e1641e438787070eda1c343c186491c824b6405e8aad1b7519261e993170ee6192296cd3171c9a4a4c1478dbb1ca210448e05243a4864b6472552f5852a3942921c4092486359c53881a509360034007809d02d202bc1fe52efa342170a96cce3b27e62d3c1e992d92486359a96cd3f3169e02646dd91011a0a4a260ce93d6a4870a1c6ff8159248649ae2f48e52a48710242e18673063548a601f840d27121c2c38687730f0617a42f083ad262e394c728855b14863932904c40907f9474e36c86a4a2933c540e7849301a64ecc38c50fb878a1da43b692290f0a14040f950958256309a7d5cfab20f5185e30b854d1bce179c6ed41b981b606e222ac475078106e601a81b9058a1154087472d88824aea30bc283223e36ec0468aa106261cb40de8617048a00ac2df833d011a0a6c06790878542226230bc2831b760c4c4e085be8a37146c37b452f8c2e14ba81ec409227215347a985c4942310042ab80391421409600f9095246d015e02b856d07793ebe2f0856126613e7e314843d08c50ad608d815081ef14e411e812f056a03da7bec03f261601827b8c3e924d9338633c860c8d67224c15188988a2f00d467044b1896207e435985168997132c98d4f698cbe47ac7ae93ab0d1d0bb636891ea83ef0bd430981f705da3da47cf4f6b8612)) (q (ReplayFast.packedGroup 6 0x3c00c866b0a722dfc26283930ee21db438a8785057634bc2dd800f006200ac01a823b0946155c1ca846109824be4313854d0cae0b9c14b86ad16fe19ac00c84730d06131429c83930ee21c543b68785057618ec18b80ed02d630747f48b7a862f0e5401585570a9a2dfc01a8461047225242c2831685770aec2278987131625dc2ec85e70a22140c1a783608577164c4b0896d130e262c4bb85e70a060d3c18f82ba898b39d4688846116b62ff40c7940917fe397473b9325038624aa260c0350aae0e54230802b047215342c1855b0c7e134c5bf84c109e6344473a802b0062003c00c800b0a8a155c2a685bb0cd62d6c5fe818f28122ffc72e8e77098a0ff42f683ba89e700ac2ab854d16fe0e5401a8031001e00642dd853907261dc43b687150f0a13cc2c98d2e8ba7127c95d459397622c449c485d9125e4c5c69a8f231a6113ce22783178056155c2a68b7f0a7200641c987710e2a1da43b98395006216ec60e8b7b0bb24cc47f48a171da23a745488e4b0d4a0c5c95d44d388c20efc7348eb31a4a113c260c9490b2a26221cac02b0aae15341ca848396fe0efe1698e68876b120c45c43958a8a08e43b184f3077e160c2a6800f0b7618fc31385390aae00ac82183fd098a102c31a86770d021a3401a8019001a0ed42248ba90b26130426983950ed23c3c2e98e490e5e05ec0c68c43161e335401e90490149174e2f18e53031a34da269c4d30bc639240c68d0e89a7394c0c68d1a898319dc346868104721d8c27983bf0b0618fc2a286270aae00c42dd854d2086003c1fe84c5076a2ea42608bfb0bc6301a260c2390ec613cc1df85830c7e13040158031003215142a685bb0c4e14e482184d308920e543b487730ba641bc2b845d38ab6304c56f933118150efe27984c10c6a1d8c33b86810d1a128c01a802b0062003c00c800d0aae15342dd8539077e12548f383fd081610844a9893f25763adc35c8ba9125a174c6018e3d031a345a35cc95309a6111c0b5846b18be4504277ce8f0bba3a321dfc3bf0c7e003c2a285bb0c4e13bc82183fc89df13bc1df85450a9a108c2b844ef877e13cc26086350ec61a0434684a3006a00ac01885450aae153429c857309de42bc720840b0e62174e35c8c20877f13cc26086350ec619dc340868d0946003c2ab854d0b7614e42e983bf0fe20ff42ea8497127e4aea3f8c035005600c400c840b0e620e4c3b48f0f0d722e847928c0e8d73018c8a080c9268a238447586b911cd1cc66018e871cde38f45b08e8f1a2e2fcc73143bf8ba6130431a87630cee00ac018800b0aae15342dd8539077a0efc21183f90c824aec21d84d302d61cc46018c9b16c23a349698fe88e63450461045d38056155c2a687f689df00ac2ab854d0fe1131e472858511711306340854d0b760a5c2a6854504721a043b1800f099613bc2e984c7098219dc1da85828907165447343b58c7e00342a2854d076a111c95d43b5876a1cc424145d3898a3cbc2c144ef899a003c265868d001a174c2778f592341174e34685d3234124ae06a80ed1255174e26684c10c6a1d8c340823b005608e400685570a9a05a44988211041e3cbc3fb85d2926313042668169098e24c40f68129088d24c626684c10cee05a495d82e303d918d6340854d1e5e1d8c33b868d094600d40158239006200342ab8d07085610a42128953215e160c31a84c7175224b46108d3301aa06340c0912f1b7d24b6498892d12661ae476e4d078d02153479787630cee08e400785450b76189c1fe8d95208618fc2c1893e953f394c1418e2c8c6b15342ab802b12a60fe42058035006200640068539127e4aec223846b18be2a7c7298e8f0c6a352262fcc0f15ca465c6014a9f92a6102c54f8e871cc639bc71e8b611a2e2fce284818d24c52a7e1c9876d0f0a102c8a0816b268e317c833493f953e2b242ee8ac68ec715342ab875380560fa2396c93f190118d60c6914089e71a042a685bb052d128e2dd84f30cbe18f42a2862709464aea279c65f0a8a16ec31384f30d3e18d2279cf5d0d021a0c2dd863d006a00342a285570c4e3d8c33291e109e61aae23084468ba722e446288cf11ce3e0446a44a38cbe1aac007872d0d06174c2518f008e5b197c31a46a58016108c1dd844120dd18d68f5800f0c7a1a9433291e48bdb1904330872c85771afc174835d0ec61d843a987eb057617b431a4be79bc2065c60d4ab595222ad45f34ba9899e42ca10fc2a9043e40324fbc9f701ba2ea40c88bd4979f09cc015808317570c0411e40dd81ba341c5d58bf281bb27dc5e74049809203726a8ce29050e32da183c3071aa20b9409084fea06b018c5e95031854a0dfa811c3451f050dd636382a306b9054e1ba8dfe80d70c2c08d806b02a53fee0b18f529fb708548064f878b1228b27c2c59514592f1e8a983c094cb336406a8bc69197232c06a8a649ca303a4697464b9f0e192a4ddc9bb1f0a04e221fc13f01f10e6e31f825105c901b61cd87af047610fc08d8a2500da4ad2720c2510ba92eae0c2818b175517be8c890228a7f40842b940898912104c0448511271e486c2e680a90e3e13aa29ec53d0bde14fa6cac405085648ec80790432369363e34182c5258108ae0ef822a99af155c5504a238a724a3a0bac3152575035606a817514462c8a5f8ccd7224d288e5f881d3831a) (ReplayFast.packedGroup 6 0x493234bc2d71c5a45dc1c38f1907e64372325c3871e32074c1f98b3d18d6007c86e81d3070e37641fd83f71f6a43ec6fa42d79262178416b85e70536074c1c2838712ce394c1be861106aa2004423864b07ca01dc419829f107d192e0e9829b0bc20b5c4b3837d1ca6179c3088355108e0fcc2e0883f0b4e0a7c4194611a55a37e22c3d10b0f010b5e1fb864a83a70e1c16b877703a6161c71686970c221fbc05b8cb10bce4ab466447ef83a6161c4f58e2d1836179c61a854d10420fcc377c3f723c11a5e78c80bf18360f14608461185ae0e141c386110af21a5c05f83e505ae44e44208197035e08647298847064e0c7c43289c110891a5e30885871c5a074c2f38c1a8c23074c61287770c220b5c05f8697003e0fcc40b4697a55a2e52308c77705ae074c60d80bf16f2007c1c38e9b20f61c6438d876b0e0e0e4c91b853904aa074c3778c1a8b0f074c3bb82d707e60e1c06180c5017a306c78c8ae9174a184400f90dc83a71ddc16b838700461a5c05081d3018a3c6403187ef0826161c5b7803d21ea3cda2c3c385070e0b5c0e980c50d2e02843bb8f1900c615e41f28587070a0e1c16b81d3018a1a5c05087771e32018c2bc83e5054e20d23f7c385070e0b5c0e980c50d2e02843bb8f1900c615e41f280231d362de47be85878af2008c0078255218e09047b6853910c60e4c2c392ea8aff459c85b857f2281074e0e987f50d2e1ddc1fd83f307160e140078389002a3aec109816b125a11243f78109031a4f945598e530cf61362496c3c5004624ae2d783908fdf1ddc34b87f5042605ac0e9800f002a11240848d36842743b490041d38fea023434b80a105ae03243bb8389070e051493482210426081c03a8ebb002a0fec0b483f709ee003c00983c510b6217441587ef09c2074c6a247f5870e3a923b1c61b04ae1dcc7d746978eee0b5c00783870d2e3a6c65880bb017a0a545bc8e2d125624b42a68ce501211a5e3bb808d05ae0e141c38697018a02f41448f1913ae176466546978eee023416b83f3070e1a5c3b180bb1e32433437a47639c5a03242f3932919911a5e7168a9f0d2e153418a83892576179c564469787e6003c9e482448afb0a2474842d78eee15f416b8e2d070a003c0098387125e09bc378457d9d7615f42bc82d71c5a24c4031800f233e3092308c38718220fec1fb8fb521f630c22bec2d7050e38b216bc3f3070a003c16b8ff71e9a1d8a16bcc25070a0e1c16b86110afa3c6473383cd16c915f616b8385070e15f2325d23b1595184616b8385070e39cc78c857d87c6201216bcebb070e3a942be8931100a07c400782d7029601e4308938310251846498880503e215f43bb82d700f21fec0a181450af21844141829d145a200407c87fe8c2310341fd83f307160e141fb8fad1f7611249f2850109a22acc81d42d7900a016c2bc800f002601ec3fa85a70b52168440788131022178430882fb0c8e1f4c3dd869705ae192a498c385070e3f6473e457d870a0e1c2be87bf100a48b451c8e8e8f7f0e1c1c283e08afb0e2c1c3800f00260e143df89310de23e647398e9b1d920f1c40888050c0624b4409857d0de924c61c2838712611efe1c283870f7e24c64a98a128f7f0fcc1c38931127e3b2461a8eb120964f6489d93bf078a3ba46d2816b0f7e352249fc93107e60e1c2f38c1b1d36412c9ec913b277e0f1c7608d8d02d61efc6964931870a39cc2f38e8e925f0e141c38f19142524b6551829b07122a7c0ba882092573b242ed8eca8fe305dc3df476388c21d8a3bbc3851cf91d8e9f288068ea70e140078389002a0514968472f957a4e4235cc04d20991a963b6878503e5029620a8043039a02948ab90188cc3153461046358bd230d22f6c18b1bbd164e06d817489a7007c1e98f92898b1cac3c143bf81c24aea1cac2d90596270a076c54d0aae1d4c07642978bc638b2128ca911f3a344a076c239072a03b414b86dd04a2160a06ec9f701ba061c0c5818317650a5e1ca82390a9a16ec12882970b050d867208f670ba909462a2854d0ae209441b08f66872b03b42808395006a00ac01880190aae15342dd866b0a7217b42698593077e3a045c38ee107a60e4c207924e877f0efc5b08b17098a2e32269c5ed072a00d40158031001a155c2a6853909a517b607680350062155c2a6866b0a7217b460b85011a5239bc0c7844f208a27122f6c3950a9a3b3a2c9cc29176a300c6178489089e4a7c4e244c58912063c3b340ed872a00d401885570a9a14e407684c509e7305c75e8d29226a39ba262c0ed072a00d40158031003200342ab854d0a721314269cc210982134c73c83d3226a450439d817d1f224cb466d44d39d0230a469d83d3228205ac39d90151521131633584c1077e3a046148d3b1dc20f4c207839322821db40c687851caa10d434185091dd10efe1df8bb5180630bc22789c507a6140c3bb43bf898a3a1c1df8d16898b0f4c89a83931efe3502260cb8715ca2d8489a8b16894718fc31d858286c316ec837923d06c111ce1eb86f6877f063c5ff43618b761a94837866125750aee36f8f6a81db0e5411d80350056155c2a685bb08c2130414b92f90d0603b41df8e4905760c5e9578e68857725844b6831f12ed03b62a685bb09820a5c34186ad0c4e195c17384a325f211cc01a8557072a118411d802b0062))) (q (q (ReplayFast.packedGroup 6 0x19143e987bb0fd60b5440784330b4e2b1c4f944338bfe005400780130dc23e848998733100a10cc75c42d5890220442ff9133102a004c1fb91fb05aa0a9489e8699107a02ca175c5ff013e07ec35b88130f9216a42d282ea90d71fec22485ff070a003c00983f7002a21ac29f85d50b361684175880503f61b847d084331cd121ae15283050bfe1b5449f483d89ba137c41e88088f6b1eec2e787b48447088c78e48558ee64a8a41cc7ef1072165443e485189c61fe229fc00f00260fdc00a83871c8214fc2ea484f9f321bba421c38b07124e5241fc63b0c7a1b9a377c6ef0af6160443c45778fe23562240c38b070e15da23ec2db05be0a02094c3fb07120fdc1c3847d090204a427d483d87120e1c0948484820701740818886906f495441b44e189c221ba3a6c57900ba1ab41c583871dfa17243a68694906f4d6c5ad48338bee4e32098c3c90261207e28089f68f7f007c93b42d3871a0b4a332c63d0cc91e6635f899e8d23008c1c945438a86444a327c30f1eb50aee30f82ba80af108c02b405d8cd60172228c3c508a1188e96e864e8c430f5c87a460388324fe22fdc3c727ed168e1fa85fa80a3014480b459d85b64d3a264c381239d12d620293ee8923061499943a7883612421c7c18b145d017604f86c1071e01741d382a910250e9e1c7805d013e040c1d3863d096a259c1be43a78d8222121c7c05d061212d41bd863b12cd0bae4078805071e201a02ec623013e1a4455986230f32210c30c809f00ba211c3df86030b4615e42ce8833109e214417582490a5a1d242ef856080bb188c081885710ee212c264884903f60e3c42785b90c420e9c419932705d6206402e813a8f5f073c6a74799a2222aca25ac623013e1ebc25a86918d8a213225ac6230f5e1e643d786230d22132442483fb07e6207c26c84b5156e207c424800f002a20640848e508f5f1a443d78225106e040c40a4837802a088c10883090c76004c43b812d243a46123d7c7af0d220c241bc833b107e1a423d7c09f02061ebc3488309051247fc8e947af8d8a21d23ccc21b10011a4634886c1013d0bf617e833b06f11a4604f862310a61e6441b4103813e040c3484799844a204a3bbc38507121eba34bc38714711a4635b86b11105040e0fd809f001e1a4434b84c90eee444441e810310f60e3c3cc8864907b1ac404f47998c06090a3bbc6b110d51a5e35886bd10e51a46311809f0d622152311c09f0c461a443bb462386a6027c34b8a91110e0e2c1c486230c423d8a311ca9103f6027c43d8abd099221ac30d838f10ca1efc30185790b3a20f443f82f105460924296874889930e140078389002a1e6431193b709920c0c4dd44c9870a0e2426489d695231b1c04f49f7952227da59ecb3d01aa2fb40bb8bbe967b3404669817b17592c3e548884c957b1b1c3678872956f0884400445f8c520e141c4845e95671a5c04f4a918d9e1afc43a483f801e20fc122467b8d9e19ea509c34b048927de35e885690ef0e241c3887693af188c22f49bb820e11924c5c2ef01d703ac4dd4989801e189c7bc4987868e3cb24bbc2fd218d192e17e823c89e313c466641018202192a4b0c251174d1d7e1c2838707c50e9e42a809f07120e1c34b8f6f0d8a1ac4428884d10ae0e9c43b884a8a7b1d7c29e49498c52354a49fc33d06f124c63318f74925f0b641bc487789da11f2377c87d0b1221da35dc63d0cbe403a15cc2e905711abe1c2838700ee0f920fdc3f3013e07ec35d892f0d5e1bba497c38514fa175c53f48819eda20fe2dc823c9077218c2ca88348d770e1c0fd86af07ee48ec2ff883b0d760d8241dc3f30b811aee1f9838b07ee40ec32f8f888d5f07ec04f838507ee259c53e86af247629fa357c385070e29d431e863b0c7e157c43e88810d5e1aec43f833d10a120de41b88710d8221ca41bc6c50d96220a352c6a50d7e1b3444247778d7e1b1c44346a590ae1adc42946978d2e215436088528d2f1b3436388828cf71b3443841fb87e642f20e9c03f2361027e1c38ea5013e30941c28e7d0d2e074c72981871d760fcc1e281fa83a7074c6f5809f184a3aec1fd83f307ee20dc3bb8023078a1a2c41d8ab30cf6497422485010d4a0e4241dcebb0eee1a2c7694837870a39f475d83f3078a1a2c41b818103f520de2fb8d3e90430c14818467b87f60fcc1c583891da62acc33d937083f345ac8a881f92149205e4e48df08feb006c7e047ef8b02161441d4577849a15da399c8110b9e205216bcec1231e3b1204fc2d715460fcc1fb91e107e6003c04f82d71546074c6f08777036a25540d188211a5a3b046c68539138a1ccc3b781c90e4a32c455b809b16f11a5e0e98dea8c9720dc2ca887885af074c1c2800f070e0b5c716919f1faa45dc05c864b1cce373c5b28c9f079a1a5c68d83ed026635ec5388e85003a4faa34bc1b7033a3a148e48d7a8c970b5c716800f233e02e48bb83871e32192c3f78ca71606007c01f86970ee21db43848785227e2a2462781b719851fbe16b8e2d22ee003c8cf80b90c960e1c78c84130fde2dbc00f86970ed21dc43b68f0f0e121e147d8914303f2499a3f7c41305ae38b48bb800f233e02e43258fd50fde1a5c00f8025163606dc0ce8b8b165a4f4454447ef870e3c64021914f07f60fdc3b487710eda43ec78787090f0a2e4480981f303f2) (ReplayFast.packedGroup 6 0x24b44fc407580ba004c1c2838700ea04041a7830900ba004c1fd838507ee00541c383e30ea6117c09480bb09ea14144348823103a042407481691a4a347c6448c44861304041a7801307f60fdc1f986730d060e2c1a9820d09f627cc320863f24760c244f18ac3104e173c41243f380260fec00a81690cc608341c5835282131d4c465410180ba133c08080150866003c29f81090c560fcc16582dd0f750fce1a084ce85c70a1c0634101899e18ac02e8433069e119c17186ad0dc21b7408088571092214c40c92590fa63d7c7fd866310520be447686411095040617186dd099e004c10d834b02d601741e1801307e60e141c389f30b8214e48a0854d046e0f940808a3b14de19841aa80c114ad133e02e8385070e0f8c009805d00ee431a1c5c63b0c3e403a1a7c38b0c7a197c17c805d001e0d3c2d38244869f18f432f834e89031d7c02e443380260e141c3807580ea0f8a1c5c63d0cbe017400986af069f262480742b98c320ae437d867080bb01742ff82fb8c76187c26742f583463f5210fce4907a20d3a081d1f524a5017608182f500260e2c219805d043e1b9c3728977237d087e10f805d26fa0bec31384ce80bb087c02e838704ee4d6a219c10307e6170c4f98013054e01741c384a326fa494a1c5c5ff0d06040e17a8013013e1a941ae822510420bd404f835d00261a94112810307160aa41be438b868e431a17dc2fb00b90d762b7848111090d4e32286eb013d0d3e72483c51c890c26184887509c220c2184c309105e137c416430989c6139443642f580ba0bd417dc38714724d6c13b85b285f30e2c1c486da85eb1bbc2ff42e38026086c97b421f8d2e017602e885d043e211c367809f05c61ba4175d2dd13e50b8e2ff821f108e017442e86cf013e1b4443186bb0c4e18ac175885f108a1fa43ea87511dee210210fc05d10ba17fc17188670bfe0bc402e885d0d7a027c34186df10c60bd417c83050866087a17cc5ff00ba217435e809f0dbe20ec33342f587160e1c2e485cf1dfa218210fc8630026087c1bb881b041a0bec326882b0fa6138c3f592b285e30aa400942e38daa1aec04f861f0d96218a090cde70a163ada02ec05d05e2218c17c88670d6e027c17182f505f60bbc423881b108a1b843bb80f910ca2164090811d10b60d4441542e390c6219c35b809f0866004c171884705560894370830510ca183c32d86470faa1dec1bb831d0ce10b8e43188670d6e027c219801306a61b9c30987dd1ee60c243318615108a0a9c431843307160e2431582ff0c1a210411b82e305422a7452b4309869e1adc184835c88670e2c1c385790b023e64430437584963d3a17cc2f110c6017417c86d30bfd0c26150884085f3004c04f86cd108e0aac112830506fd0bc602e830d05e2219436e8f1e85e319ac2ff405d906a10cc431830910ca017435686e30dae211c43382f105460d3c1ba82f910c2173c2c282490e9647ca1bac43310c60c24432805d0dc6211c36b8867069e196c41a82a305e21ab42c883750ec21fac34a85cf0e9a21822c8c30910ca10cc431805d0dc6211c1938840861310cc43180130dba027c2d288670d7e211c1128309158110ce41a8013001e190c21985b310be1ccc4328591013e1b344238225130e090a2c8c6ad0da6164443382f90fa61ed4430473387e6468a219c433013e017435b886510ce1bbe31386ba886710cc42386e10bfd10ce41a85950866219436988670ccf27cc1fb863f24764df456385cf10c1185618f88408c27191c309853f10b110ce1a986ad0c8619ac41f86e70cce210c42283231f090bae2bc838b070e189c427810080270bac04f80130bfe200421986cd1026169630f86ba88670bac04f801310021afc40a42eb85d6004c2ff838b07120fdc36e86d30c2a156c2ea84330c5620142d28733140a29649288ac68b4b156c3f782370ddd10ce17585ff0da6205421985a50ffe10cc1a787f905ea185435685810ffa1f5a3fcc2eb0bfe1b74409461585d617fc36e861510251b6e315860c8c2b1b6c40887f9100e10cc17585ff0da620543ff87fb069e18543fec31f0ff9201e3fc84330d5a166c3ff880f0ffa0c7c7c348058b4a10ca3fcc5ff0c7e1eee31584ce8db70bac2ff86d305f2204234cc65f0c3e4362175c01305d6027c96e867b93e617fa233c10508cd191633d884d0d96214a175c2eb101916a640f8b0e8b4b0a843fe44cf87160e24502443380262002175c0130d9e200216ac2dd06ed004e00782d50bfe0fec1c5838900260fdc00a84cf0daa1b844038fa1102a18a4175866308661832267c5ff099e18a435d85a48adf1af435b88708a7f0e141c48948899f0b544034467870a0e24267846682030e2c1c48839020218fc17c86271ec9120635b86cb10e90be61c583870a7e15ba16ac5ff0716003c1c48013002a120404f85a90c7a197c16a8fa10d96183430f881285ab17fc2d48f050ff21b6c4048119090247ac26e865f0c7a0b5412a838b07121834313861f02020be440945a98902169604f85ff102a1adc97c881289030b5412a85ff07160e2436a86e10cc612044c4860c8903205400a800f00263e8417583fb07ee10ce7f7923b07160e1c77e873315850bae41e885085ab11242ff800f002600543fd886b2266120440a88110e660bac35686e10dbe3e8440986130b02)) (q (ReplayFast.packedGroup 6 0xc22166cc650f0607cc28082cc861337141f9840d1bc636bc30b83090bd21bd47dd870b1bd614e428085030ee61a0c4ca8de507ee36f4853467181be4aea1c4cdc5022215bc1c482890ce119d63ba876b0d2119c60078287078a195433a86710bb2178c6fd868123ee28247e746758426176463946718bb226e2334c3c502220a1c59d86458bb2018a1c4c645071219a46d783c50c2e179c2f486f513de14e48748c751bf228f487f46698cd237fc6d8819304260a5463146698bce191e9948de687134ca41c44645965e17841848b3b21da0a54577464382d61caa300c00f008e295428b45a9801e4eaa2b7cbd309b6009c8cf83a38746030426d43a3874636ba22fc6811c590e8e22f83a2893f0e5414c43a38ade03342d486431b56318c6d88645001e36c45138027081206d47ea916919be068c7168d4f0a1e4f6c6d9842707fa127424f86471b5242ec2a3860d0c020e8a323c3c514a519162b78c631b5636dc2ec8db5036a44c466f8da9089e00941e2892a8c8716a42b780cd0c86009c7ea81a31421190e0138fd50346353c0da856f22d2190c32285e91bb119163228647078a17a46e746478bd2373c67785af21c919166338c3b18ea0f149a646438bd237c2308c44f20061dac25e91a5138916a66d786110ade033432185a9004e19122d4c00f08123c8c01386470b52370c6e98dd50912140c9448fd519c605ac3b34667889e12e22d4c5a9078a0f2c9568dca8b53003c2048f230b524a242e0853922161da43c093171b922714674464da38e4c5a323c56f18d5191685c8fd48c8715bc06693290bce17846fb463f8fda1e02316c5e71bcd18a63018e2c8c2b19b4287902724bd18461f9856f019a009c3084613893a3e5a308ca69037e183e2e785ff8c0a0c6a2e7c00f14aa0a4c90e90a1212916a699485e71bd90fce1f98dae8b4f003c52a831b0532181416f89c301f604d22d2c3c51b89166e2448503097515be7a480b509b7044459940b1801e00c495580b10156482400b86690717111495d4353a3d617520bbc177229104461c5835302211196281895e87170444838838a82230e2c088846509b5137e2bd933088cb044426f838b1ba20f3423282870bb2018c5ec446588ca0a6c1e6856f080a166c2e085c30a7215542a28677072636543b487710ee61c2496c84730e5a2e622cdc40d079a37dc5ed85e303a637ec93385918a02091a2b7c03f079a15bc2c8859b051e018c2c2857b1fd641cc348459b807e0f3499880750eea1de4386876b0e123fa43488391211612cc6f64591881a0f345ea8bd90bc6074c5ee926717ae0a3c3018b988adf10341e68df71bde2f6c52d85e303a650240be931702d626e46fd8ced1a9e37cc1b58683058a036483a8ff88a7f1a7c1b0411189be14fc1c58dd104ce2f441e6805b1b8e04446e682870bba031c6338dcf25a64ddc7f481931b710446007854d21ae09c494e9287051e031c633848b02224d447b486d1236514fe26f838b1ba215e41e682872069138e00f83cd00b61e0c3c0876b0ee60e4c820933089b7136c6e544df8716016c27184df09f7379c2ec936a89bf06dc26f44e388120e2c6e883cd1e8e44e426780b902d6138c2ec85e309f6371c6338dcd1b9e180c6e48489262e140c26244fb9ba20f3400f85c10a720e4c3b487710ee61c2423944e3879a372c638801f09c3170429c8faa89bf0f8c41944db8bb20a246e644cf80621206138908288cf12548ef438b871636ba22cd3c11c590e2e6e8838b08ce1204202805b0bc217a42ab90e12072116422983e7099e158c87485bd147a4412267d0e91bf512061e685e704ce2f646e58617224a17a429c90e91bf1119e1c5845f8bce17a49e0861087f71be409c438b871642b41a943f38bc237a21c5cdaf1ba20e2c22f83f31ba210341e68467262e10d46e283fb0e160c245e943fb8bd237443b983fb2661119e232803f079a1e0c3c2870d0e0e018414f8ff517a5117e01f83cd1b8e2f546d883090c2e282c22f43f3871637441c4857907e636ba232c01b003e2f421f9c03f079a0fcc2f08bdb0612185c22fd1250e16441c3b18fac8867095c7d743f38bc237321c5c3f307150fee2ad83f79fca290c6f543f380b63d2414a80cc875b26a4224840922f617140b5925a87174ab41c4c3890bce17646db43899bee17846da4387819a3d221c2c67321d50d7681c90ad07cd0d4e02d927a806f003c06c8037002d0936126859b1ecd04960078124869f0a1c64a432b80122d3a184c61724950bee316902c85f3123c3e642f189ba426a175c04308322a94001914c85ab0cbc19588cc85730f4c0314253801e094c00b41fb8b063cc44a64129854e0902084c94d1ece160a080c3cb0b0a136a074c3230571027e00d8f7c801f0e140078a770cf607ea044c1cd011101d620681f323720eb200ac73b228230a45ec8c1709222ed2009c31303d5003e2ff834f0202003c00985a9013d004e007810105d5003e00780150692004c10c82ab1eed003e00a83490026086400782f100bb192c1bb401585f60054080834f00260d4c1ae809f0d0627cc15482d4802b01740098385070e4474080805d070a003c1c4801500ea24e4314843301d218ec232810705f219d488840e9802601d40808939090202ec3148449069e0e1c1ae809f0cea403c54389e1152e) (q (ReplayFast.packedGroup 6 0x1e7a250c1e306ba2e7c14a81e288bb078c1ae8c1c88af2d349d28d008233046478d435d881a04441ae845708ba4ab4088835d08ae1444050840d081244e40b584a122ee11b41e28f9b096e1eec2d791211d0e029471e44b794fa00c42e744a18812044428880430142254c25b914f0eb617042e18e870aaa15143bb446d881a12e222bd2ad0812115c8198e8088af010c1e2914f1dc216bc3018d991dd20724226c51528010d76206811106ba117414a811106ba00c42e492ad13fa326c911844d1896173c25b444d95121e1438387810ee61e0c3b583c50a2200fc3f4801f254e4cc41c98061089a40221aec35d255a32fa1aed3f306ba102404d84090db64ab45c38ab91d021e3c28a850b1dd2168c77043ad80860eb45b18d79079a1e7c8e1914f0f0a071c744870709424e948ee8d18875b161c54441e383c60eb423684568973161c8e0446d881a044481c83c3183a47043c08f0f20f62e7a22bc1e3075a04443308457185230cc60185110bc22fa43ad905315c9115e0f183ad0222307499485110cc2031c22b85e108da09c482c848a88db2b543ad8bde88af30143ad8ae6875b04441d68457081a117689c8557207243840b583c3089220042a44457875a42b476743ad88ae11741d68111227211b425b91770972138e2f08e0a897345dc89c83c5244612e42f0940519fa06746b044b9a2ee44e40188c4b036a06742d344b782222d8457f895324461f4a236ce8d198e0f1491194051a8e06746d1445d88ae0eb47738b8722ee1ffa1d6d3290759115e088805b079a00fc22b85110f3e1d6c3c28707274a0eb43eb44579d9e016c1d6cf49099e03320f1c1e3075a138c22b84b922622b7a22bc4e30222117428881e3075a10341c1805b079a00fc3cf87830f021e143b98707240a4e9431c8287019e307c23684570aa2122480190e1089214944ef84b7101623c4297921a89c7044422e81e3075a1984271870113d22b94601922310211c064099223265226b43fe8ace89c7078c1d6811108ba1444206838300b60f343cf87830f021dac3b992050c72308c14380cf0ff6122423684e313ce300c1f2880f254e200c30d870089c7044401f845d0f3e1e1438393a503c60eb433084e313b62eb43fec035048a090417f8a67009e145a271c05b03c60eb427147fb8eb6300222ec1e3183a0eb622e87fb101a04442069001078647043c190030a2215441d647fb88ba1ff495693f30ff51ff60888511079a3d243fe8807255614e44078a7d0161203e00f8338900f1d6c74347fd82221e7c01f87850e0e4e943c190030a2244e42a6816b100a1ff490b866b25391ff63ad8d75033a34522f7c0b91e91117676882870bc238920f1c7fd183a201c0f1845d097327a49fa8ae488bb04442888429081a44c481c90e1078611248e0878320062a6456884a1222d078e40381110ffa078c60e4457a6762ed20f1c79f007e1e1438393a50f06400c288842921c2112454c81e3031612e4243911683c72ec487084010852115c22e880f03c612847f985ee901f335c5de480782221ff460e8807101e300c409d32915b1203e08887fd183a488c40789e915ca20463008bb4901f0a1c99484e2900f144402d803f0f3e1e1438393a50eb62eb401a8287180615344ed80cf03ca42648b747fd8ffa4ab44038809101b3d2481c80b507cd20269f98b60900f016c93d8a7d0ff12016801913902d6123c25d88018cd628aa3fec111255a200428887fc90033b9c14387ff8bc238c23fed3f30eb61fee4e887f981623d223adc1f30f0a1c1c3c087730f061dac1e2801f0f1e4a9c1c9844d0eb51fbe24d85a48f8b1f1471683591bfd1e3e01f83cd081a007c0f98075123e1e0c3c081330ed61dcc95383930756186c3c740978182025a019c511280a00cc79e917f1531025e0d180968ef7109c334877a875318dc31c83a88fd7109c91e8fee8fd30f1401f801f123e4cc40308f6107251f76247872a8faf326c68b91c9251235da3e9cb17280a4a2459447cd95d64a245764777884e1a543bd44e38222307454487770f0a1c1c1e2838d007e007c88a84e28f8b0d543e247bb9d02345c64d93a71aed1ed628580a48ef7109c91d8f2707f91de6099891e8eef2b9c3b1c5e115a9047e01380b5023d1d860c5817316391d7e066919e8eb70f1401f891f2662018409b852d049215842f087488117022c6fe4701a3da1c023a9c3930e9b14e495544fb971217845a344db884e19a2088cdd1022213ec26d462d8cf2170a26dcdaf0c5a044626d91310221012605688ae801f003c024474b801e2982036c00f00d917be00785ee80d7003c03544cb801e132a093c00f024d1cce00790a0826b003c09a46fb801e3cd2095c00f02550ad600782b48ddf003c904411b801e046a371c00f26391b6e00791b48daf003c4e646bb801e46ea357c00f2785145e00785168d4b003c5124697801e45d234ac00f23f919ee007919a8cd3003c8c845af801e3c8a2d2c00f1f9d15be0078efe87fb003c1fe4017801e005a1fbc69f0a490e2631285ac822337141e2856f07120444184c68d059904462b783c506120e240888655050e4dd41fb85e30b4a4a3c29c85af0d21169640b8cee87ef31b44e48c3a87e71d6c6f8411180460f1408886690bee2cd44e48b07051e2bbc2d7936e861315bc1c485a50bee) (ReplayFast.packedGroup 6 0x2341d28033079643cc0f14033816200c4045840d074a00cc1c393f30f3e04448e084910f061e043ac8f0f075a30f44f682f5187e0d5489c816b081200c400781d0870f00cc058840301160e949ef8111081a47043c187590f023c3c1d6803106260e1c0078c85188231dc4fa818306aa10240e8cd8703a10eb62068f24870f00c405a80472126059400b4159832e424a058c4030116023420683a50162353408884a10a220f2c21a80330f0205647878773070e12440e984090c2a4e1496a8b150b5e0eb21c3c08b070e189c31f85ef15e9189e2f78c40870f0f2c2068511086a1e043b98f0f02b2022c9c292d5075a189c31f875b1a2902c6201808b011a10341d287ab0222128428883cb086a0e1c3dd849103a63d244d980b08f773d243dd863f137e02c23ddcf490116281c05847ab88060e943cf89532272065c81e479f80661e3e0cb91388ef3179c63b440388061de41e580332242100c85c90108ef31de41e190388ef317fc04683a503c6065c8bd47779cfe34e426f8b848eb710242d74627881216bc8bb8b5e8c1f45dc58c45ff889a151e20389ab25dd14be2fb92ee898b176469e444d942200cc226808b1a2635cc1d284c5022202340f1852f16ba45dc2a4452f807e456c1f69181274a39fc64b8e830e0610a43b993310bc6156c8548e84898b353422680331c0e40f42f38e80806700cc226808b011a10341d284c50bfe42448be811103c647043c087730a5e18fc8858c388a5f0e94848811122fa45dc2048aed136e010c8a78bc90a5e2cac2a385c08bff45dc04583a519a62c7c31f8d4d022113160198409081a0e9424785ff212245ec088816b0a2213148e045ff806645dc204844d01160e946a68ecd02225014620863f15e900ce3bb844d006628446aa40339e921d6c2bc840d074a00cc81c86270f06470408880bf07cd00ce7a48777006611341d2860f022217fc31f8b3e8c1f103405b860f18ed1dde2f3875a8ec3037c6c3475b8066113404683a503c61d6c50892ad1aed1d6e2068f49017e02dc81e8a1116c2326c01f90968c4f123c80186268c7f007428887788bff009c08894050bfe31da307c043212d136e0d78fd48067022c307863f0bb233fc0198295187900ce045863f0c1e176467f8ccf089a33c41d280330222100c018808b2272155c0b581af217628ac29f84db19f518fe2f3860e8c4f44e4870855702d611248698a2a8c1f11340458a11255a345a2ffc0b5233d14fe31f9316889b02341d285ff0222078c307844d0a7e137c31391770cbb0a1c57d4627811a0e942ff81e30222183c226853f004a1024270453f8116336429f85ef188d14fe0458f3d0e361c1c3a284730a7d1136307808d074a17fc0f181110c4e113426f865d0e534fcc2f38c7c8e03284c2e2465d8bfe183c1c38f49139602c2226c08d074a078c088808b2272179c0df8d5d22d21132313c08b0bce33e2307c08d074a17fc0f18111011610348e0922303a6183c2368615a2ee17bc575460f811a0e942ff81e301160444911840d2382074c23685e716124fcc61e44df807e4e940998703150a1dcc26f45ffa27206bc2d3c40925dd14fe8bb8b128a5f45dc5934467a4424c5a22ecc9d193e119c64c408b836e022a1d1c68105922fc20cec5e9172d05263b58752811702341d2845d01160f141e581e3129e052473c408b88ba14bc045819d0a7e0e8a2aec5d90512330229fc55d074a14fa2aec2870bb20a2464e45498bce381a297c19d011611741d283a30a5e14fe201855c8a5f179c63b8a410ff112e67a485ff01610e8e0ce808b08ba02341d281e3035245ec2a48c9a833b14bc25c808b08ba00bc1d284090a7e3f548cf9177238a06741d193431ae63cf438d874517920a24741453f881211741d2853f0abb44e47a485572072438482f8077260d14fe29784b90142022c0178a790f563a0c89c8f490352173c066452f8972022c22e808d074a078c2978e80897310341d291391e9206a425c83a2897700bc7ea81a90ebd11360e4844d1c59022e0459139033a4fcc0da9177005e183c2d343fd8bb2321a085c10b245d022e22e802f011a10341d2840907fa4f5408881e3011604648cf80b915f6074c2ec85e3260633046618cbd0b820eae213853e823302341d281e3070e179c2ec82951c65022e04683a527aa078c08883fd081200bc072840d0a2247043c181d301163f548cf816b01721f743e6408b811a0e949ea81e3022210348e087832006074c288913902d6067430a8f49019a022c4db80b0811710348e087810ee61e0c3b587352006074c2888383091e4cfc54c808b100a12ec32e85390726000400185d900ea0eac8b0815d13a6157408c461582d610247a480cd0db6121c39443fd836a10241d2808d00864f5408881e32512453c2ec83fd0c2a2e246cd801f0c423cf230ac5c30b8214e431384db170a365c0e491a889b7180c26d868e87fb010c2ec914f08120e3420691c1280a074c1d68b1d164e1d84213860307fa2cb424386148c730f349b645a3a58e4cd22a8c3c5079a2d722a4c0b7212514be0d4917a88bb00bc04683a50af24f4c0f1435d8bc22f920adc73502b5078e0f1835d094211748988c2088bb1284088845d03c60d749948c0315121e04787829520f62e8225bc29f27c512860f1835d15be044422e84a10b0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7b61e2808b059a1a041d282eb03da04442f48cc9159244a2175c5e91de507b60f883c501160b343408309003a10e417581ed0eae48042f4870d0f0616a49818eee83db10142d781ec88730f14045840d03023ee42f4850b0b523bba175c3c50116103421c8d4905062dd214bc3c501160b3434081618bce0a5a060c1610182127c7468e8114fa0bac2ff8d16893f179c7068e0714820bac2ff8cf085d7022c0f1d0ed240d05861d281e3022203040458213078a0bac0b085e71c66500c4e481931ac6127c67f42eb8116084c1e282eb1c62500c4e481931ac233f424fcdff028a291a175c08b13de084c1e2892d050617a483d87191e1e1dac3c0869103e614e425985bf1caa1a0c77441618116084c015801d0bce058452885cf19f22ad40c683131bfd058614b808b0426064c6ff83c51392180c6c7928f02c233ea0f1c0c10116078c24f82eb0bce3a32175c0230d16453425041e381821854050801d03e2032c015808b03c63a0453e8e0b03120bac6bb85cf0626071471e82831129078e0f185488c2b022c10981870d1607c400e86151caa0c4c51a46158116010c1e2914f0d16179c2f186291c5d03061d280c1022218543948e8d0bce3832394c08b078a1ca46638ee7158e27243008d468e531ca42f38c828e531ca42f38e328e530f1404589c90bce33fc52c86008c2b18543948a7d2252326a394c61501160f1414a89fd197e27242ff8c4a8c2b185414a87788c2b0f2c04582950bce31f44f889c90bfe30f2060c08b01821854773868b1d19185630a829519351856045868b052a32fa060c08b0182185414a8c948c2b022c3458295196503062f3849e8117022c1338615018119762ec866120a5172e015846d81b2005a08cc40513410306060811887bf1ab429440c18116007420280c10cc21702060c3df0086022c25480c1003a0f2c2f193c1229e172a1efc01d07bd07b601a840509363ffc36d81ec83c70f2c236408b874a03040f881e3003a17646118289074a03040f881e30bce022a31fc6af048918d67d480c504de17f4302923b239a069c34785f0818318d414480c08c6b00745f2863504ce18fa31ac63f003a179c33090e90c6918fe32e801d0c7e030460e8be517fa0f142c3801d0bd24c5c6128603183d18fe856801d0cba3074060801d17ca007431f83cb1841197600e83df018118fe00e907b1e1e1e042f485e7262e30d43018c2e8bff00ac2e7445388a64382060c0c1023117be828906086bb0e9401580c504de4c8c37840c18c2a153488f86150bfe17bc1ae80c10c4f09c494e93af079a15342068241068224dc83d85ad0e36156c3a292a2818317fc06045ef803a40cc2a683a50c4e09c49948ad915c22b342f7801d048200d483d8acf243e1c62313d329003a1d8a30ac01d25e117fe00e8c23074a04442ff827b06bb00741ae45ff803a308400e85d9184517be1e1903915b9172e61885a91859171e1438ba28a9f0a1c65c452d850e324226fc5d91c5513160c985ca82c33ed429c86908007123c0b08003277912867418d9b0426061c1898e56893f38cc3458e0c88e30f14206870b0e1e1dcc383876d25463c8492692a50d22092417b852d0c361d2221cc3091a1109e60b5803f00460f1496d80d503e6075c13c849b0a0208a41f8812f11fd04de00d803f079a021c206870b0e1e1c343b987070f064a8c902805f1fd64c0c21a8117026e092428a825b0bea1d1c0ac8f5f087211c20f6c12703d911362fb8e3e886733242ee8cc6880710cc5409065080510ce2ee85091d11100e68d8e8b26c635ea1ffc323119d05661c1815886130f1418443df852a2e7a0e8d24b0e1e1c1c3858773078a3eb437a861b08663c820adced10a063b5a0acc6fd0ee64892090c6730dcd047e18980d48233007461140ff82423b52060c01d173d02d63f58a7a81633edc98b40a583be46f204bc1931bbd022e00e8be480674c5c3ec8780803b0e9400e8407006602c40188f4714e203042ff92ad12a500ce01983c501163814045803307960f3471483df1689022e01983cb078a0f341e1801d011602940588097135603fc08c80b5008e3c4c40440ff803a00cc1e583a5012e412c4d58111016202941e28407011640440b581a5014203fc68b8d7720f60724069815b0e31046664d80ff804e09dc120854f093d02c62e3801c814b00cc1e583c50786007404583a5012e412c08889ab014a02c42d492ad2272326c71e8e8702d61ed2058c0b5008e047c7898a7c814b26ac82583df155e34cc72783ff023e060c76a8cb70242029204bc033079a4db41e19001129d00ce00e8407149617fa00ec08d074a00c40ac844d003a00cc05891ab0182025c0f18f3f01fe15e41f04033803a00cc0e88729003a05642268031014244e408c83ad82ca0e1e00b804b053104661d2801d02b211340e8808b00d300c417a91391e9215e41498165002e01a40338109200a0c0c88d401d82b21134019808b074a074408c80b1022240cc7a48409003a02e432e8c4709be325a00ec043003a17648a78387171100761d684df230200740998e83142a0e1a1d6c043229e13141c3c5af0eed04660ac844d006644e40cb811883a30564226808d074a1e3c0f1415980660f141e581591cea0f7c767415987960f341e1855120022e1a058c0c302b100ce05891770162) (ReplayFast.packedGroup 6 0x12b4259850f0a064a943b487710ee60564384920525463c8492686f7022e09242fa4181814a0604145808b03260f144e4806f15d6074c579428b811601141e280a5030201bc0be8b2302d60e943458111017a09ec14787a507ca0a2c2ba88e507524c5c31b83c50116021c20683830f061e043b592a50d22186c257844b0dfa0f2c2af91ec8797022c0c9806f0a5a074c92043a98116064c1e289c900de39340e98b148303022c0438383081a480438583c520f21c343c181f309561bf43b983a92282112c30d806f008a060457c828f0a9d06062ec91ec814b13ec0528e07192e178414a8e82814b13ec0458181079613ec73a808b0c060f342068fe90e1a1e0c21a8501007e1c3c3838feb04aa1c2c3b992a30ab648142358a5b09f6021c1d291db262e143c08880a5079a10343b9920508d617840ac8c771c12121c7ee40a580de0e9464a92e5014913e633284f8814b3a1c74780a51d19180e27d85ef80de2d6a27dc4fb0bde060404583a5008a180c2cb86291bfe31f40c6818702f633e40888d5d256e43f2314c08b0bce07442f082831cae0a546454603878a022c20681930c7201d46ff829f09663c8483992a489f717bc0c0808b00de13ec0c98b4e8bdf022c900806f0c0617bc27dcafb052a13ea301c06f09922d142f084c900de2e0414a8af88bdf296c3148728830317bc0c082510c06381c2f386f11d01180e037808b074a06240be81110c0619261e6808b081a363c7e987070f0a3f8421a4603806a26fc58f80d9148e04fc0a3813484a3022c1898250830317bc037808b078a008c0c081d326de1dc43848fd30c060d7432441d38116008c1e2806f074a1a2c0be811126de1dc43b687090f0a3f4c98b8b231eaa2df20c0c5ef02d6022c1d281d308a2165c2df92b70d061d1c3a48cf914a2060406a811123aa4b1c53347498bc217a4775829519851d1e3a38e2d0bc638c23a3c5e70bd23ba22cbc03f078a022c29c854d0d221da43b887730e2a1c2437b8ff50b2e3faa228c06f0116047c58941d3811601bc1e289c902fa103431c8747007e011403a84b30a1e4a943b887490e1215349478feb053e38b203ac03f011610341e281f300ea074c31b84508e9300fc1e2808b0ed21dc43b987090dee3fac14f8cfc8e8f0c4c59146399f5a12cc7dd45ef80de17bc5ad808b14b6381473c85e90a9a4a3c73e45ef80de18e404591410a722a842f746f18a9a2a822f7c08b00de48041e291410a721bc42f785bf0d061924505872983a211c2378c08b00de0f148a085390bde16fc34186290c932d1c2f48b8a8c53022c900870f0e0e0f1401f8a5b1fd60a7c2384603968e179c5c345ef81164804386878303e60f148a0853900de272428784c9251e2c6a264c40d078a022c900870b0ee60ea438687830e1e1db4383914120f2021c01f84c90c91152682786a48997037c35243cb832638ea060cc571eaa3262037c06f137a03041e190390795030699484cb006e01bc060862900de09bc26580c10056176453e9053050a08f452a904f05ca035c35244e38bba38b2037d3290c0500de81c8a11278a01bc01b43cb878a0f2c73c44cb8182132c27185ef20a20e942e49329050e09bc015808b0a92060406a811109360314378801123261bce21685a48bdf0e9406084e32652132c39485ef0de51ca61e286288de7176468b46298116176432a45498bb21522271c4cb0182138c31485570bba43a471646298bc2030230ac5d91c79138e26593290182117c2ec8e7888bf022c1e282cd0bc2177422f44cb8c2a41441d280c10c2a4ca4271808b099606040c781110de6176474044cb81821854994808b0bb2132c68b461589c603040458615031a03540c785d926520c4c72a46158182185499485e119f918562ec80c089c703042ec84e320a21526994808b003a152430a802112b5185668b82130a91138e27191310c0703042ec85e11c51138e06085d90c064ca4271460381160f1483c85e127c50d762a6928e8183030413793c504de022c1d28615051218a44de835d0c0604440c3872926ea38fa394c08b078a0c24166868119cd0d7631489bd0c2a0a2404583a50e5229fc68c835d03020442394c26f0056022c1d283c506120b34343849f022208f47c192bc893f061c24f4629a6521854144808b074a18a47418a7f03120d7408846298e5209bc04583a50c5210e430181108c53022c1e28655074a18a2394c08b074a1ca408886f31d06063c68c46f3818a09bc04583c50caa178c37991cd26951ca60c481811a7918a652a826f15520b142aa89c307c2195c0844615850e022c1448615137a18a41098e7a8c53022c64e8cc7078a0b342f18681199518569948289011618a41098e830b0e1852314c28701160e9464e8cc1078a1a2c32a85e302224a44665461594fe0e9474683cb06ba4c040884603818a05149b24549850e25441e28c9a89970f1432a40c1a0660302261c5e31c5112867c8818f2691127e0c08d0a887306240c38e5685d7179c76d429782f635e20f6c193031e05f47268d651a01030699480c11cf203042f38e04818303040f6808b04260f1418482cd0d020a5c4f78a9f0bd2295c71b8dff031a17fc67e41ed81820f1404583a5080a0c241668681052e07b452b8c811c6e37fc716912908561b6c088837d0996130c3e28187124d)) (q (ReplayFast.packedGroup 6 0xfc043801d070617242bc85f71c920a0c9258091224a3eb4385870f04ae186c3b987070ac21efc1d792a3022e10dc20a915f0f1a1e5c073877f0a6214ea09cc06903a60e941289061003a4ea433b868708a6158c54b860c80d312a40348139011a0e940f9838d0f620f8c14a80c9003a153455088c5050639220f9c4a902720a5481984a903e601a20f1c1e3210107ce00e8b590a9a324c01f801b1542106472481930fbe023a0f6c193066d078e34a9084827307b40f981e3027107ce124801d195210ac0eb8251275207cc88b4251803a39a2124c24303da04e43d889c884874ca40eb41f586b6144c0ff41f39f3e43820f6c1d7003a4ab460941d780d2074e00e8eb283a34ef48eb8d4e80d340cc03441af881247120c0c0631cdd01a6144806880eb06bc89b406983a60284034801d1c42380c1e381d71686007c03a84bb013e15fc0c981d11c9101d6034801d1c06075c5a18e21078e060467a8075013e00c489c84db032e15dc72441d7803a01a452485ff003a01a47108e03078e074c0218419030233d404f8409004e075c72487f11ab24f642d78dad231e387a0ebc4db05ea36b49ce8d5883a70a2400e8069052a31e20e8cfd30e121dc49b7419d803a386a0c0c01d19ea380c0acc3c7139104e600e8d248263136c3af410182fa3352034d033003a3acc00e8eb702620074034809f1cd248e44e4801d027239241418101152e17fc6924139803a0c4c83d87190e1a480c6c140699e9244e401884090262028414d8069019a136c09bc19725dd01a620485c322720e947a9928900d1040600e81008263007414a8ca8820343dc5b840ef9eda08f2060c6d323d502d601685570c7e2842028c03500a2408412186e301f603f408540a5917a162445f409f803a304a045c01f23320e4a03accf51c0644046d6405f9616064c589401da06600748768075003a0294045809f00360f3420683a51fd23fd40b58587086a07d408884b50182017c05a82890c4e13ba05ac0a50bb2178c2be405f80ea1014052805f016903062f482830bee394a05ad0bd1c15017e03a85e70bc6116200ec08b00ea027c052801b01820f34206870b0ee6481423592a3007e1c3c3838feb0b0a017c077811705ee092412a855b00de00741d280b50222040414d825b0e9e1be409c80e502621cb42a68389275d04c682e827b017a47343984101816a022c03a809f014a03041e6840d0e161dcc951803f0e1e1c1c7f58585020231dc64d85e90a9a43a464f4101874a0444045809f079a10343858773240a00fc38787071fd64a8c2c2855b08d6029403a905d0202099c70585e11d19040620293c10856182c36d40b58116027c1e6840d01821c343c184350a021c2c3b992a3007e1c3c3838feb0b0a481423580a500ea04dc98185150bc2117473d85a9016a43fc74340ef8d1a4a7473c40c1813e022c7f4810101de05ac052809f079a01d4045840d074a074421a813102b2044425a819d190a327c0bd8509018104c62808075080a05ac052809f079a022c00e840d074a2cf4098849b0e06135c3b98681240a11ac14481d302220604280801b20ba100a0e9c5b7030e34020e8c0a500ea022c1d287850e0e04c40ac8111033a32140bd8c5709363d5414486f2833b029403a808b003a0a3c13d87a90b62176414b8e3e82b3061c1438c848263027c1e6803f0116006c02f812f1fd609540b580a500ea00741d28b3d026204440ac8181990a06346204159a25e075c05e800d044e0dbc88d4131814a027c01f806f0116061c22b4101813e022c7f480a500ea0e94077810118ee37fc0c3817b031a04446aa87a919e1040604f808b1fea029403a85e70506099c71e40ef8bee01d2052c09f079a01d4045840d074a029414d815901de1c143ba81311e42493423992052546044417b824900c6045c05e825b04f20402077c09f079a060404540a5814a027c1e6808b01de06063b586910a72447c03a40ef879a022c20687050eea04c4790924d08e64814951811705ee09240778dff08e2096c50b810187f61d3a077c08b0eea1c142398f21053e0742052c08b061201d204fc5ef013e01d4202808b078a008c270409f878a01d4045809f0caa029403785d9050e2c02052c3c501160b3434386810cee101403785c1217a15146ca8b030bc62bfa04fc07500de027c052845f169502961e2808b059a1a0403785e10339027e03a806f013e0a54578409f878a022c166868100de179c2f48b951606275487f407580ea06040528e75079a0284045840d013e018c0778f21204a1c0c2bd885481df022c080858d0ce9027e0458597042605ac1e6804303a600d404f910b04aa1c0c3b480ee83a707b410981d311dd07b61e689ef053e027a0e9c3cd0b7e027c12a91d4814b07cc04580750302074c05283a5079a10348ed811103da4c7c98b41f3811601d40c081d3014a0e941e6840d23b60444324825083a7022c8768fe8830301d4050806f011606045ae855103a60ff403141d38116084c011806f168e448c83d82830e322d443b5936f08a1060603a806f16b60296045821322160f1404587690f024a9425981f280eb01d41a780a480eb02941e2808b00ea0a1c2ae806282b3022c9008a5b08e101d6052808b00460a6c0438383030200fc0ac81f300ea0ac43c441598116103426483c5010e) (ReplayFast.packedGroup 6 0x13a436686bf11f915de14480a50b7e078c1258561057a071403481c302c611a417f91f90a7a4adc7a08523076215dc54f8c248aef163c76e453d884603042e887ce857b029414481e304960bfc18585bf00d23d142b0866321660af40c8816109831304724452f91864ac4466452d9ca6121c28ac89911520c9c44a43759c9249ac6ff42cd918e22dc0e18e2d06ea0b3412c87e70a5d12de3c885148943121c72943759ca60b3429640a58b7e01a4498823e80d301a405281e300560dd418585770b7d0dd69668068822b4f8c44e4069814a0a241ba81e300d216a42df4069814a01a42df89a5047d01a60f180a500d219f47e1823e80d3172414481e30ac21ab40528069084648ec4ca85bd20fa1004250811507d200444d18f9489431bb495f84a10c9e276208ac20b02d205342c2406981ba0714451900d00d2224c359858d169236d47188e2119fa17ac393853d0f8d02962b081e30b7e0294015804d0af601ea052c5bf084615840f182890b2e02942d885af038612dc23e842324761b4c36e82051c824914819846107d20454241859a822b0fa43fb8115111e43bc46f45b18daa0dcc72082808b5f0a24052847d0b2e16fc211923b0ac2078c11886d30dba3904922903308c20fa415e81910b3611445bf84c08b37334447142bda4c20af2052c5970b7e15840f182890b36070c05285a903c6070c2b084b782c608ba052c67d084648ec29b86dd014a129488b846107d21fdc46f88b9096e23122cdc5970b7e15840f1859b046216a67c7823e8b3716fc2b081e30dba40cc2c280a50321165e356856103c60a2406e81c5114622242cb824b061a0bfc18288a7112e22642c48a2d063e22522cbc8a3112616342c5829f1129162e5a48db5026633f22c3c42324761494399869f07610fce02b83f28b0b0fa444d87f70b1623220c8c1911229128680e86ec832312845da8191185115f601190c288a3114472445618ac216fc0f1855d005615ee13985779f1a09122bacf952772005a2b0d2cd0ab9157e0158244815b149434f80ad07611576144855b852a032229dc53b13361b344be45518dce17443e0453b8d8e1b14360897a8a631b3c35e89848a5f2f9c7398ec10fb634b2296cd491d1e30d43ed8ee8896312c44b842cd87ae39cc9b382cc87af0f5c74783d3172912c64b9894512de25b425889008a2b141448b8ed88a27273c291422d8a4608b2287c03501b24bfc99a43a98c821bfa14ec527019e0ea446b829d118d13ee06c84be8243048487586e689df108c91d85fe89d3236435b88dc822b07c435683e90fee22b4473888f022a237a052c0a50b2a163447c42cd982e0b3473744e18dda1a6c87544d7927a24d46b5817d1ca90a2e2cd85e90f3630d41458cc8833b067472441e3884648ec0f185ff24e60b04211923b09ae035c26dc2e507d2015a26bd2730582108c91d915309ad092e125828089af00d400b41e3884648ec29b81e28967394c174c2e9096630b2174c19302f6367215ec8971146226430e82e9057a1d543a8877f0faa3be4452856d1f8a229c36686328993306c7608d2d226a39ca260c4c1182a06445d744c183260634693419da6c2067460a41818302305a191d2731f12141419144bf894a05a2239c53908e5114625f845107a22d32083c035095e041c1f480571f4912fe2288b52896705fc5e643b1884617541d884fe895f00d406b8261047a0b049c044ad85ca454c1f783bb184e0fa2255c3e90775121e99c8bb7032230b2239c4c10cc23fa493f872c88bb11748a08e8b1d0a346c238c40f08c9117e236845f02a90f5e1eb83d116c911b661a8b9505723a3a22fd33908bb30c46038c2d15d2007c7c9435188ba0c9c491892512520d44484445d9236247448c8351120d11664c08bf50f321b044c1445784da454c2b743238646115c4ba831f12f9115e196832712d10c8e4ac896506462572229d32f0d490fce83f91531f290abe15783f288a30f4c1eb8e3c87730fa41dc4437826600f49ee44198316064458344159c5a143c712440d999235247778da527f63ba21e5cfe50a062792045c03d24ae022c0e383ca8807129483741e38802078c2de43fd803e18821fdd0430b490f360e6818703ad0f2e29c92b7211100ce209803d07a600ca1c1c41307050f1e9738522878b1b0447943af82fa123c7f643a9819e149c45d43a5839e140c8e543898e7e1cf439a8f0f244d0e0e8eb91b70e160f0c274437ba6f63ccc373435b94c60dea1aac1cd1ef5028e1aa8511014636042d78ead039a4b0c8ab923e8493113c1249134869f009c17a4337a45a28e4731430987a238a217bc9c50f42199a166cebd1d922864761428b9b4a0a2c0bd8e5285631224159429793b20b92145cda50fda3bba13dd04f08d909e620784131945096e82780df002d095e1b6852284a31a0c6824065a6820654032403f851200fa124cab1097d075e2868a28807f00fc95681d7048700c44aa8a710b4d07ce8d085be833b05fc5e1409f8e561cfa01fc03f013d04e60e687ae807f007401f8243033a0a5409c8ca9003a074c0f98283062639220f9c01d13de39a20e9c405228d04e601f824301cf1014297409180424c4a01fc01d1c36007401f8b7080d311f4942403f80d2074c00e8139007e3adc1e4801d206e43dc382828318ca1a34724403f8792))) (q (q (ReplayFast.packedGroup 6 0x37402a80690b7e155429c8401014a14941b385bf0aaa195c37240a5819e149c7b580a505aa0cc403581070e75078e20480dd00aa01a41a681c5862606f206ec05505fe01a414485bf0aaa100418e80dd06ca0db43298ccd084648ec72082e5038a08441118512838b120c1f481c4814b048c05241c5a2a6108c1f983bb08c214147ad84b1129626444c6898f0d623e1206ec40107d201541a681990b7e1554034840108120c7421180dd038a08f42e891e8838b07c437486e704364ae432b82e7038623a447588d5119e18641af41c396fe0b4c6878c9317f62d64736896b1add037602a840900d2100406e414d88b20c8a06ec523069a05ac2df853901b904f646b86bf11ed04ee211938122a604ac1dd41238d961af447e410791e6165445d40dd8a0a3cbc29d832280d3015406e840107d201542df810700d20c7c96b40a5878a23d2034c40900aa02940d583f5080201a42df8107019e015c211812308fa3f140f4813b0022036c23f413b884615bc29286ed199a17541db84b682474b5c02a4107884648ec257845725ad029602a810707ea100403480350a6e108c2df80a50aaa390497f80db1ec5041e02a80dd8b762a82052c42324760154162834d014a0c7c0f140a580aa0b141a680350846041c1b1828f03d612b2034c2c5006a108c52380d9033e4dfc09e92ff07d2048c79c8bc507e641ac9368a6280ab01a402a84092556170c211869507150156034840920de44e402a8197214501ce01e83fd1e29015603980691e92015406684091406155c83784230b861a5495d84411ee10156039855500d244e420485370846170c91d8695080618340df80db08a6155420484230b861a5429b923b0c1a41bc22085570956108c91d803100aa098411e4073a55601a2035c2af1bc234b416b8e7280d301a42aa80a5005601cc071829f009a0a240358f8304ba0374211804d075204564e18f0c81bb01340158423075215547c18557007e01ec6c3800f03860534230805b0256225c4538889113a227c177813a80d701a42aa80a5005601cc071829f00d60372071c157009a3ccc03d406b822a050c015804d038a01e47ca806b08860fbc07141c58aaa013480f82cb05f50456026901f0056108c1d4807b04c604540e1800f05c904560158227024e361a06ec073053e029401580690aae0a2406e81c50766045413982b4822b118435981148767071406e804d0056016c01f807b00fa08dc488856f07de4ee444c88971112227444f890302750e2e211804d075200ac00b838b20dd01ce14f80a500d201cc026855505960b6c35283b307df108c02683a906320efa1d9c0e30c120c6a180c0e1077e1a6c0904073814a00ac180807304790c0605282fb00ee0b3217dc02b04790b36211804d075200ac0408f950256361a12ec02b06ee403412e429f89de0292149c295019508762aa85370ef5080e37683f70dcd078e17f811b806a0fa491980571e9e08f2052c0690aaa155c1448537084648ec052816b02363f6c17d81c503863e0c18f8203043a129417f874b063208f414992bb00160c041968fe71ed6078c23a84f683c7078c0e2821d0d4e0a7c166433188ba1322166c1c503e2233446386c305990cb623c812c8603155c29c8e491bfe11442f38661228238f217dc0a50512046c18f82fb01f703ec17f42fb884648ec03484530512046c01a832083c70864067411b814a046c0e1816500d20bec2ae811b0d4a155411b862503c6108c29b923b014a070c252816b0aae0c6495d83010d550c8e26483d708b90c0602985570a720ecc1db85830cc21fdc27984730506231217dc1e300d2157408d84230a6e48ec2aa80a5038612943a58557053e14ba16ac3d709910a7e1f48483119e0cb447441e38656392208dc0a5023603ec1608423247601a48a986a4838323140b1c29f1171046e211923b00d20c0414480350aba029403481e30a5e046c0ca8f01047a092c18686e709d22a7c33081611835046e0f18a09051200d40528423247601a42ab8537038203640b1811b063208f4125830b021a0bec29584f70645078e144803500d2155c21183750236078a15ec30d0495046e01a842301b208f4125830d06161b9c086869f0ba20fa486840a5884648ec0348301014a01a42aa811b1f060a2418f855d057a0fbc16a88d3066223021f7c897112a0cb445442bd9c9237fc15e819085ff003411e4191912a0a7c449411b884648ec0348301014a01a408d9353046e1894144855d0aae0fbc28a80dd032208c411382ff090e13c427442ff85fe1b9a1f7c5571bfe0dd435986e703220bfe2e883e90b05046e144855d014a108c91d806906020bfc7248dff02360af62f381908237421c44a40a580d20af41608035014a108c91d85571e02390490e873322a6035c08d83ef02590af61448035057a0c8611e831f860a092a15ec069084648ec15e83018b764782087c0db021e10f43a542bd8512157415e837505ff0c842978899063e225a15ec28900d200d4052842303c73c0411e85d50dce11f41868f02814b00d4211923b0aaa14dc25284fb01b24bfc2d18127243a0b0491984fd047901a6034804d0ac2078c05282bd1f1a16fa15ec02b04e60c0403d40a58abe01a6052828903c6092c17f85bf00d23d047a28561057a07140e1816308d247e429e857709d3) (ReplayFast.packedGroup 6 0x13b406f829680af09cc15f836502960c42024c011002a16ec2aa805500d2015c32b804905123f7c1bf4049809a16ec20483f50aaa108c1d490e70a6e04740248143046e15bc05280d71b0d050e211804d005601ec0a092d702a1050623d9280809310241fa84230196012435092bb08ea27648b684f6823b108c02683a9270211ec8f7859c821b04342f285e91d6d04362618e1a814b0d342309119037a22bc94c8f6280d301341fa8423075209440348f2f0d424aec23a89d909ee3c3408681dd1b0e0b941b28310802b0154052801504ae149200ac55500ae004432b8423014a00ac02685bb0752047400a837f038a1b9200ac01100aa09bc96b801100ae047401582b50022439c02a80a506d609bc143811d005601342048081078600540a085e3184a32ec73e8ed326e637aa0a0cddb1a4a3acc734918f1d6904762aa805700aa004432b8423014a01342dd84090a720ea4873863506da141408a856f1b0e037c0ba4115a5ae047207cc14301f2045208ec36d023a01ac716411d88c204749f185e50bd213ca08ec99713310296008802b009a16ec2aa84230752015c32b80a50a46071437340a580aa0044015804d0b76102421183a9014a047411b856f069a05942e781bc823b029402b805500220134204842307520a2408e81c3058a05044e182e4838700ac15a411d80220134015829300f502962aa805700aa004432b85bb0dda141429d84090a72013487384230c6a38b4035856f13460eec1e0807700f23cec117406ba5ae13242f38edc80af015496f8010802b14e400a8e78802300442e0811d084614dc02a80110512015c052806b02db48ec2df868919c101ae211847513b20a04554806a823b004402a82bf23f20b7420080570a6e108c2df86890cf2183423a84aa8023155c1f480570022108c5e2811c8023155c02b8423247600440b68055014a0d941b3852a8023108c91d855700ae00440b6c16d22a612aa0b6c4232476155c0b6401180aa0c4c02a82bf05120b642dd80110386080c7e2834d08124b5c0de41c3802214ac052413182621b1c36688fa8263236436088da802301542dd82bf069a0fd42aa8557014a015c29b842304a2066410b820503563cbc1f4831108c204c427f8f951ec600442234131884613b49dc85d5076e15ba052c0a50b82029410e8056823b41bc08dc49d0ba5043e83a81e6814b10241448131019e0154052928f0276015c7f883f50a6e108c2df86890cf2183423a89d909ee046c12582e51552078408e810e8237015c2118ff100aa02942df86890a6e19e430684750802046a0b6c47b09b504ee7b68f41047d04c602a80a500ae3fc420083f50a6e108c2df86890cf2183423a89d909ee0774172811b857e47e4255410f82da06f40f4410d857e08ec39940a580aa015c0348ff10d424aec23a8423080217441dc40699fe20fd421184f508ea05d202bc0a500ae0154034810d0b8a0d1c18f823e821b0154052805703c603b41a38320814b015c02a806925ce14dc21190330c5a17042e18369247614e42aa80ed06920d1c15d84830a4e100c30691390552043c0b68331114e1b2c450405780ae015403483c680af01a42e0828900aa01a4973813b00ae108c29c85570386078c33c80ed094e182c2228441087a15b40528f710261029671680a5058a046c08681ab1e9e0a7415793931bc1070e034906e82770c4c02a405780d21704144805500d24b9c02b829501da04c444080c923d613a202bc0570aae0a2402a813b036a0b141a681ab019e070a09dc05500ae155c144829502764ec406481c387d223a447086c911a9015e2ab828900aa01a421183c300ae2f140f1867901da4aec8378445088210f4936813103860b148ce92d683c701a42e1413b819a3d240de816d115222843648898814b0534083406980aa108c05286790b761a0c03483470d4e08fc7208305054a0a02034c055014a1a0c66680a500aa1a0c291806880d70fd451092cf088e0e641dd40698276015405286890b761a0c0fb8069080210240f180cf09d238b40a6806b11ae0a8446341f79eda3ecc11f41e380aa029409d85bb03c6092c8ea41e380aa0294211840900d204ec72086830b76100418e90b1057e1f247a781e3046205ac282899d029a0cc44798f8711a1078e09d84090ab505361eb8ec916f20f54739413b814a108c720923b00aa16ec33c8689080214dc168915305ca183423c84aa81bb244c5e680d519b9029602a80a5067601542df80a5047608dc15f8539084648ec034840108120fd409d80dd029a071634d92bb22a6005c06f8443052d053602a83f50812100403485bf0a72029415f82370276333406ec4232476390406e93970a4e3db44ce8e2d09920abc14e40dd81ba4bb437340dd9eda116406e816b1226132417292c712c2299459684d31b4104ee02a85bf014a08ec15f8423247610041f4813a820f0cc44b0891314ca2f3489a8cdc814b01542df853900d210042048289014a0c7c125834d061a0c2c0b580dd199a1bb450d81c50dda0c740cc855104360fa423081c3115a235446788e7111e07dc46f40dd8dce0532052c06900aa16fc211923b08020bfc06e81e3014a33341b3869b25760fa408342238a0e142c77241e99112064445388930b2a162a083d15300ae0fcc172814f065902960f184090512)) (q (ReplayFast.packedGroup 6 0xf8414a85550a8a020402e8427002248ec1b086a1257604b40ab811a825b10243bd411b82360174213923b010204b4065807e825b00442ab803f051a0714797810900f1046e02e8427247600441b086a12576020409690f3023504b613982631b0e4ffc8278f0d08ee037c096411b807e0044040805d084e48ec1b086a12576046c2ab85390b860bec03f84051eda050416c82c10212070a0a0c02b209e264c3528221040e110c27b411d9d62081470b4081852a00440a085bf01020044087803f0b72170c2048289018102062df808101de170c20490390022043c01f80c100f20a3408440818b86102420280110a7240e4087803f047600d408e81c1051202020e0cbef1c8638e44e48d02823b170c2049039002200fc1a6816b0512082c06481c081030f9406488b911d2233c08e832f2282082c8038c0e80d3032447188d5117216341518e1680bb038c00885bf0b8617c40a1923b0d364aec14480690056055c113808100ba050c34d92bb02ae15541b982fb209e3e0c06d86a48103038c2df85c30be248ec00881430d364aec03481572066080c1f080808407089c07185bf0b8617c491d801102861a6c95d806902ae102429c9033278200fc0e2820305f6087437683e1005601fc084822105b2264a113c0e30b7e170c2f8923b0022050c34d92bb00d2055c11342039d2e303c7538ead00ae398a0abc02b04e6096c6c3408180d200ac14480e30be248ec2df85c308124f0403f80cb008e0204101855502ad01fe015807f179e413a113c0690056038c2f8923b0b7e00442e181430d364aec11e82bf209e005c06f921c84172f848a08e0080d30a2400880e30b7e170c0a1853920664f0401f83e501f201a436c831f046101a610580110512038c2df8539278240cc1f2810f0b8610240348237041600fc008828901c616fc29c93c1206603e41f2810f0be248ec2e181430d364aec20482310be248ec2df8539206601a4181822880d3004401f829500d1082e01f80110512038c2df8539278240cc07c83e5021e170c0a1840904161b6418f836d019e0ed2105d03300220f9408782890b8610242df8539007e082c06788d5118a0a847078e011c2a2d044078daa841700fc008828901c616fc29c93c1206603e41f2810f0b8610246c7822f0dda089c11b834d02d6086c0cc82950416235446282a11c1d08c62e88582845f0a2415e822781c600fc00882890b7e14e49e0903301f20f9408785c302861a6c2048227057e16fc2f8923b257608a62e884c7019202ac2659170844f363c01f80110b7e14e49e0903301f20f9408785c308120d340b58199052a032410588d511720a8c707421f81b6446a10ec6250606036c2a4420b84f2082c6068adb17362f040398bf88417450472f8e6108ca3432102c5e50bd23a5a0f4c02b03cf0bf411e41e38056192c4c941dd9d56304473391351a45071619b8a391cb501ee221807a8387303c7538e63226a34820a5ce9b1cce0f44758414387e20d820a0d03307c904765ab8e6304b23802074c8e9119e23ac46a865b0d6a03a2087c3c32072254a086c9dd14ea2a0c5458057151d03e674b8b6b1d4e3ab42698e6281c7004401f8289021a3a92060c0c911d2239c36080559d3601547584069819223a446a83ff00d102b67248bef1c86393471c8023043e3e4a052cf6b0b720ab203dc12b090901e660780631cc501a67248bef1c86393471c805780463e4a008c01100ae108c2b385d50cbe48ec2a6853700d2167434f8a670b5a444430f926508aa1832034c4230ace175491d854d0a6e47ac06082ed0daa46cc270827514ce11e45e34057a53a004200ad01f00563f8c88d40118846005402683a90022101429b903b20de126424b92bb0b8901562f38e2c802b005488f8010802b00442aa85570a6e108c1f48bc507f5004602a8011002a015c03c928f0a5601ec1398a6b084601341d4853705ca16fc344867900d2183203dc02b14d6108c0268537216208fc5548a21058e029405680e300f60544723847b09f20502071c423009a0ea4065916d05ca273c23d8ef4815b10243809138814b4adc08e407980aa0054008802b084601341d48537014a361c51f83bb00f216fc34486790c1a037c093832c80af004402a801514d64a3c211804d075214dc056813b00ae3c3417281dd139e037c0b640ad80aa004400a8a6b251e108c02683a9014a038c7868d870a4602b4026802b068a04ac09383bb00ee08a2071c055002a4a3c29180550022108c02683a9002a03e455080e281f31abc2af40e3814a015400a8011015a038c03b807904620d2c2df40e3809a00ac2ba40ad802200ac00a8244814b00440158015048101f609c8b3918d101a606f87d080930a84716401580aa00542e186790716004200ac5550846004402683a9005601541fa85bb002a0124034852b0d3e390403e865704060c1c2c382cc80fb0054008804900aa0fd42dd802b00d214ac34f855505b60afc1b3820301c60c3c16683b1015a043a034c555084601341d4802b0a6e0944797805700d203e4112821100fa01ec1d8856f1b0e1a843384069884601341d4802b00d208dc2b7834d042e081410d807d07621d847b14069884601341d4802b00d201fc03d820b1e1a0ec427689d880d3108c02683a90056086c110820f069a02041d886a51ec6) (q (ReplayFast.packedGroup 6 0x283c1b492bd12a60f9435480ab1f6608dc22c834d0332041a055c6a906d24af450780ab08b2160c23684c881570da495e81a70d52283c3298303069a0c4c10d810700d7038c19a4051a76216fc2ab85f100a22f141d4804d07d1014650485f10b4a16fc2aa85450aae14e42f8801100a201ac7b583650d52454c28285230156045477d856f2632361a055c0c9122e02aa035c0510b7e15542a285570a7217c400886510a0a148c29d8e2d015601340358efb221a15ba055c0c907d2053447040518b7e15542a285570be200441b492bd0d5200fc32883e90ae211642c18edc807f09b477d8261047204ac5e34011852a40cc0084033824623dc35b88f280230144956803f00220a2401985630af21534055833d03e6435c994866324764adc064810d0daa19f436f85d50c1a046c13a8f030b420ddc08981d5258e07c48449023042a0914915843b26b2239c467888f1316237a08dc241047e00d47c1410d85fa4f8411f4109850607b202fc76500bd04161e9880e820715e40fd40f9887226e203dc00d00f503ae797813a81c71b1429840e187a6409206fc4210b39036e152913c81471e5485c4067804a07e202ac3cf0afd00ce8198051265201440198427247601542b1854d0022019c34f83e3014616cc373812104ea12748d0921d03c211dc27f406780a200cc2138055255a0a24064803f0022153406f80db01c2019c07140e18baa167c27440df80aa01442a680df00ce46ca06fc05500a24ab414480c9007e004405184e901b73a6c6088ca716de2a7c4bc403380a2153488f80ab006619cc33e80a300aa014495682890192158c2a680db04ea09948d092b721ae48ec306921d01be038411a8f8d0e6604ac0b48105088d037e008805104ea153486b923b243a4684122803501be038e2e883e30b55037e08980510a9a435c95b8579002200fc2ea86eb0b42149423081f1258e085c9ac888f11aa239c46788df05e603aa06dc0a300a2153400883e30b6500ce01f801100a24ab414480a3019200ca055d29d00a1028e02a806680d3049c0f7406780a2153494e85c121ae101434c85d50b3e1fcc11f405580a2158c2a6929d0f964a3c95b90d7247605b402a80671542014400883e30412118453380df22c9019e8888f1f04ea08fa02ac0510a9a00fc008928f0f964ab414480c900aa00ce0198ccd09d100ce74d8eab194e399c5b780331d5d0156028929d0a9a4a3c86b83530b3e01442a691d525390146819803f0022038c02a86810d060a2403382bb0dc2014403492ab0156036a034c03f002201441f080e300aa019c15d82890ce61a0c34080ed075601a405181091d410146071801100aa019c36a82890d0610ac91d836100a200ac8948a0d06ed014600880e3007e015403386d5085639042ea857306c24aac91d82bb05121a0408783e5063e050c0288e631d4e303c4e48d20815702ac96640db821e0f9406488e10b363a5c7318e17194a3a9c7228b6b181e10c493f82830c72024a051c539060a04741bb8a75020643cc08d40698b7604340a0406780aa038c341806700d202ac05140ad914e162445140ab8056468486b800f2476361a051c295007e00441448069057a043c03392ab24f603241f288d50b363a5c70b8ca5181e2dac150897880d3019c966803f0022019c9558289052a043c1f3806880cf0a2401f801100aa038c33986830d0216ec0568f492272028c07c816301560434879806701b615ba055d1391e9202dc06d80ab0add058e0f18a9281b7151495d830101b606fa086d139021a3d2207ccf33014702b400880e3075600fc02a85bb01da155c29c86730d061a04051842b01360d841f280f90d320422051c0ad0022038c02a80ed0aae0a24339868302c6070405183e10211078e52285e71505028e056803f0022015407186810d060a240b190f30b763a5c70b8ca51d4e39140518dd68383038c02a86730c764aec07686830c76078a0b1d1391e9216ec086c137019902b614a8011015a038c1d5803f00aa155c29c82890ce61a040868f33023a05062ab810f01920502056c0110aae0f8401f801100aa19ac07186810aae0eac29c8683015a07040768673021200fc008805501c61a042ab83ab0a721a0c339810d2576058c07681e3843a08f20b1c01101c60eac01f805501da155c29c82890ce61a0c34083e501f2058c21581090da20d820b1c3e5021e03240ab80ad11aa058c192820a838749fc90041c19d2e3ab47318c0f1d4e122401185030326430a0abc10f07ca03244624109894604242c192bb05b2087c1294143863e25320a0c3e50a7203e4040824d076904b64988244823729d45228a5d02362772086ca750206043208ec1572575046e14186f48103239c2c088e480bb248435f893280ab004402e84270236170c2df840100aa020402e8011028618f435092bb02ae0bec0ab802b0df60f840f1405580aa171402a81c100b901562df840900220f9c0408659021e00fc0e1811d00aa033c47486c111cd04760e1812d00ba00440a186a10c7a4aec040814107ea0f9c32c803f04060b64084811c8407077c213908d044a4e1c8b841c3851e04b6144812c838315142aa877a825b0044087808100ba00fc2a285570aaa0f947b5812d01810506152831e8103017421380110102046e34f83610b7d02062df80110aae) (ReplayFast.packedGroup 6 0x10248bb84890f16499c3c18643227102062078509193a30147418dcd1c1a07348bb8b631f621c743a0838f06ae38fc0da8d1880e30204038807b0022177406d82871b6e007470c84250bee37fc0c392010e221d040eb81cb0fde358a06dc5dd01020044065c2871c19020604085dd00e201ec0088de90bee32e40a98097879a061c7ab408b8e1a4802040c5dd0bc601c403d80111b9a32747068e8d039a17dc71f818725e626f45b140718bba020403d86ad0a4e142400885e3011601c406580f924021c443a08f2901b6025c66083cd1cad025e04b815281b737bc04b8dc0819703e46e68c9d1c7e3a0c1e680c98f3a377a038c08d0022032406d8e3300e236dc0658189033e228206dc06326be008c768854f018237a2064cdcd193a38347418e8d003a07340c48e6525e62d8c13e80c1000200648c1812f046503060c48bff070619ac2f8408b8bc61ab4293850903d6022c0608d6319064a0c6db40c1a5d24804385854f0fda364a056ccc70fda368a045c08d1b9a32747068d791d063a3400e815f280a05bc0fe8b251cca2d8c1e1812f037a01349d1407b8116177c03d40ab859e124c6c2407b815601ec1438e1a81571774045c05d0bd2022a052c3d31f75022e03d808180220a1c715407b8d5a005203cc1490f0501de0088cb880e338cc1588cfe80df12243b3406987a62b7a02ec0111d71015e20f87d880973c5438f9214807f017403b80691c41005600a840922724ec409b4015802a004401f8057005644f414c823d04820b64025862f06821a944e080d9059501a62ef8ec680af00fc00880150d460324331913d05320b7c17082d900d201bc2748e2d00ae447c07380ed077e04d202bc66300e2015c96b8f8880e3198c0388f891f1a08fa038c313068603740c8406f8c3e3e2c2a6911f00a208fa034c33d125d015e01a8aa1025900fe01f8267007e09c400a9287275e014633183410d1d00fe028911f002a01440e9803f0d1a101400880ed050a4424977805703364b1c034836f00e20b92034c19b22124b1c29c92bd00d201bc12a80e104c101be1f4810280d311b4764403f802a0144346840500221a8c88f92ef01da015c01f836f0552036c88d803304223ffa01fc011257a13a415383e9020600fc3fb8180807f4af401f40578f9203ba028d033002a004403780510cc63dd47c4823f048a414c12a8035029a128402b8c1b1962459c5bc405780ae11b2028c06f002a0da495e814d062601441a0834300d208fc55082a7081a0374056406986860c4c1b4853901da041c03487870459015e2ec8c371de2332c7758e91172e015c011840f08e20e942c68d4b0116369a02bcc371de23bac02b8e9080df004400a86a30cc601bc1b480db1eea3e2411f406f8cc601bc7ba868f1f12187c11f82a709d101be1a0805109d20a9c11e80ed047d01461a086890f9207dc076823c809339bc2eb8e70807f178c2ee8c331d1a0ae45c94015a53a005420285c2802b00fc00a8f49043244e200ac051007e0054497801105310056008803f0d52005402885bf0aae15548578f6b009216fc2ab853900de394c03c8e9b1d9232c460d8e731d82008c0c985fb011d01e600e8eab1822399c757814b00ad01be291803280930aac062810f07ca160c037403f807e012203bc5d70bca388a02ec5e902c2177471b4049802a014403b8011227a004486f801500a201dc024802b00ba00442df90af0aaa11647298e2d00f20a6416f82e105b2012c1ca81350b9601ec07d80fd05d207bc0aa83511d923bbc1458ee880f301dc17d804880ef16fc2ab8011257a254c1f28077055a08dc35480e880ef16fc2ab92bd07ca254c02e8011215e01bc153858280df01e400e818080bb16fc2aa85570a7228240088f6d0b7201bc02e80a480df00442df85550ca601ae16c829880bb1aa417f92bd12a60f9411e803500de01ac10d820f0a66017200ac015007f10242e14015810201340088051007e19642f885bf0a8a155403b901f002a09bc1bc401580a2005203bc04d07521aa4062820d044a086449790db25960f0403b89a3097e02ac25981551db90206028803f0cb217c40408bc507520f0c00580c127c2038a070c9ff15462a0407089d481c70b743028a0900221aa411e911b087e0c6c84485590422112401989eb157e2a8c56284c51ca5030616e82a906f102ae0b3819d0bc6135a040c01100a200fc040892f053102062df85450aae17c4008803f06de454c1f48571077900fe008803f0c7618f422c807195462b242ec8aca80df1284198403f802217c42df8545007e01342b8910d0fa100fe01f8011227a16fc01f80c90aaa01bc328813080df16fc028803f01920dd42ab85390022053403782990a2a14b416f850f05d100fe2df85450be2004401f80110b7e15142b886a9257a15542ab85391412014432884591ca605340378071050a3e942d191af021501c60a6845f099101be0b58331006a03ec11e932f002d01462fb801100de036c03793b100a202ac0f4804880df4ec402880ab0092004485f93b100a202ac02485bf0aae14e400886a900e2116496b81dd00de1322038d3b1015601242df855525be194a024c5bf002242bc2aa855712a60f94064815711d2012446a8f6b0d5203040408071003a3b1a024c6c7009102ae2df8011215e4ec42aa85570a72))))) (q (q (q (ReplayFast.packedGroup 6 0x4ca402e410d808e02ec237405d80ba176c75b40ad83262432047c0231402023c38580ad0bce3bb2056c5e70159042e89e8240820f38546798e13235a355a081d07b192503f65198c1918122e7460a8c17175e439486092d481f314e40f940ef86123812076c50b1b5d03a66d78b45026633da071c01d1c21038657781cb15d903766c8927d1c9d036e13b823281970f4476740c98bfa181a05cc01d181502ce00e8d1e815f2a347ff40ab8a062dea04fc04d225902768818b7081374d5c73b408b87424a5c1ce407d8bba38aa038c62b00a101260088eda8027002c00885e30bba42b476d400b8016004c75a40338312486479582488027002c00885dd1dad002e03d800b0066004c02480710bee01f4040c1a509361014534809d1fae03347ac80af0ddd01f6724850d002206dc03e86930836177c6ac919519e901f62868e231b1634ac55d918680e3012400980330a1a002c03d86ad00ba1a4c2fb8e4906fa1f1420286ad00223d2c4bf85df17c6061c04f89288093004c20280330a1a002c03d86ad002217dc724804922ee01c43498ecd080a06dc5258e49002240a403e81eb01560202038c1b716ee34ac0c1809a80930a1c008800b0066004c024807b0bee392403885d707be022a055c4051e96243c04fc4cd0b8502063548080811700442fb8e4900e21a4c1ac84050a1a1ab47a5897f0102022c0648b9c811714340c3809700c624ec65683c3034220ca040c07d03d6251a038cc19012e02ca024c013080a00cc286800b002239c4349841b0bee39240249177036e2d646878183232a027c6b78c93034a02e404e4049801600cc00980110bee3924024828717f6061c649809f137a2d62009c0330a1a002c03d86ad0022149c0098e4906b201c4045837d0156062c33680811bbe25f4204879b0f461a8c3b9874312fe2674349861f0d1e1a5420580cb195e109474c80db27e62dda06dc3c9240a13940eb40cb839a075a055cebf0bbe3872040c3590a1a1ab4244866d12fa1a8c4bf869301023062045c0330016004c724835900f61ab4293850d0022022c2048f4b01563afc349897f050e32ac064c1cd06b6251a055c6ad002210247a58e4906b21434055869312fe0aa447b40ab831645dc0088b770137027c059408b80e200cc00580131c923acc045841b0d261434244818b1bbe1e6c3d187210e2a13ac0e68287031648045ce408b8a1a004475f8c190912062c336857c80e300cc00580131c92004473580710316026c8bb8b590116027e0e6931522ae075a04dce6b03162fec6ef87a30e860f34045c2871925004e019850d0016004400980710136022c20481b50bbe38740378cf48117002c019807b0026004403886ad0a4e026c20d86930a1a177c70e8be30912062400882b119ea022c3d384e709d611ac0e381cb1ab2067c354890a813714340088ebf1c46122404d8c190312020415992190cd634ac388874114da07d46c581c714124dfa04dc489002206d469581850e9a0bda038ce030bbe39c2009c07b0d5a00cc286800b002201c404d840922ee06d47a5809f0d26106c00980b9212605ac0d180ab0192349c8ca8d8481931d9c3958cd50f4e0cca009c6930d5a149c2868013062601f204fc0111d7e34ac9ae918e813701c403d80330016004404d809f050e1ab4293850d00221aa406580c91739032e35686a90836149c28680cb1956062449d848905664864621870b033e1c8403e84ea81971ab4354850d01930734009c013128d027e008809b0a1a3afc60c84890312027c059c287195d027e20e81cd0f66480204dc50d0d261ac475f8c1909120206011929a80e301ec35685270066143400580111ce239ac349841b00e210240da8f4b1a1e06148ca893b034635ba038c0111ce21a4c0248e6b0d5a149c2868bfb03121aa49cc893a806701ec6ed800b8bd202042028071081e142403d86ad0022177404f800b17d636dc01985f71bfe1f140db809b19fe2d2c0998183273d00ce6db840f0a12320c0e691cb1696009c4aa8dff039a29a4538816b1ac6075c24983888017177420285090d5a004406480cb01723d2c0dd919f013a002c0d28033099a16fc2f880b324e20ab42dc8458806702e435680328197028400885c68193004435685090bba032406585f7036e45dc2ee840f0a12036c5808c4d1922499c099818306b2406a06dd1770a121ab40e691cb0bf1032e00885dd184503262028bdb22ee1e2c064828718e503268e58a4b0271027e2028c051b9a38348bb8b63036e3464099915b1af2069404e80b9193a00f48ac81830899020603d86ad0a4e01c428480110bba020404f82871c662fac6db8409019237fc1be87c50cda25f4351899d0c3e1a3c34a8425003a3862064c409036a026c67f8727169500ce7a5803326d204f204fc0810bba032a040c5dd0a12020404f8e3317d6320c6db81cd23962d2c06d80c91bfd036e0da834f19fe1ce46b1409f8bba142435680db0bba142406e80e1013e45dc6158ba317ee0734064c18b01920e3a070c40f0a12499c3c1878120063c3c98a8cc10bda324204fc50916aa2b9c5c48b0106b2062c2048489039a027c0ff40dd81c203748bb8c2281c3103c1e99267020a1e0429c8f0f0b7e4c543358cc1174643540da8c4c81bb2b9c5c48409036a2c64037c18500dd036e2078bdb1bde) (ReplayFast.packedGroup 6 0x40e6c78ede8173308c028c04107a6014432280b880a301041e98645008230741e98b9f007a040c0288057183d040e01e8c2102030ff49244051973e4ebc94e862b0202014202bd31700ae1e02080c9e1003e0f4c080876b07220e4c87284490a722ec48b19113070a16fa080c03d01fb1c6492440fb9e62447a079c16f154d02be0d080ae815702ac5c24041808240cc73a80fb001603ca07dc01d04be397207ac6812539038621985d90bc6332a009c0130bb24572009c0131869022e26c89fb0752410a020c04101c6022c0208e04811701040708295022612a41ec926d08020e742a5843b011616f2078d18919ed03be1158147027e45ba02dc51f00b503ae3268f1481c3010400880390aae042a06dc01d16d9035600e8b66817700445c040ad88322cc40c28b0a813f1444599409582720382049c50316f9023e0e482f880f717742ec8c34808340cc0204071802231ca020cb5b008235341438dc5008201c403d85a700f606d404784110bba17640498d1b06ba345a049c03d273a35c2047d1390bb24e6464d407b850e37149448c951a2200f400e81850266460c72e8e7708124c9202ec421050a492401d83bb08f609a2020c05d00f62ff45ad8035090201c41438615032601047f4407b97fa0174143807116b602b47f492d3192901c61448e7a80cb09c41048625275d017602e801d05124d4455092d700e217647318a7d00c901c67328a7f00cb469c22b405d97fa2d6c143805d188249fc9c4831319a50176903870b1e1e4e2c64a40418e163c3c2ec938b193500fe20492ab0b8614e43359045072d003e0158319001e0efc6c38240805b44e401583ad227a06fc07d8386800b103c08d40039e2248d2000c003000201ec2108697000201ec7fe801100561ab4994913d230a08f407581e700e21162001c00301c6386c001c01100021ab40019131007d000e00085e9000201ec0018fc71c92412c7fe8005173a324c1418ffd02410016000807b00063f1c724904b0bbe00447388c191d320a0c4f74003800217a4000807b1ffa32a4879800100f63ff40088003000a2fec99480fc800b00ac7fe8005008200b472d81032592343a016c011005a347489a913d20d900b601189ef20f60a0c38c8e490e1a481c9de831319a9001600893290059000e879801100062fec6048c19008641ec38d87452652105c60b4003800201ec7aa80e51ffa001400180419cd63a5499493c71d79000e0208e5b020635bc38c817d0e1a1cd40014041802201046be92030e2644f43ae92d702123922020c023008627bc83d82830e321c6c724870d0e8a1bc49de84171b1100160088e711d3201041094001800200140088e2d0bc23b7a002c0650002004402e80e3000a044a032c05d000201940028011011d001602684210752147c00240919cf60f4476d408f8bc20baa032d32901de000202dc1d92415000687980011c3500161ee86b9000a4b2a000cc1300ba00040b5805b1f8e125472491270219016e000805d022a016c760817d013d016e08a831301aa363c0808d2680833afc0be80da800301740008ebb0a3a1a0416480b51ffa3f1c20286811ea2112428e8631092a449c0d6825f1c920a0c047806500424eec3858f0f0176463429c85bc80033aec02e80010d06147c1b686e90d3a1bb41648683253a4bb401585bf023a08f2016cebf1d3239c469581591d8d000675d8e4900ba3ff404a8001005a0a0c69280910e163c3c654907b150602d2000c05d012a39247fe80011951001623d84750aca049a000c0111d72118414180930e161c3c7878723221e000400280411d66017428f84dd03e2016c0918d2501ea03c415b851912c5049e2b48fe7070a188a091cd25089e39a204ac05d1c9240cc7348eb30506048c011809500223ae43858f0b1e1e3ff4654910f000a432a091cf551b05048674989ef195104560ce8f55098104360bd818d1b1a3d5469640db9b163d5469540bb8206396a04fc3131b19023e6be8c5913de35ba032cd1d188627bc687405da1e60174032808f21ce00749628ea4811f01748738065011e384400e8064811f0074898803701b600b6200802d073e0f6c2a9809f08c5019602e8a9701690176994805d17ca017403285e718410196609805d80ba019408a808f1c5a38149e08e270246011c05d8e251c22483c2378cf6811f017403281150246007472e805d00ca0454047801d02463a942908121048d023e00e808f0219048e02380bb07ba280c0ed410d808e02ec5558e9f07ba076a047c011021a023a090c3c324250456032805d0022044c7e580ef803a036e2f38ea080cb0174032840501b638b429086810c6203bc1d181ad022a38249f38d551f4e33c208ac521074605ac7138521080a1a0431892010e1631ec3f68d5a81df3814077824681b74ca402e806501b603ce20280f31cf9036e06d81148237104c50f41159daa3b641e880dd8a42091a06dc0db02d606cc0cd92010e16179c06e8cb681b700542908681224e43a4123867f05920fe482183c30a6a28e2032c05d00ca04547138e051c4a122428180e3056633dc014814501b50456032805d0022044e26f8e2880cb0174008806526523b542ec8ed680cb01740088065021f178473d4065a6520174008801500ca023e2f08d35280e3b42032c0651b1e1784047405d9c36)) (q (ReplayFast.packedGroup 6 0xbc02d806500ad017e0098041005e016c05b805780ae0a1c03e405780ae0044143805e80af02f4008828700ad02f656f801117020074322929316cd016e01780130082016c070806901c60104009802f00b603845bd80bd01df064c0a940bd808200bc00980bd01db4d5ca038b10817b02f4074c19524021c2c787802326ae2be45ff866b141209fc91f40e38082004c017805b01c201967aa83c300ca0b4a070c0bd0022017c03ecadf0022018c03e85d91712064c5aa407da40219143868b8904d62e3a02fcf5515be017c03e40b996021fb45c740579646015c05c8ae1159a14fc57140b9a40219143858b8916023ef45c7405b80260104017805b016f0104169854d03e502c690087111e52431455884bc80fb41e4322924080f3007456d864516d9016e0088b81017a191456f4057916a05f40bf8ad6805f2d14009c01300820e3402b805b002600bc03c80410022015c05c80b101c201e401780b10d02101452f807d00ae07ac0178079002603347a18041003e0f4c074814f1c4e02dc93c888b18a6072c63140b18d02101429086310a8d01f6009805700820e3402d80790026015c017804100fa004405c80b101c31124953876d0f0a499c05bc0ed1c4d02c63408405003e0f4c955853907261db43c292670a022824268407d805e415403cc013002238ac0098057005e01042718011017201445f2405b801638b202bc05b0082004c017807900ae03340dd8f4301d2053c089807d06fa1f14446407d880a0f4c3408f511f4611240b592a70ede1dc4392870901e101e624a80110362449c03e8e2c80b700440098e2b005e0074009804107a6097c5f0851b09c5015e35d802f8026389402b805b00260104017822307a6007c00880b900f2499a017c0570026010401783d31b5e124467b402f80ae016c009802f0ebe06d498684b8813302dc3e180e280af0384058805b002601041e9801101324f54077803d01fa1e3c6b180571abd03f601e80b907a60e9467d930521c903be63f84671879026600e80b701324eb43e1810701c7109436b87e28163016c204801d0026010405880e318f600f425d932519ee356c0bc80fc81634a54708405b8026016c0208be51c4a00441e98daf21e2476a02dc013008202c402d8e2d071a002a058c01317ca004c02d841500823894058801121e102c61e989c924ce1e0c67b870d1eaa4e246ad405b8026010402d80b0816700d412282c10a2d02c65f280b10166389205cc411081e38d2059c3d3017102c66ff83d31c4a064c90080b11c4d016e0098be502021a0c1b6851f016610a4009804107a60e3408280ef27c633e483c8ab52422016c32786ec81df0db428f81df228a03ba082c1010166004c02083d313920db428f81df228a33dc077c1ab01dd04060098dff002201041e980e117ca01144e4819320f245045268e2b19ee186c22584111eaa356c2ec91ed279d03860098e248167004c02080b307a62f9471280b99392363c67b40b398f637fc5f28e250326070a009c287002501ce2ec85dd1d61014634083d3048e140455692668027014402083d30026101c0598073036e02e401889ab202229c40b580e1026632d408293030a16456c29c878918aa43a43a1820118c103866249337020902e682b8c6a80e702cc009805100820f4c01e81b700e6453c69881330e9a2eea039c1b720ae00c44d58a711a9e02e46a78ce900e640f467540b99bca05dc6dd40b380a202cc00e825f194102ce02080510026415c0db8407022602e40d28fd71ff2071c38b8133264a02ca05cc01d07a6097c68f83ed1afd004e028804107a602e40098063002203840808109022a31cc98187830e1a480463281870d1a324208ac3d30c89042600885d9198903861e9801100c615e406e80e081eb1e4c3dc40138172014402080f500224f0400940f5871a002c07a8c248173014402083d30172018c008851b0af2038608480e08227097c08840b9817203ae0088c228173014424a80b9003a04942ee8c108173097c028c287051202e4028804101d6044c002801f07a6048408a811d0f061dac08d8392822b102400f83d3226e01d40b581970246140c2448f93134e14e408a8c388247393462487f118b9048600f83d3035e01e408ed317238231ba089c1131971045693381150f05044e6a6811307a631ac2488c44822710246a6801f08220f4c0179289233e3f540b581130a2247043c1876b072614e462d8115a006123c98740eb8172014402083d3007a353408a8121024637cc07593171a9e1e0c3c2876b0e0e439408e8cec824700f41e98491280a4c048a78d9f0f061e148f18d428243010400f83d3024201e49804121807a0f4c02b8de4823b00bc98841158082014405c8d4d003e0f4c01884091e9244e408993010f061dac0918392822704442108669022503f6247861101f9044e153823d067e4c9418d40b9822a014402080b9197a3534636811b020902e608a805100820f4c01e8d4d023a04840188f49022602e4091c539025104862678050823b37bc8a78ee2822b01449568114823714e401881291e91045600e81151d52176475341159da2102421091390bb22ae48f083430b85044e2ec8dec821b102433492ab0c261bba028c28900a102e62ec81051dc10146143804100a202e465c810987a6018c080c03d0201) (ReplayFast.packedGroup 6 0x160088005008240cc0874003a4de072400140078342036401a92ff27363c1c54a82e4800b001400480d4800b007c00380051356004a002c5e10009001e2f08025002600140da8007081200241c6803f0032026c5bd8b3300de2c42012c01900ae0b4a00cc009000e004c00281b5005e014c2088045086a1e0c3b5805d0032009417a8b13160a4f44575405d8ea6004a02bc421002600244e3810c80a7027c5bd402f80122cca009c013003f002405d40138bc200ba004c05d00120142006c05307f242748d0819b225e4b1c0068032801300242fb805700d2017400480130536007c1e9807500f201c41c98539080a16f404091a080e30f4c008876d25b21e140389303198901e602b93ed001101d612f800880d3002403489ab00af017402b406980121094029d1090b4900260298009003e0f4c008805d00d2330461592d90ea501a6009829b00d2033400880091e92308a034c01300ae0f4c00885e727aa32e496c90e5255a351a02bc00901d5014e02e805300223b42029c05300ba109400480111846015c21883eb0812007c1e980110dde28242b5866b02d64a849eb844f2515015e008874d003e0f4c1c9876d0f0a47046f4405380ba002404c80ea8013004c00485e100a300740088ea280670904122829124890026009805d001217a4019801104be3b5a019c011081e014476f4009802600242f080111da2004402983d30066185c9b98cb88067004402b803300a725e465c400980ba002404680130536004402b80cf0fc6071c189805280af0f4c2f480110206017a029c5e11da2178400f83d303a21c443a08d9325d237a41d78511054607fa004c069011a004c14d8057019e1f8c0e3805300224de45dc8fe90e221d042f0801300123b446f485112031015e02b806980261784008801306563b5c0ad8283081e029202bc01307a6004402b8f5500ba017e76889c91a6901762f0801280af00442f08a0107a603e48a0403385060022017c007000a00bc00980410066017c56f805d018e004405e836b00ad0176501868d166601a41e1926d080a004416980bd26ba01742a0843b023101a60088c650f064c0c5c784110bba10d42c88b9080bf0104009802f000a001c019801100ea031c03c806900bd01e629283cb071a008c599807901362dec0608af880f30e3403188e10af20fa203ac52500f201d456f407987860b4c05e93b506d61a0c2cc928e80eb008c0088b3300f22e242ee807480f3008c3de91b680eb2e145c58a23067100ce12f8007000a00bc00980410842004403a83c300d20b4c5e28b3316f6008c28891d7016e00cc387928f16221db429c83970892458c18a8f9680eb0b8c008807500bf017c56f4075940607949469062800f004c00380d480af437c341837b251d00fe04980aa800f00140178075000a0c4c0208013000a001c0d98fc7096a02f2003c02f051200bc00280130082001c143803f00ae4d441694057964619145c4817d091900fe4d68aa10b2626c2003cb7b15be2c8c58888cb091e113c0584005807e001c5278079007e001c24d8013000a007406d85dd024a2dba002c03f000e015c017801300fa2ccc002849b1c9a2d541438125018e394c29482f0800b0104009807d005e015c01f80071666126c1438125000a2b9c2ee8ae8800b021c0028089171e025c5cb4089830e48043858f0f0bba255c5c8408796021774581407d84be00fa003c013005e015c01f8007003a021c03e8b66810f2c8c14381b716662be458887b716f901f601f8007084212543774007800e01e6144802e800f011400e805700260104003811112822c8456d8af700cb49bc0e48c8f0e15001e0208013005e015c01f804504be001c0328b30800f00140f580c7000e2b445698ae3159a05c424981cb0a1602541c488b1115607fc26683271165001e002807d24021c2c7878079000e2c9c57681390151001e900870b071a02e4003809b0c8901e65778d4f0fda2cda032cb1d15ae2d540038e4c80bb2b7c5be800716450116143802e807f004c5bd802f05120104009802f00ae01940228b33050e4a2405692890812144400e803f264a0174586403f8a2201e43079241004a00fa03cc511070201e4044805d15d501e658a805d804a113c01f404580262dec02b802f002601040a98289050e00741c08b3300ba011406d8af701122da2022cb33008a2b9c5808b8f00460302022cb33070201145718089159901160028381008a01e40448b7c80f348643888f290e161c84011818b010e144400e838115fa26bc2448bff219245cc1d3866f089616d42e6877d09d603d4273405d850e2ccc02e935b00f1017656f8287018e0e3490c805f0e163c3c57c8b7f08420f0c5e2805d016d025606381eb1122025459b8b2703922bf2032c5a700ae00bc009804100ca01a40328bb9050e48043858f0f1e1610bc5998b7b16461f9457c40b78be64d72032c011050e2c8c02f8ae1159a5014569405f8c8a2e2458093731675015e017805700ca017c05b40bd871a002c5c140b7850e066c24d9127002901f60bd8b2280cb039c02b405f80ae00bc82b8057005e004c0208011080a097c35d90bd26aa01e202dc405035a46847df4057805e353401780130082016c02b806900262dec0208013005e016c02b805f00ca0a1c07780e901d9019602f80410026))) (q (q (ReplayFast.packedGroup 6 0x1ea01ac02b003a0c4c03e8193216900ae03a800b00d600e4015841f17960a0c14d85c9007600d4189807c8077433c38c841f17960a0c3b580030c2e006c03e868d0f9614e41cb844909aa1a14280804b00ad00d60508d67143a00d40dc8175021500ae01581c7039e00ec7ff807a8077002c035402b801601ac01c841f213e00ac2fb8152805700e42e480a102f6061c009807900f61fbc646842c80430f5472c400b8016004c010801d011e01ec7e6870b1e1e0044034841f00f23cdc83d803701120102010c00b002640cc0388fcd0e161dcc0088069080a00840208043082e42f4024402184be01d4941807b06264f0403e809700ad006603c80b4801700e400c800b003a4b4c903400b801600e40108019007a00ec00a910f0e321c342a5802b012100ee00590710041002e010857900320284038803b008e0054031800b24a9011e0388039083e006401e910f0e322f2c38682832402047c03e400ba782097c0058056807700e420f8019003a1f849034039802201a2010c01100d2006420f8f370e321c349038049003a006420f802101ca0294038402187aa0082015c18d013500860108f370fea1c64386876b2016480200cc03700560064038402b806e00041378079018a0e34072848b007200ec1f080c5009a407c81784050056414c11e911b0aaa1514036868d0366022a01dc0c500fd00e6015801d031e00e404180f7146d00e600e838d01ca0014245802107860f84872804d0ede40bc3928086806700a404e402f830a0142007c48307d22412006c02f050e003400380790ff1003603c800d21c2155c01c87950066024a006c00d0152004c03880790d76007490c870b0e1e1c4478587231e5200ec023802b0c02005c035800f00cd00ee00a801300e21aec00e92190e1e1db438381890046023401b80cf009e012424183e904b240fc34880611136020429c803b0cf502a600680130152005403482670bb60122054c07500e201e400e872f2432122438782b30eda01ac30080330a7215342418690801b01c4011801500f201a40008037015200342a680fb00920fa43d693b5008102a60548015000200dc038802300d20074055804909060fa43d689c9008201ac01a8a9a815701c40548075003a122403c854d00660014035818f016102a635d8069002a01c40008037004601e400e80a90092120c3d689c9008201ac3e08f31006502a600e804f8a9a01c403c803300d6481c4e4870b07864954785926d276a150c4da847508f60e6c03d82c320d100ce01a80b3009e00ca028c17300a1019e033807a814b00e42ab90e10f96024a04cc0991fa1007e00f8008813f1f4452a80d71f91027652a827a810f04bc043409b850644aa004d13d0011026622d80ae80cf113c0334095a11e0002049c24121c6091202dcfc71eaa016a048c7cb00f9022600787d0810f03443e84005800a0c5a040c005013901f60028e4880f700146c14079800a2a5a03bc0051d7901d60028eb480e700147354071800a39a2037c0051a4d01ae0028d2480d3001475c405f800a3afa02ec0051bb9015e0028eba80a3001466a4049800a3ada020c0051d2500fe0028b72806f00145b8402f800a32a200ec0051d6500560028e1a802700146ed40079826001600393290009001e00880131db6004c0038011050e179c71540078026001c03b40138bc2001c2ec8d50800f00149948011003a0bac01b801d0022004c0488015005e4dcc7688041002a00bc0098011003a024401f8e2b006e008c00e84130142004403180510f0603cc386876b24024a949b78187089229cc0038d6c807f004c008801d012200fc02880490f05014601b801d082600442f184350b223b7a024c037003a00443868c6524021a3424f40158082004c008801d012200140178015000236da00ac005009a00740088015009200dc00e801100bd01269958de8802b00740088de9006e028406e805d0029010600e8050806f001499480370bce00fe00e8048805f00740174037803a0044002803722ee38aa01bc0111846007600293290bc2176400e8e28804b00b400fc33f227a08f200ec005265200dc01f800522ee09bc012801d03e2104c05080130082176403183c3038a032c026921922aa1c2c00f8f0f1e161f942e58d90808300fc02b93c10bba3b7200fc12f155e07c4002802b0022010400f8bab02a1015e01b80a107a2191201fc037004a17640098a7d003a398c20980050fa2003c9708d76806f00148bb865c804b009400285d90c8d009603480a1000a00040128037009a3c5c1e18644806f001400080c504de4734994801d00e5009602b8013000a0004062826f239a4ca4209803f006e00940268f17078610d43c1870d240e344202bc0050002031413791cd014200540028001018a09bc8e693291286001499480a100ae01760028001018a013402e406980d2001400085e11b5d01a6002917700d23d245e98f49000a4ca413791cd00f501a60628bd280bb0014137802b2656407c7e3911a805f0044017405780260014000801d038a191472e405388123f5499281be808b07248a540419a663b5407f8354807f004c82d8004806f004c7f0402f802639ea012c01d0026397200fc2df01be436c120401383a6004a00cd0510001004e00290e1016a00dc064400d8f960032004c06b2235) (ReplayFast.packedGroup 4 0xa00cd289036a169a001c0190006004425480a127ae12ec0d4802c803306d4001c01900220284001401980324ec40094019807201ac189807b01a607246288f092469005e0da8f49227200c400f833f054e401200ad139037e3d24018800b003e014c14282a702ca446c00b82db00b1002e534802722ee0092001c0310011000601c80010056002c03580370036433c38c870d00064ef48ec807b1eaa004a001c001006e00e40018015219e1c6c3a287070e321dac00d800b00d600ac26e801d04be0104815804923a201c441b87bf14624a94348811706e1000e011807b000200dc01e800b00d600e420f802b0032007412f805b0026000c7e880708033008c03d8001006e006c00c4023800200dc005806b0072107c0158f550026008c00e87e123b1008e000802b001601ac7aa801301420c4c03e8187006e097c04c804100e201546b440198072107c3f093bc800705bc00140018072000400c400380460112000c003083e000400580a100d600a42bc8063078602140328012805300a40208079001601ac04f80008053002c0358023071a453404a80128007002c035807b00f200ca000c00b01420064008806b00d200040098029000601ec06c8034803300640384035802e093c14c402b806e40cc0388075005600d400d801d0652)) (q (ReplayFast.packedGroup 2 0x2a001c001000e000c6a68013001e001400c8039083e00bc00a801b091e034c0e4815d0e6e1c747d880368037001403d4015a2ee000a007c01900d5001600283130032004425480a100290016001800522f2004c00c806b00ea10dc01b4005800645dc00c8013003612a40a7808108c20014007401b899e) (q (ReplayFast.packedGroup 1 0x28418e8003018606a400440038022000c02f841f0142001401f803d014e1c6c3839139014601cc204805d0b4e42f49448077004201ba002cf49017e) (ReplayFast.packedGroup 0 0x8800d0002001c00880a10006005c03e4003848644e47a480310022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30307 : (runProg 6 (evenMask 217) (s30307,get4 s30307 0) p30307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h44 h56 h82 h85 h86 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u87 := (R (R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86) u117 117)
  have u93 := (R (R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86) u117 117)
  have u23 := (R u87 Z1148 87)
  have u89 := (R u121 (R u93 (R u91 Z1293 91) 93) 121)
  have u29 := (R u93 Z1447 93)
  have u95 := (R u93 (R u91 (R u87 Z1590 87) 91) 93)
  have good : Claims4 f s30307 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4008 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z803 u8 8),Z6169,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u118 (R u101 Z1937 101) 118),Z6996,(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,⟨(R u121 Z2932 121),Z7643,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z191,Z4708,Z191,Z191⟩,⟨Z1040,Z6568,Z1040,Z1040⟩,⟨(R Z2220 u108 108),Z7114,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u118 Z3198 118),Z7755,(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩,⟨⟨Z499,Z4981,Z499,Z499⟩,⟨(R u91 Z1423 91),Z6746,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2435,Z7238,Z2435,Z2435⟩,Z3347⟩,⟨⟨Z682,Z5750,Z682,Z682⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6867 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 Z2652 56),Z7366,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4152,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z821,Z6277,Z821,Z821⟩,⟨(R u101 Z1995 101),(R (R Z7018 u44 44) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2974 121),(R Z7663 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z300,(R Z4761 u8 8),Z300,Z300⟩,⟨(R u56 Z1216 56),(R Z6625 u104 104),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u101 Z2317 101),(R (R Z7138 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3251,(R (R Z7778 u44 44) u108 108),Z3251,Z3251⟩⟩,⟨⟨(R u91 Z548 91),Z5138,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1512,Z6770,Z1512,Z1512⟩,⟨Z2477,Z7261,Z2477,Z2477⟩,Z3401⟩,⟨⟨Z704,Z5874,Z704,Z704⟩,⟨Z1761,Z6897,Z1761,Z1761⟩,⟨Z2683,Z7391,Z2683,Z2683⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4332 u86 86),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u82 (R Z932 u81 81) 82) u86 86),Z6456,(R (R u82 (R Z932 u81 81) 82) u86 86),(R (R u82 (R Z932 u81 81) 82) u86 86)⟩,⟨(R u121 Z2102 121),Z7043,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7698 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z391,(R (R Z4800 u8 8) u86 86),Z391,Z391⟩,⟨(R u82 Z1347 82),Z6676,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2358,Z7161,Z2358,Z2358⟩,⟨(R u56 Z3275 56),(R Z7807 u104 104),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z593,(R Z5193 u86 86),Z593,Z593⟩,⟨(R u93 Z1533 93),Z6820,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u118 Z2568 118),Z7283,(R u118 Z2568 118),(R u118 Z2568 118)⟩,Z3472⟩,⟨⟨Z721,Z5993,Z721,Z721⟩,⟨Z1817,Z6923,Z1817,Z1817⟩,⟨(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120),Z7442,(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120),(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120)⟩,Z3789⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4572,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u82 Z1016 82),(R (R Z6505 u44 44) u108 108),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z2165 u108 108),Z7067,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z3137 121),Z7736,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4861 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1391 91),Z6725,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2389,Z7191,Z2389,Z2389⟩,⟨Z3306,Z7833,Z3306,Z3306⟩⟩,⟨⟨(R Z643 u29 29),(R Z5464 u86 86),(R Z643 u29 29),(R Z643 u29 29)⟩,⟨Z1631,Z6844,Z1631,Z1631⟩,⟨Z2616,Z7339,Z2616,Z2616⟩,Z3614⟩,⟨⟨Z763,(R (R Z6076 u44 44) u108 108),Z763,Z763⟩,⟨(R (R Z1865 u104 104) u108 108),Z6973,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u56 Z2869 56),(R Z7467 u104 104),(R u56 Z2869 56),(R u56 Z2869 56)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4020 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z809,(R Z6201 u104 104),Z809,Z809⟩,⟨(R u118 (R u101 Z1941 101) 118),(R Z7001 u104 104),(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,⟨(R u121 Z2940 121),Z7647,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4733 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u87 (R u85 Z1178 85) 87),Z6577,(R u87 (R u85 Z1178 85) 87),(R u87 (R u85 Z1178 85) 87)⟩,⟨(R u37 Z2278 37),(R (R Z7121 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u118 Z3202 118),Z7761,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z507,Z5062,Z507,Z507⟩,⟨(R u91 Z1427 91),Z6752,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2443,Z7244,Z2443,Z2443⟩,Z3359⟩,⟨⟨Z686,Z5758,Z686,Z686⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6872,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2658 56),(R Z7373 u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4212,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z825,Z6305,Z825,Z825⟩,⟨(R u101 Z1999 101),Z7023,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2978 121),(R (R Z7669 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),(R Z4766 u8 8),(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R u87 Z1235 87),(R (R Z6633 u44 44) u108 108),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2329,(R (R (R Z7145 u44 44) u104 104) u108 108),Z2329,Z2329⟩,⟨(R Z3262 u95 95),Z7785,(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨(R u91 Z557 91),Z5147,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1516,Z6775,Z1516,Z1516⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7268 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3432⟩,⟨⟨Z708,(R (R Z5926 u44 44) u108 108),Z708,Z708⟩,⟨Z1786,Z6902,Z1786,Z1786⟩,⟨Z2693,Z7424,Z2693,Z2693⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4520,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z945 27),(R Z6464 u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2117,Z7048,Z2117,Z2117⟩,⟨(R Z3075 u44 44),(R (R (R Z7705 u44 44) u104 104) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z4807 u8 8) u86 86),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u82 Z1353 82),Z6700,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2368,Z7169,Z2368,Z2368⟩,⟨Z3280,(R Z7814 u104 104),Z3280,Z3280⟩⟩,⟨⟨Z605,Z5373,Z605,Z605⟩,⟨Z1542,Z6825,Z1542,Z1542⟩,⟨(R u118 Z2578 118),Z7289,(R u118 Z2578 118),(R u118 Z2578 118)⟩,Z3509⟩,⟨⟨Z726,Z6005,Z726,Z726⟩,⟨Z1822,Z6927,Z1822,Z1822⟩,⟨Z2806,Z7448,Z2806,Z2806⟩,Z3829⟩⟩,⟨⟨⟨Z174,Z4596,Z174,Z174⟩,⟨Z1022,Z6512,Z1022,Z1022⟩,⟨(R Z2169 u108 108),(R Z7074 u104 104),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 (R u93 Z3150 93) 121),(R (R (R Z7741 u44 44) u104 104) u108 108),(R u121 (R u93 Z3150 93) 121),(R u121 (R u93 Z3150 93) 121)⟩⟩,⟨⟨Z472,(R Z4866 u8 8),Z472,Z472⟩,⟨(R u27 Z1395 27),Z6730,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2404,Z7197,Z2404,Z2404⟩,⟨(R Z3314 u120 120),Z7839,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R Z666 u69 69),Z5601,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1646,Z6851,Z1646,Z1646⟩,⟨Z2630,Z7347,Z2630,Z2630⟩,Z3632⟩,⟨⟨(R Z773 u95 95),Z6088,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6978,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u56 Z2879 56),(R (R Z7472 u44 44) u108 108),(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4032 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z813,Z6245,Z813,Z813⟩,⟨(R u37 Z1961 37),Z7008,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2948 57),(R (R Z7653 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4751 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u87 (R u85 Z1186 85) 87),Z6585,(R u87 (R u85 Z1186 85) 87),(R u87 (R u85 Z1186 85) 87)⟩,⟨(R u37 Z2290 37),Z7126,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3211,Z7768,Z3211,Z3211⟩⟩,⟨⟨Z511,Z5078,Z511,Z511⟩,⟨Z1446,(R (R Z6757 u44 44) u108 108),Z1446,Z1446⟩,⟨Z2450,(R (R Z7250 u44 44) u108 108),Z2450,Z2450⟩,Z3376⟩,⟨⟨Z690,Z5773,Z690,Z690⟩,⟨(R Z1734 u38 38),Z6877,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2662,(R (R Z7379 u44 44) u108 108),Z2662,Z2662⟩,Z3716⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4252,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z829,(R (R Z6321 u44 44) u108 108),Z829,Z829⟩,⟨(R u56 Z2019 56),Z7030,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u121 Z2982 121),Z7674,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4777 u8 8),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6645 u44 44) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2341,(R Z7151 u104 104),Z2341,Z2341⟩,⟨(R u56 Z3266 56),Z7793,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z570,Z5154,Z570,Z570⟩,⟨Z1520,Z6782,Z1520,Z1520⟩,⟨(R u57 Z2497 57),(R (R Z7273 u44 44) u108 108),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3439⟩,⟨⟨Z712,Z5961,Z712,Z712⟩,⟨Z1799,(R (R Z6910 u44 44) u108 108),Z1799,Z1799⟩,⟨(R Z2698 u120 120),Z7428,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4536,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 (R u87 Z980 87) 91),Z6472,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R Z2140 u44 44),Z7053,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z3099 u108 108),(R (R Z7716 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z406,(R Z4831 u8 8),Z406,Z406⟩,⟨(R u27 Z1368 27),Z6715,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2376,Z7177,Z2376,Z2376⟩,⟨Z3291,(R (R Z7821 u44 44) u108 108),Z3291,Z3291⟩⟩,⟨⟨(R Z614 u108 108),Z5379,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1572 27),Z6833,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u82 Z2583 82),Z7301,(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3564⟩,⟨⟨Z745,Z6016,Z745,Z745⟩,⟨Z1830,Z6936,Z1830,Z1830⟩,⟨(R u87 Z2850 87),(R (R Z7454 u44 44) u108 108),(R u87 Z2850 87),(R u87 Z2850 87)⟩,Z3854⟩⟩,⟨⟨⟨Z181,Z4664,Z181,Z181⟩,⟨(R u82 Z1028 82),Z6525,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z2193 u44 44),Z7078,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z3180 u54 54),(R Z7746 u104 104),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z481,(R Z4883 u8 8),Z481,Z481⟩,⟨(R u27 Z1399 27),Z6736,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2418,Z7228,Z2418,Z2418⟩,⟨Z3319,Z7848,Z3319,Z3319⟩⟩,⟨⟨Z674,Z5615,Z674,Z674⟩,⟨Z1650,(R (R (R Z6856 u44 44) u104 104) u108 108),Z1650,Z1650⟩,⟨Z2642,(R (R Z7355 u44 44) u108 108),Z2642,Z2642⟩,Z3641⟩,⟨⟨Z777,Z6124,Z777,Z777⟩,⟨(R u101 Z1889 101),(R (R Z6985 u44 44) u108 108),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2918 57),Z7478,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨Z35,Z4080,Z35,Z35⟩,⟨Z817,(R Z6261 u104 104),Z817,Z817⟩,⟨(R u37 Z1971 37),(R Z7014 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2953 57),Z7658,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4757 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u87 Z1199 87) u95 95),(R Z6605 u104 104),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨(R u101 Z2310 101),Z7132,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3236,(R Z7774 u104 104),Z3236,Z3236⟩⟩,⟨⟨(R u27 Z531 27),(R Z5093 u86 86),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u93 (R u85 Z1493 85) 93),Z6762,(R u93 (R u85 Z1493 85) 93),(R u93 (R u85 Z1493 85) 93)⟩,⟨(R Z2460 u44 44),Z7255,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3384⟩,⟨⟨Z700,Z5800,Z700,Z700⟩,⟨Z1749,Z6886,Z1749,Z1749⟩,⟨Z2675,Z7384,Z2675,Z2675⟩,Z3722⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4296,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z925 82),Z6333,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u57 Z2076 57),Z7037,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7688,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z382,(R Z4789 u8 8),Z382,Z382⟩,⟨(R Z1329 u18 18),Z6660,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2351 u38 38),(R (R Z7156 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3270,(R (R (R Z7801 u44 44) u104 104) u108 108),Z3270,Z3270⟩⟩,⟨⟨(R Z588 u44 44),Z5176,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1525 u29 29),Z6789,(R Z1525 u29 29),(R Z1525 u29 29)⟩,⟨Z2541,Z7278,Z2541,Z2541⟩,Z3449⟩,⟨⟨Z716,Z5969,Z716,Z716⟩,⟨Z1812,Z6917,Z1812,Z1812⟩,⟨(R (R Z2722 u21 21) u54 54),Z7434,(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩,Z3780⟩⟩,⟨⟨⟨Z139,Z4556,Z139,Z139⟩,⟨Z1008,Z6488,Z1008,Z1008⟩,⟨Z2160,(R Z7060 u104 104),Z2160,Z2160⟩,⟨(R Z3103 u108 108),Z7728,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4856 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1380 91),Z6721,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2380,Z7182,Z2380,Z2380⟩,⟨Z3297,(R (R Z7826 u44 44) u108 108),Z3297,Z3297⟩⟩,⟨⟨Z618,(R Z5436 u86 86),Z618,Z618⟩,⟨Z1622,(R Z6840 u104 104),Z1622,Z1622⟩,⟨(R u82 Z2587 82),(R Z7335 u104 104),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3599⟩,⟨⟨Z754,Z6060,Z754,Z754⟩,⟨Z1847,Z6942,Z1847,Z1847⟩,⟨(R u56 Z2865 56),Z7460,(R u56 Z2865 56),(R u56 Z2865 56)⟩,Z3861⟩⟩,⟨⟨⟨Z187,Z4684,Z187,Z187⟩,⟨Z1032,Z6548,Z1032,Z1032⟩,⟨Z2211,(R Z7110 u104 104),Z2211,Z2211⟩,⟨(R u118 Z3193 118),(R (R Z7750 u44 44) u108 108),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z488,(R Z4891 u8 8),Z488,Z488⟩,⟨(R u27 Z1403 27),(R (R Z6741 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2431,Z7232,Z2431,Z2431⟩,Z3337⟩,⟨⟨Z678,Z5710,Z678,Z678⟩,⟨(R Z1654 u95 95),(R Z6862 u104 104),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2647,Z7360,Z2647,Z2647⟩,Z3651⟩,⟨⟨Z784,(R (R Z6144 u44 44) u108 108),Z784,Z784⟩,⟨(R u101 Z1895 101),Z6992,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2928 57),Z7485,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z3984 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4009 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z806,Z6185,Z806,Z806⟩,⟨(R u101 Z1938 101),Z6997,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2933 121),(R Z7644 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z192,Z4724,Z192,Z192⟩,⟨Z1109,(R Z6572 u104 104),Z1109,Z1109⟩,⟨(R Z2221 u108 108),Z7116,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u118 Z3199 118),Z7757,(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨Z501,Z4988,Z501,Z501⟩,⟨(R u91 Z1424 91),Z6747,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2437,Z7239,Z2437,Z2437⟩,Z3351⟩,⟨⟨Z683,Z5751,Z683,Z683⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6868 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2653 56),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u56 Z2653 56),(R u56 Z2653 56)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4164,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z822,Z6285,Z822,Z822⟩,⟨(R u101 Z1996 101),(R (R Z7020 u44 44) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2975 121),(R Z7665 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4762 u8 8),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u56 Z1219 56),(R Z6628 u104 104),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 Z2320 101),Z7140,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3258,(R (R Z7780 u44 44) u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u91 Z550 91),Z5139,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1513,(R (R Z6772 u44 44) u108 108),Z1513,Z1513⟩,⟨(R (R Z2482 u104 104) u108 108),Z7264,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3415⟩,⟨⟨Z705,Z5906,Z705,Z705⟩,⟨Z1763,Z6899,Z1763,Z1763⟩,⟨Z2687,Z7393,Z2687,Z2687⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4428,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 (R Z933 u81 81) 82),Z6457,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u121 Z2106 121),(R Z7045 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3052,Z7699,Z3052,Z3052⟩⟩,⟨⟨Z393,(R (R Z4802 u8 8) u86 86),Z393,Z393⟩,⟨(R u82 Z1348 82),Z6684,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2365,Z7162,Z2365,Z2365⟩,⟨Z3276,(R Z7808 u104 104),Z3276,Z3276⟩⟩,⟨⟨Z596,(R Z5219 u86 86),Z596,Z596⟩,⟨(R u93 Z1536 93),(R Z6821 u104 104),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u82 Z2571 82),Z7285,(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3475⟩,⟨⟨Z722,(R Z5997 u104 104),Z722,Z722⟩,⟨Z1818,(R Z6924 u104 104),Z1818,Z1818⟩,⟨(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120),Z7444,(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120),(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120)⟩,Z3801⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4580,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u82 Z1018 82),(R (R Z6507 u44 44) u108 108),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z2166 u108 108),Z7070,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 (R u93 Z3138 93) 121),Z7737,(R u121 (R u93 Z3138 93) 121),(R u121 (R u93 Z3138 93) 121)⟩⟩,⟨⟨(R Z455 u89 89),(R Z4862 u8 8),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u91 Z1392 91),Z6726,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2392,Z7193,Z2392,Z2392⟩,⟨Z3309,Z7835,Z3309,Z3309⟩⟩,⟨⟨(R u93 Z647 93),(R Z5474 u86 86),(R u93 Z647 93),(R u93 Z647 93)⟩,⟨Z1643,Z6846,Z1643,Z1643⟩,⟨Z2621,Z7341,Z2621,Z2621⟩,Z3616⟩,⟨⟨Z765,Z6080,Z765,Z765⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6974 u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u56 Z2876 56),(R (R Z7468 u44 44) u108 108),(R u56 Z2876 56),(R u56 Z2876 56)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4021 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z810,(R (R Z6205 u44 44) u108 108),Z810,Z810⟩,⟨Z1958,(R (R Z7002 u44 44) u108 108),Z1958,Z1958⟩,⟨(R u121 Z2942 121),Z7648,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4734 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u87 Z1180 87),Z6580,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u37 Z2281 37),Z7122,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3203,Z7762,Z3203,Z3203⟩⟩,⟨⟨Z508,Z5065,Z508,Z508⟩,⟨(R u91 Z1428 91),Z6753,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2444,Z7246,Z2444,Z2444⟩,Z3372⟩,⟨⟨Z687,Z5760,Z687,Z687⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6873,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 Z2659 56),(R Z7375 u104 104),(R u56 Z2659 56),(R u56 Z2659 56)⟩,Z3707⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4216,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z826,Z6308,Z826,Z826⟩,⟨(R u101 Z2000 101),Z7025,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2979 121),(R (R Z7671 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4769 u8 8) u86 86),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1244,(R (R Z6636 u44 44) u108 108),Z1244,Z1244⟩,⟨Z2330,(R Z7146 u104 104),Z2330,Z2330⟩,⟨(R Z3263 u95 95),Z7786,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u91 Z558 91),Z5148,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1517,Z6777,Z1517,Z1517⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7270 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3433⟩,⟨⟨Z709,Z5930,Z709,Z709⟩,⟨Z1787,Z6906,Z1787,Z1787⟩,⟨(R Z2694 u120 120),Z7425,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4524,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 (R u87 Z967 87) 91),(R (R Z6465 u44 44) u108 108),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z2122,Z7049,Z2122,Z2122⟩,⟨(R Z3076 u44 44),(R (R Z7712 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z4810 u8 8) u86 86),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R Z1356 u89 89),Z6712,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2369,Z7172,Z2369,Z2369⟩,⟨(R u56 Z3281 56),(R Z7817 u104 104),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z608,Z5375,Z608,Z608⟩,⟨Z1545,Z6827,Z1545,Z1545⟩,⟨(R u118 Z2579 118),Z7292,(R u118 Z2579 118),(R u118 Z2579 118)⟩,Z3510⟩,⟨⟨Z728,Z6008,Z728,Z728⟩,⟨Z1824,Z6928,Z1824,Z1824⟩,⟨(R u56 Z2807 56),Z7449,(R u56 Z2807 56),(R u56 Z2807 56)⟩,Z3830⟩⟩,⟨⟨⟨Z175,Z4616,Z175,Z175⟩,⟨Z1025,Z6513,Z1025,Z1025⟩,⟨Z2170,(R (R Z7075 u44 44) u108 108),Z2170,Z2170⟩,⟨Z3158,(R Z7742 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z475,(R Z4867 u8 8),Z475,Z475⟩,⟨(R u27 Z1396 27),Z6731,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2406,Z7198,Z2406,Z2406⟩,⟨(R Z3315 u120 120),Z7842,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z671,Z5606,Z671,Z671⟩,⟨Z1647,Z6852,Z1647,Z1647⟩,⟨Z2632,Z7349,Z2632,Z2632⟩,Z3633⟩,⟨⟨(R Z774 u95 95),Z6100,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u37 Z1879 37),Z6980,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 (R Z2881 u54 54) 56),(R (R Z7473 u44 44) u108 108),(R u56 (R Z2881 u54 54) 56),(R u56 (R Z2881 u54 54) 56)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4040 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z814,Z6249,Z814,Z814⟩,⟨(R u37 Z1962 37),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2949 57),Z7654,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4752 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u87 (R u85 Z1187 85) 87),Z6588,(R u87 (R u85 Z1187 85) 87),(R u87 (R u85 Z1187 85) 87)⟩,⟨(R u37 Z2291 37),(R Z7129 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3219,(R (R (R Z7769 u44 44) u104 104) u108 108),Z3219,Z3219⟩⟩,⟨⟨Z512,Z5082,Z512,Z512⟩,⟨(R u93 (R u85 Z1481 85) 93),Z6758,(R u93 (R u85 Z1481 85) 93),(R u93 (R u85 Z1481 85) 93)⟩,⟨Z2451,Z7251,Z2451,Z2451⟩,Z3378⟩,⟨⟨Z691,Z5776,Z691,Z691⟩,⟨(R Z1735 u38 38),Z6879,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u56 Z2664 56),(R (R Z7381 u44 44) u108 108),(R u56 Z2664 56),(R u56 Z2664 56)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4272,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z852 u18 18) u21 21),Z6325,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R u56 Z2028 56),Z7032,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7676,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z348 u69 69),(R Z4782 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6652 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2342,(R (R Z7152 u44 44) u108 108),Z2342,Z2342⟩,⟨Z3267,(R (R (R Z7797 u44 44) u104 104) u108 108),Z3267,Z3267⟩⟩,⟨⟨Z576,Z5156,Z576,Z576⟩,⟨(R Z1521 u29 29),(R (R Z6786 u44 44) u108 108),(R Z1521 u29 29),(R Z1521 u29 29)⟩,⟨(R u57 Z2499 57),(R (R Z7274 u44 44) u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3441⟩,⟨⟨Z713,Z5964,Z713,Z713⟩,⟨Z1800,Z6911,Z1800,Z1800⟩,⟨(R Z2699 u120 120),Z7429,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4544,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z982 91),Z6473,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2148,Z7056,Z2148,Z2148⟩,⟨Z3100,(R (R Z7717 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z411 1),(R Z4836 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1369 27),Z6716,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2377,Z7178,Z2377,Z2377⟩,⟨Z3293,(R (R Z7822 u44 44) u108 108),Z3293,Z3293⟩⟩,⟨⟨(R Z615 u108 108),Z5405,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1606,Z6835,Z1606,Z1606⟩,⟨(R u118 Z2584 118),Z7303,(R u118 Z2584 118),(R u118 Z2584 118)⟩,Z3566⟩,⟨⟨Z750,Z6023,Z750,Z750⟩,⟨Z1831,(R (R Z6939 u44 44) u108 108),Z1831,Z1831⟩,⟨(R u87 Z2852 87),Z7455,(R u87 Z2852 87),(R u87 Z2852 87)⟩,Z3858⟩⟩,⟨⟨⟨Z184,Z4668,Z184,Z184⟩,⟨(R u82 Z1029 82),Z6528,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z2194 u44 44),Z7080,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u118 Z3186 118),(R Z7747 u104 104),(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨Z483,(R Z4886 u8 8),Z483,Z483⟩,⟨(R u27 Z1400 27),Z6737,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2425,Z7229,Z2425,Z2425⟩,⟨Z3321,Z7851,Z3321,Z3321⟩⟩,⟨⟨Z675,Z5616,Z675,Z675⟩,⟨Z1651,(R Z6857 u104 104),Z1651,Z1651⟩,⟨Z2644,Z7356,Z2644,Z2644⟩,Z3642⟩,⟨⟨Z778,Z6128,Z778,Z778⟩,⟨(R u101 Z1890 101),Z6986,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2925 57),Z7481,(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4084,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z818,(R (R Z6265 u44 44) u108 108),Z818,Z818⟩,⟨(R u37 Z1972 37),(R Z7015 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2954 57),(R (R (R Z7660 u44 44) u104 104) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R Z4758 u8 8),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨Z1201,(R Z6609 u104 104),Z1201,Z1201⟩,⟨(R u101 Z2311 101),Z7133,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3239,(R Z7775 u104 104),Z3239,Z3239⟩⟩,⟨⟨(R u91 Z541 91),(R Z5094 u86 86),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u95 95),Z6763,(R (R u93 (R Z1496 u89 89) 93) u95 95),(R (R u93 (R Z1496 u89 89) 93) u95 95)⟩,⟨Z2464,Z7256,Z2464,Z2464⟩,Z3385⟩,⟨⟨Z701,Z5850,Z701,Z701⟩,⟨Z1752,Z6892,Z1752,Z1752⟩,⟨Z2677,Z7386,Z2677,Z2677⟩,Z3742⟩⟩,⟨⟨⟨Z88,Z4304,Z88,Z88⟩,⟨(R u82 Z929 82),Z6336,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u121 Z2093 121),Z7038,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7690 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z384,(R Z4792 u8 8),Z384,Z384⟩,⟨Z1330,Z6665,Z1330,Z1330⟩,⟨(R Z2353 u38 38),(R (R Z7157 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3271,(R (R (R Z7802 u44 44) u104 104) u108 108),Z3271,Z3271⟩⟩,⟨⟨(R Z589 u44 44),Z5177,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u93 Z1527 93),Z6791,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2563 u18 18) u54 54),Z7279,(R (R Z2563 u18 18) u54 54),(R (R Z2563 u18 18) u54 54)⟩,Z3463⟩,⟨⟨Z717,Z5981,Z717,Z717⟩,⟨Z1813,Z6920,Z1813,Z1813⟩,⟨(R u118 Z2796 118),(R (R Z7437 u44 44) u108 108),(R u118 Z2796 118),(R u118 Z2796 118)⟩,Z3784⟩⟩,⟨⟨⟨Z141,Z4560,Z141,Z141⟩,⟨(R Z1011 u18 18),Z6497,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z2161,(R (R Z7061 u44 44) u108 108),Z2161,Z2161⟩,⟨(R u57 Z3106 57),(R Z7733 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4857 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1381 91),Z6722,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2381,Z7184,Z2381,Z2381⟩,⟨Z3300,(R (R Z7828 u44 44) u108 108),Z3300,Z3300⟩⟩,⟨⟨(R Z639 u29 29),(R Z5441 u86 86),(R Z639 u29 29),(R Z639 u29 29)⟩,⟨Z1626,(R (R Z6841 u44 44) u108 108),Z1626,Z1626⟩,⟨Z2594,(R (R Z7336 u44 44) u108 108),Z2594,Z2594⟩,Z3602⟩,⟨⟨Z755,Z6064,Z755,Z755⟩,⟨Z1848,Z6944,Z1848,Z1848⟩,⟨(R u56 Z2866 56),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u56 Z2866 56),(R u56 Z2866 56)⟩,Z3863⟩⟩,⟨⟨⟨Z188,Z4688,Z188,Z188⟩,⟨Z1033,Z6552,Z1033,Z1033⟩,⟨Z2214,(R (R Z7111 u44 44) u108 108),Z2214,Z2214⟩,⟨Z3194,(R (R Z7752 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z491,(R Z4901 u8 8),Z491,Z491⟩,⟨(R u27 Z1404 27),Z6742,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2432,Z7233,Z2432,Z2432⟩,Z3339⟩,⟨⟨Z679,Z5735,Z679,Z679⟩,⟨(R Z1655 u95 95),(R (R Z6863 u44 44) u108 108),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u56 Z2648 56),Z7361,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3661⟩,⟨⟨Z790,Z6152,Z790,Z790⟩,⟨(R u101 Z1898 101),(R Z6993 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2929 57),Z7488,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z3988 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4012 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z807,Z6189,Z807,Z807⟩,⟨(R u118 (R u101 Z1939 101) 118),Z6999,(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,⟨(R u121 Z2935 121),(R (R Z7645 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z193,Z4728,Z193,Z193⟩,⟨(R u87 (R u85 Z1175 85) 87),(R (R Z6573 u44 44) u108 108),(R u87 (R u85 Z1175 85) 87),(R u87 (R u85 Z1175 85) 87)⟩,⟨Z2222,Z7118,Z2222,Z2222⟩,⟨Z3200,Z7758,Z3200,Z3200⟩⟩,⟨⟨Z504,Z5012,Z504,Z504⟩,⟨(R u91 Z1425 91),Z6748,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2438,(R (R Z7241 u44 44) u108 108),Z2438,Z2438⟩,Z3352⟩,⟨⟨Z684,Z5752,Z684,Z684⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6869,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u56 Z2654 56),(R Z7371 u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4172,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z823,Z6301,Z823,Z823⟩,⟨(R u101 Z1997 101),(R (R Z7021 u44 44) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2976 121),(R (R Z7667 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4763 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u87 Z1232 87),(R (R Z6629 u44 44) u108 108),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u101 Z2322 101),Z7141,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3259 u95 95),(R (R Z7781 u44 44) u108 108),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u91 Z554 91),Z5140,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1514,Z6773,Z1514,Z1514⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R (R Z7265 u44 44) u104 104) u108 108),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3417⟩,⟨⟨Z706,Z5918,Z706,Z706⟩,⟨Z1765,Z6900,Z1765,Z1765⟩,⟨Z2688,Z7394,Z2688,Z2688⟩,Z3750⟩⟩,⟨⟨⟨Z113,Z4432,Z113,Z113⟩,⟨(R (R u82 (R Z934 u81 81) 82) u86 86),Z6460,(R (R u82 (R Z934 u81 81) 82) u86 86),(R (R u82 (R Z934 u81 81) 82) u86 86)⟩,⟨(R u121 Z2109 121),(R (R Z7046 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z3073 u44 44),Z7701,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z396,(R (R Z4803 u8 8) u86 86),Z396,Z396⟩,⟨(R u82 Z1350 82),Z6688,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2366,Z7165,Z2366,Z2366⟩,⟨(R u56 Z3278 56),(R Z7811 u104 104),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z602,Z5237,Z602,Z602⟩,⟨Z1538,(R (R Z6822 u44 44) u108 108),Z1538,Z1538⟩,⟨(R u118 (R u82 Z2574 82) 118),Z7286,(R u118 (R u82 Z2574 82) 118),(R u118 (R u82 Z2574 82) 118)⟩,Z3479⟩,⟨⟨Z723,(R (R Z6001 u44 44) u108 108),Z723,Z723⟩,⟨Z1819,(R (R Z6925 u44 44) u108 108),Z1819,Z1819⟩,⟨(R u118 (R (R Z2804 u86 86) u117 117) 118),(R (R Z7446 u44 44) u108 108),(R u118 (R (R Z2804 u86 86) u117 117) 118),(R u118 (R (R Z2804 u86 86) u117 117) 118)⟩,Z3823⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4584,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u82 Z1019 82),(R (R Z6508 u44 44) u108 108),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R Z2167 u108 108),Z7071,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z3143 121),Z7739,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z459,(R Z4863 u8 8),Z459,Z459⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u95 95),Z6727,(R (R u91 (R Z1393 u89 89) 91) u95 95),(R (R u91 (R Z1393 u89 89) 91) u95 95)⟩,⟨Z2401,(R Z7194 u104 104),Z2401,Z2401⟩,⟨(R Z3311 u120 120),Z7836,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u93 Z650 93),(R Z5492 u86 86),(R u93 Z650 93),(R u93 Z650 93)⟩,⟨Z1644,Z6847,Z1644,Z1644⟩,⟨Z2623,Z7343,Z2623,Z2623⟩,Z3619⟩,⟨⟨Z768,Z6084,Z768,Z768⟩,⟨(R Z1867 u104 104),(R (R Z6975 u44 44) u108 108),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u56 Z2877 56),(R (R Z7469 u44 44) u108 108),(R u56 Z2877 56),(R u56 Z2877 56)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4024 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z6209,Z811,Z811⟩,⟨(R u37 Z1959 37),Z7004,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 (R Z2945 u89 89) 121),Z7650,(R u121 (R Z2945 u89 89) 121),(R u121 (R Z2945 u89 89) 121)⟩⟩,⟨⟨Z247,(R Z4740 u8 8),Z247,Z247⟩,⟨(R u87 Z1181 87),Z6581,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u37 Z2284 37),Z7123,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u118 Z3204 118),Z7764,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z509,Z5066,Z509,Z509⟩,⟨(R u91 Z1429 91),Z6755,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2445,Z7248,Z2445,Z2445⟩,Z3373⟩,⟨⟨Z688,Z5771,Z688,Z688⟩,⟨Z1712,Z6874,Z1712,Z1712⟩,⟨(R u56 Z2660 56),(R Z7376 u104 104),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4224,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z827,Z6313,Z827,Z827⟩,⟨(R Z2009 u104 104),Z7026,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2980 121),(R (R Z7672 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4774 u8 8),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1253 u86 86) u120 120),(R (R Z6637 u44 44) u108 108),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z2333,(R Z7148 u104 104),Z2333,Z2333⟩,⟨Z3264,Z7787,Z3264,Z3264⟩⟩,⟨⟨Z560,Z5150,Z560,Z560⟩,⟨Z1518,Z6778,Z1518,Z1518⟩,⟨(R u57 Z2490 57),(R Z7271 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3436⟩,⟨⟨Z710,Z5956,Z710,Z710⟩,⟨Z1788,Z6907,Z1788,Z1788⟩,⟨(R Z2695 u120 120),(R Z7426 u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4528,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z971 91),(R (R Z6467 u44 44) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2134,Z7051,Z2134,Z2134⟩,⟨(R Z3077 u44 44),(R (R Z7713 u44 44) u108 108),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R Z404 u104 104),(R (R Z4811 u8 8) u86 86),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u27 Z1362 27),Z6713,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2371,Z7173,Z2371,Z2371⟩,⟨(R u56 Z3282 56),(R (R Z7818 u44 44) u108 108),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z612,Z5376,Z612,Z612⟩,⟨(R Z1552 u86 86),Z6829,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u118 (R u82 Z2580 82) 118),Z7296,(R u118 (R u82 Z2580 82) 118),(R u118 (R u82 Z2580 82) 118)⟩,Z3512⟩,⟨⟨Z733,Z6009,Z733,Z733⟩,⟨Z1825,Z6931,Z1825,Z1825⟩,⟨(R u56 Z2808 56),Z7451,(R u56 Z2808 56),(R u56 Z2808 56)⟩,Z3835⟩⟩,⟨⟨⟨Z176,Z4624,Z176,Z176⟩,⟨(R u82 Z1026 82),Z6517,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z2181,Z7076,Z2181,Z2181⟩,⟨Z3174,(R Z7743 u104 104),Z3174,Z3174⟩⟩,⟨⟨Z478,(R Z4876 u8 8),Z478,Z478⟩,⟨(R u27 Z1397 27),Z6732,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2414,Z7200,Z2414,Z2414⟩,⟨(R Z3316 u120 120),Z7844,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z672,Z5608,Z672,Z672⟩,⟨Z1648,Z6854,Z1648,Z1648⟩,⟨Z2639,Z7351,Z2639,Z2639⟩,Z3635⟩,⟨⟨(R Z775 u95 95),Z6104,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u37 Z1881 37),Z6982,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2915 57),Z7475,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4048 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z815,Z6252,Z815,Z815⟩,⟨(R u37 Z1969 37),(R Z7010 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2950 57),Z7655,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4753 u8 8) u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u87 (R u85 Z1190 85) 87),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u87 (R u85 Z1190 85) 87),(R u87 (R u85 Z1190 85) 87)⟩,⟨(R u101 Z2304 101),(R (R Z7130 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3233,(R Z7770 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u27 Z518 27),Z5083,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u93 (R u85 Z1482 85) 93),Z6759,(R u93 (R u85 Z1482 85) 93),(R u93 (R u85 Z1482 85) 93)⟩,⟨Z2455,Z7252,Z2455,Z2455⟩,Z3380⟩,⟨⟨Z698,Z5780,Z698,Z698⟩,⟨Z1736,Z6880,Z1736,Z1736⟩,⟨(R u56 Z2665 56),(R (R Z7382 u44 44) u108 108),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3719⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4276,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z923 82),Z6328,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7033,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7680,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z380,(R Z4783 u8 8),Z380,Z380⟩,⟨Z1307,Z6656,Z1307,Z1307⟩,⟨Z2348,(R (R Z7153 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3268,(R (R (R Z7798 u44 44) u104 104) u108 108),Z3268,Z3268⟩⟩,⟨⟨Z579,Z5165,Z579,Z579⟩,⟨(R Z1523 u29 29),Z6787,(R Z1523 u29 29),(R Z1523 u29 29)⟩,⟨(R u121 Z2516 121),(R (R Z7276 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3443⟩,⟨⟨Z714,Z5965,Z714,Z714⟩,⟨Z1808,Z6913,Z1808,Z1808⟩,⟨(R u37 Z2712 37),Z7430,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4548,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z989,Z6477,Z989,Z989⟩,⟨Z2150,Z7057,Z2150,Z2150⟩,⟨(R Z3101 u108 108),Z7719,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z429,(R Z4849 u8 8),Z429,Z429⟩,⟨(R u27 Z1371 27),Z6719,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2378,(R Z7180 u104 104),Z2378,Z2378⟩,⟨Z3294,(R (R Z7823 u44 44) u108 108),Z3294,Z3294⟩⟩,⟨⟨(R Z616 u108 108),Z5409,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1620,Z6837,Z1620,Z1620⟩,⟨(R u118 (R u82 Z2585 82) 118),Z7333,(R u118 (R u82 Z2585 82) 118),(R u118 (R u82 Z2585 82) 118)⟩,Z3568⟩,⟨⟨Z751,Z6028,Z751,Z751⟩,⟨Z1834,Z6940,Z1834,Z1834⟩,⟨(R (R Z2853 u117 117) u120 120),Z7456,(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩,Z3859⟩⟩,⟨⟨⟨Z185,Z4672,Z185,Z185⟩,⟨(R u82 Z1030 82),Z6536,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2207,Z7081,Z2207,Z2207⟩,⟨Z3187,(R (R Z7748 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z484,(R Z4887 u8 8),Z484,Z484⟩,⟨(R u27 Z1401 27),Z6738,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2429,(R Z7230 u104 104),Z2429,Z2429⟩,Z3322⟩,⟨⟨Z676,Z5636,Z676,Z676⟩,⟨Z1652,(R Z6859 u104 104),Z1652,Z1652⟩,⟨Z2645,Z7357,Z2645,Z2645⟩,Z3644⟩,⟨⟨Z781,Z6132,Z781,Z781⟩,⟨(R u101 Z1891 101),Z6988,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2926 57),Z7482,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z3976 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4096,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z819,(R (R Z6268 u44 44) u108 108),Z819,Z819⟩,⟨(R u37 Z1973 37),(R (R Z7016 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2955 57),(R Z7661 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),(R Z4759 u8 8),(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨Z1212,(R Z6612 u104 104),Z1212,Z1212⟩,⟨(R u101 Z2313 101),Z7135,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3240,(R (R Z7776 u44 44) u108 108),Z3240,Z3240⟩⟩,⟨⟨(R u91 Z544 91),(R Z5101 u86 86),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1500,Z6768,Z1500,Z1500⟩,⟨Z2465,(R Z7257 u104 104),Z2465,Z2465⟩,Z3386⟩,⟨⟨Z702,Z5851,Z702,Z702⟩,⟨Z1759,(R Z6893 u104 104),Z1759,Z1759⟩,⟨Z2681,Z7387,Z2681,Z2681⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4308,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u82 (R Z930 u81 81) 82) u86 86),Z6348,(R (R u82 (R Z930 u81 81) 82) u86 86),(R (R u82 (R Z930 u81 81) 82) u86 86)⟩,⟨(R u121 Z2096 121),Z7041,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7693,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z387,(R Z4793 u8 8),Z387,Z387⟩,⟨(R Z1331 u18 18),Z6669,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R Z2354 u38 38),Z7158,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u56 Z3272 56),(R Z7804 u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R Z590 u44 44),Z5184,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u93 Z1530 93),Z6792,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2564 u18 18) u54 54),Z7281,(R (R Z2564 u18 18) u54 54),(R (R Z2564 u18 18) u54 54)⟩,Z3469⟩,⟨⟨Z719,Z5985,Z719,Z719⟩,⟨Z1814,Z6921,Z1814,Z1814⟩,⟨(R (R u118 (R Z2800 u117 117) 118) u120 120),Z7438,(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩,Z3786⟩⟩,⟨⟨⟨Z161,Z4564,Z161,Z161⟩,⟨(R Z1013 u18 18),Z6500,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z2163,Z7063,Z2163,Z2163⟩,⟨(R u57 Z3110 57),(R (R Z7734 u44 44) u108 108),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4858 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1382 91),(R Z6723 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,Z7187,Z2382,Z2382⟩,⟨Z3302,(R (R Z7829 u44 44) u108 108),Z3302,Z3302⟩⟩,⟨⟨Z640,(R Z5457 u86 86),Z640,Z640⟩,⟨Z1628,Z6842,Z1628,Z1628⟩,⟨Z2597,Z7337,Z2597,Z2597⟩,Z3603⟩,⟨⟨Z757,Z6068,Z757,Z757⟩,⟨Z1854,Z6945,Z1854,Z1854⟩,⟨(R u56 Z2867 56),(R Z7462 u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩,Z3864⟩⟩,⟨⟨⟨Z189,Z4700,Z189,Z189⟩,⟨Z1034,Z6556,Z1034,Z1034⟩,⟨(R Z2217 u108 108),Z7112,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u118 Z3195 118),(R (R Z7753 u44 44) u108 108),(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨Z495,(R Z4902 u8 8),Z495,Z495⟩,⟨(R u91 Z1421 91),Z6743,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2433,Z7234,Z2433,Z2433⟩,Z3340⟩,⟨⟨Z680,Z5736,Z680,Z680⟩,⟨(R Z1656 u95 95),(R (R Z6864 u44 44) u108 108),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2649,(R Z7362 u104 104),Z2649,Z2649⟩,Z3663⟩,⟨⟨(R Z799 u8 8),Z6156,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R Z6994 u44 44) u108 108),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨(R u121 Z2930 121),Z7634,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z3992 u8 8) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4016 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z808,Z6196,Z808,Z808⟩,⟨(R u101 Z1940 101),Z7000,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2937 121),Z7646,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4732,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u87 (R u85 Z1177 85) 87),(R (R Z6576 u44 44) u108 108),(R u87 (R u85 Z1177 85) 87),(R u87 (R u85 Z1177 85) 87)⟩,⟨Z2276,Z7119,Z2276,Z2276⟩,⟨(R u118 Z3201 118),Z7759,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z506,(R Z5058 u86 86),Z506,Z506⟩,⟨(R u91 Z1426 91),Z6749,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2439,Z7242,Z2439,Z2439⟩,Z3353⟩,⟨⟨Z685,Z5754,Z685,Z685⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6870,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2656,(R Z7372 u104 104),Z2656,Z2656⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4188,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z824,Z6304,Z824,Z824⟩,⟨(R u101 Z1998 101),Z7022,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2977 121),(R (R Z7668 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4765 u8 8),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 Z1233 87),(R (R Z6632 u44 44) u108 108),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2325,Z7144,Z2325,Z2325⟩,⟨(R Z3260 u95 95),Z7783,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u91 Z555 91),Z5141,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1515,Z6774,Z1515,Z1515⟩,⟨(R Z2485 u104 104),(R Z7266 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3420⟩,⟨⟨Z707,(R Z5922 u104 104),Z707,Z707⟩,⟨Z1773,Z6901,Z1773,Z1773⟩,⟨Z2689,Z7397,Z2689,Z2689⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4516,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z938 27),(R Z6461 u104 104),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z2112,Z7047,Z2112,Z2112⟩,⟨Z3074,Z7703,Z3074,Z3074⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4806 u8 8) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u82 Z1351 82),Z6696,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2367,Z7168,Z2367,Z2367⟩,⟨(R u56 Z3279 56),(R Z7813 u104 104),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z603,Z5297,Z603,Z603⟩,⟨Z1539,Z6823,Z1539,Z1539⟩,⟨(R u82 Z2577 82),Z7288,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3508⟩,⟨⟨Z724,(R (R Z6004 u44 44) u108 108),Z724,Z724⟩,⟨Z1821,Z6926,Z1821,Z1821⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u120 120),Z7447,(R (R u118 (R Z2805 u86 86) 118) u120 120),(R (R u118 (R Z2805 u86 86) 118) u120 120)⟩,Z3828⟩⟩,⟨⟨⟨Z173,Z4588,Z173,Z173⟩,⟨Z1021,Z6509,Z1021,Z1021⟩,⟨Z2168,Z7072,Z2168,Z2168⟩,⟨(R u121 (R u93 Z3144 93) 121),Z7740,(R u121 (R u93 Z3144 93) 121),(R u121 (R u93 Z3144 93) 121)⟩⟩,⟨⟨Z463,(R Z4865 u8 8),Z463,Z463⟩,⟨Z1394,Z6729,Z1394,Z1394⟩,⟨Z2403,Z7196,Z2403,Z2403⟩,⟨(R Z3312 u120 120),Z7838,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u93 Z660 93),(R Z5507 u86 86),(R u93 Z660 93),(R u93 Z660 93)⟩,⟨Z1645,(R (R Z6849 u44 44) u108 108),Z1645,Z1645⟩,⟨Z2626,(R (R Z7346 u44 44) u108 108),Z2626,Z2626⟩,Z3620⟩,⟨⟨(R Z771 u95 95),Z6085,(R Z771 u95 95),(R Z771 u95 95)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6976,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u56 Z2878 56),(R (R Z7470 u44 44) u108 108),(R u56 Z2878 56),(R u56 Z2878 56)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4028 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z812,Z6233,Z812,Z812⟩,⟨(R u37 Z1960 37),Z7005,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2947 57),(R Z7652 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4741 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u87 Z1184 87),Z6584,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u37 Z2285 37),Z7124,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3207,Z7765,Z3207,Z3207⟩⟩,⟨⟨Z510,Z5072,Z510,Z510⟩,⟨(R u91 Z1430 91),(R Z6756 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2449,(R Z7249 u104 104),Z2449,Z2449⟩,Z3375⟩,⟨⟨Z689,Z5772,Z689,Z689⟩,⟨Z1726,Z6876,Z1726,Z1726⟩,⟨Z2661,(R (R Z7377 u44 44) u108 108),Z2661,Z2661⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4228,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z828,(R Z6317 u104 104),Z828,Z828⟩,⟨(R u56 Z2017 56),Z7027,(R u56 Z2017 56),(R u56 Z2017 56)⟩,⟨(R u121 Z2981 121),Z7673,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z335,(R Z4776 u8 8),Z335,Z335⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6640 u44 44) u108 108),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2336,(R Z7150 u104 104),Z2336,Z2336⟩,⟨Z3265,Z7790,Z3265,Z3265⟩⟩,⟨⟨Z565,Z5151,Z565,Z565⟩,⟨Z1519,Z6781,Z1519,Z1519⟩,⟨(R u57 Z2493 57),(R (R Z7272 u44 44) u108 108),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3437⟩,⟨⟨Z711,Z5959,Z711,Z711⟩,⟨Z1789,(R Z6909 u104 104),Z1789,Z1789⟩,⟨(R Z2696 u120 120),(R (R Z7427 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4532,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 (R u87 Z979 87) 91),Z6469,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z2135,Z7052,Z2135,Z2135⟩,⟨Z3096,(R (R Z7714 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R Z405 u104 104),(R Z4828 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u27 Z1367 27),Z6714,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2374,Z7176,Z2374,Z2374⟩,⟨(R u56 Z3284 56),(R (R Z7819 u44 44) u108 108),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R Z613 u108 108),Z5377,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1560 27),(R (R Z6832 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u82 Z2582 82),(R (R Z7300 u44 44) u108 108),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3514⟩,⟨⟨Z739,Z6013,Z739,Z739⟩,⟨Z1828,Z6935,Z1828,Z1828⟩,⟨(R u56 Z2811 56),Z7452,(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3839⟩⟩,⟨⟨⟨Z177,Z4648,Z177,Z177⟩,⟨(R u82 Z1027 82),Z6520,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z2188,Z7077,Z2188,Z2188⟩,⟨Z3177,(R Z7744 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z480,(R Z4882 u8 8),Z480,Z480⟩,⟨(R u27 Z1398 27),Z6733,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2417,Z7201,Z2417,Z2417⟩,⟨Z3317,Z7845,Z3317,Z3317⟩⟩,⟨⟨Z673,Z5610,Z673,Z673⟩,⟨Z1649,Z6855,Z1649,Z1649⟩,⟨Z2641,(R Z7354 u104 104),Z2641,Z2641⟩,Z3637⟩,⟨⟨(R Z776 u95 95),Z6112,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6983,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2916 57),Z7477,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4052,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z816,Z6257,Z816,Z816⟩,⟨(R u37 Z1970 37),(R Z7012 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2951 57),Z7656,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R Z4755 u8 8),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R u87 Z1193 87),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u101 Z2307 101),Z7131,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3234,(R Z7772 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u27 Z522 27),Z5085,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u93 Z1483 93),Z6760,(R u93 Z1483 93),(R u93 Z1483 93)⟩,⟨(R Z2458 u44 44),Z7253,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3382⟩,⟨⟨Z699,Z5799,Z699,Z699⟩,⟨(R Z1737 u38 38),Z6883,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 Z2666 56),Z7383,(R u56 Z2666 56),(R u56 Z2666 56)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4292,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z924 82),Z6332,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u57 Z2067 57),Z7036,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7683,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z381,(R (R Z4784 u8 8) u86 86),Z381,Z381⟩,⟨Z1319,Z6657,Z1319,Z1319⟩,⟨(R Z2350 u38 38),(R (R Z7154 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u56 Z3269 56),(R (R (R Z7799 u44 44) u104 104) u108 108),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z582,Z5171,Z582,Z582⟩,⟨(R Z1524 u29 29),Z6788,(R Z1524 u29 29),(R Z1524 u29 29)⟩,⟨(R (R Z2537 u81 81) u117 117),(R (R Z7277 u44 44) u108 108),(R (R Z2537 u81 81) u117 117),(R (R Z2537 u81 81) u117 117)⟩,Z3446⟩,⟨⟨Z715,Z5968,Z715,Z715⟩,⟨Z1811,Z6916,Z1811,Z1811⟩,⟨(R u37 Z2714 37),Z7432,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4552,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z995,Z6480,Z995,Z995⟩,⟨Z2152,Z7058,Z2152,Z2152⟩,⟨(R Z3102 u108 108),Z7721,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4852 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1374 27),Z6720,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2379,(R (R Z7181 u44 44) u108 108),Z2379,Z2379⟩,⟨Z3296,(R (R Z7825 u44 44) u108 108),Z3296,Z3296⟩⟩,⟨⟨(R Z617 u108 108),(R Z5432 u86 86),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1621,Z6839,Z1621,Z1621⟩,⟨(R u118 (R u82 Z2586 82) 118),Z7334,(R u118 (R u82 Z2586 82) 118),(R u118 (R u82 Z2586 82) 118)⟩,Z3570⟩,⟨⟨Z752,Z6044,Z752,Z752⟩,⟨Z1837,Z6941,Z1837,Z1837⟩,⟨(R u56 Z2864 56),Z7457,(R u56 Z2864 56),(R u56 Z2864 56)⟩,Z3860⟩⟩,⟨⟨⟨Z186,Z4676,Z186,Z186⟩,⟨(R u82 Z1031 82),(R (R Z6544 u44 44) u108 108),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2209,Z7108,Z2209,Z2209⟩,⟨(R u118 Z3192 118),(R (R Z7749 u44 44) u108 108),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z485,(R Z4888 u8 8),Z485,Z485⟩,⟨(R u27 Z1402 27),Z6739,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2430,(R (R Z7231 u44 44) u108 108),Z2430,Z2430⟩,Z3327⟩,⟨⟨Z677,Z5708,Z677,Z677⟩,⟨(R Z1653 u95 95),(R Z6861 u104 104),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2646,Z7358,Z2646,Z2646⟩,Z3645⟩,⟨⟨Z783,(R (R Z6141 u44 44) u108 108),Z783,Z783⟩,⟨(R u101 Z1894 101),Z6990,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2927 57),Z7484,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z3980 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4148,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z820,Z6269,Z820,Z820⟩,⟨(R u37 Z1974 37),(R (R Z7017 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2973 121),(R Z7662 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R Z4760 u8 8),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R u56 Z1214 56),(R Z6616 u104 104),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u101 Z2316 101),Z7136,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3245,(R (R Z7777 u44 44) u108 108),Z3245,Z3245⟩⟩,⟨⟨(R u91 Z546 91),Z5117,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1511,Z6769,Z1511,Z1511⟩,⟨Z2471,(R (R Z7258 u44 44) u108 108),Z2471,Z2471⟩,Z3390⟩,⟨⟨Z703,Z5872,Z703,Z703⟩,⟨Z1760,(R (R Z6894 u44 44) u108 108),Z1760,Z1760⟩,⟨Z2682,Z7390,Z2682,Z2682⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4328 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u86 86),Z6449,(R (R u82 (R Z931 u81 81) 82) u86 86),(R (R u82 (R Z931 u81 81) 82) u86 86)⟩,⟨(R u121 Z2100 121),Z7042,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7695,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z390,(R Z4796 u8 8),Z390,Z390⟩,⟨(R u82 Z1344 82),Z6672,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R Z2355 u38 38),Z7159,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u56 Z3273 56),(R Z7806 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z592,Z5190,Z592,Z592⟩,⟨(R u93 Z1532 93),Z6819,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2567 u18 18) u54 54),Z7282,(R (R Z2567 u18 18) u54 54),(R (R Z2567 u18 18) u54 54)⟩,Z3470⟩,⟨⟨Z720,Z5992,Z720,Z720⟩,⟨Z1815,Z6922,Z1815,Z1815⟩,⟨(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120),Z7440,(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120),(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120)⟩,Z3787⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4568,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1014,(R Z6501 u104 104),Z1014,Z1014⟩,⟨(R Z2164 u108 108),Z7064,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z3132 121),Z7735,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4859 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1390 91),(R (R Z6724 u44 44) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2388,Z7190,Z2388,Z2388⟩,⟨Z3303,(R (R Z7832 u44 44) u108 108),Z3303,Z3303⟩⟩,⟨⟨(R Z642 u29 29),(R Z5462 u86 86),(R Z642 u29 29),(R Z642 u29 29)⟩,⟨Z1629,Z6843,Z1629,Z1629⟩,⟨Z2600,Z7338,Z2600,Z2600⟩,Z3613⟩,⟨⟨Z759,(R (R Z6073 u44 44) u108 108),Z759,Z759⟩,⟨Z1860,Z6972,Z1860,Z1860⟩,⟨(R u56 Z2868 56),(R Z7464 u104 104),(R u56 Z2868 56),(R u56 Z2868 56)⟩,Z3866⟩⟩,⟨⟨⟨Z190,Z4704,Z190,Z190⟩,⟨Z1035,Z6564,Z1035,Z1035⟩,⟨(R Z2219 u108 108),Z7113,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3196,Z7754,Z3196,Z3196⟩⟩,⟨⟨Z497,Z4911,Z497,Z497⟩,⟨(R u91 Z1422 91),Z6744,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2434,Z7236,Z2434,Z2434⟩,Z3343⟩,⟨⟨Z681,Z5737,Z681,Z681⟩,⟨(R Z1657 u95 95),(R (R Z6865 u44 44) u108 108),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2651,(R (R Z7363 u44 44) u108 108),Z2651,Z2651⟩,Z3665⟩,⟨⟨(R Z801 u8 8),Z6168,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1936 101),Z6995,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2931 121),(R (R Z7636 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4000 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30307 ok30307)
