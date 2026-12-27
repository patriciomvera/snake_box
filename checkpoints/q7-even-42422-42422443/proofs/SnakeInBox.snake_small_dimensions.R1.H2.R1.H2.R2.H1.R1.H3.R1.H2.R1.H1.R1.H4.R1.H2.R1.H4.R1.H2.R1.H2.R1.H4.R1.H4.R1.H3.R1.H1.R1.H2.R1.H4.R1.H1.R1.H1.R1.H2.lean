import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s32444 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139105067180221) (lf 8191147080333092323342) (lf 57349)) (node (lf 106113677910173) (lf 1134990678310223896) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362543129) (lf 9298167903037351002136) (lf 4362543129) (lf 4362543129)) (node (lf 140202699579551) (lf 12013879338) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1269899) (lf 3547567) (lf 936838888621211684) (lf 1269899)) (node (lf 1368103) (lf 1116988374428614702) (lf 1368103) (lf 1368103)) (node (lf 103916399599773) (lf 9298167905236374257692) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443547813) (lf 1044933531652653104) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136283269) (lf 3375413) (lf 117110136283269) (lf 117110136283269)) (node (lf 59927477723179) (lf 756688309945958424) (lf 59927477723179) (lf 59927477723179)) (node (lf 141300197728433) (lf 9298113868637915480104) (lf 141300197728433) (lf 141300197728433)) (node (lf 1135037413930598572) (lf 81373390077966) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 51129505521685) (lf 3244399) (lf 51129505521685) (lf 51129505521685)) (node (lf 11879702697) (lf 963872584503050298) (lf 11879702697) (lf 11879702697)) (node (lf 14698569875) (lf 9150611976940543574062) (lf 14698569875) (lf 14698569875)) (node (lf 8121131109) (lf 96768432144426) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1335443) (lf 141304358985951) (lf 7674584206371291693076) (lf 1335443)) (node (lf 123708011454609) (lf 1144000076588236828) (lf 123708011454609) (lf 123708011454609)) (node (lf 1531963) (lf 7822176177757792567324) (lf 1531963) (lf 1531963)) (node (lf 53332555735073) (lf 16577790056) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 88520417992841) (lf 3227925) (lf 9445624775231123537968) (lf 88520417992841)) (node (lf 26940786663433) (lf 963872584167505978) (lf 26940786663433) (lf 26940786663433)) (node (lf 9298023808194401632412) (lf 8264952079822667284510) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870068535266164902) (lf 1153057309192093790) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671546503) (lf 3408193) (lf 10671546503) (lf 10671546503)) (node (lf 1062946280693907620) (lf 1116978479159509020) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1630279) (lf 8264925065921484406828) (lf 1630279) (lf 1630279)) (node (lf 17248936173) (lf 87970862596116) (lf 17248936173) (lf 17248936173))) (node (node (lf 52229017165851) (lf 3219847) (lf 52229017165851) (lf 52229017165851)) (node (lf 417811) (lf 1008923973939626070) (lf 417811) (lf 417811)) (node (lf 14967038151) (lf 9150593969139103825978) (lf 14967038151) (lf 14967038151)) (node (lf 16443547829) (lf 129754184122416) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2617368583) (lf 70927023611969) (lf 9445498662346929029146) (lf 2617368583)) (node (lf 8338730055520019054755) (lf 774711504212951080) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9224227824150620029098) (lf 9297933718055750565916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1594330349893869602) (lf 1152999578523328526) (lf 1594330349893869602) (lf 1594330349893869602))) (node (node (lf 1543675923) (lf 3440927) (lf 1153043558988234844) (lf 1543675923)) (node (lf 128104984289445) (lf 117657073008712) (lf 128104984289445) (lf 128104984289445)) (node (lf 12953575583) (lf 7084324435803647606824) (lf 12953575583) (lf 12953575583)) (node (lf 13282196222757233557544) (lf 114358336749576) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 88520954912905) (lf 3342673) (lf 88520954912905) (lf 88520954912905)) (node (lf 97318524510375) (lf 864783497096069160) (lf 97318524510375) (lf 97318524510375)) (node (lf 1477237857751474184) (lf 7822284272944942678060) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 17248690353) (lf 96767358402586) (lf 17248690353) (lf 17248690353))) (node (node (lf 105014166282383) (lf 85771571781660) (lf 105014166282383) (lf 105014166282383)) (node (lf 134702859460757) (lf 7822122132363240767512) (lf 134702859460757) (lf 134702859460757)) (node (lf 1117015867253227672) (lf 1117015860944044104) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17249018101) (lf 130855172161606) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 9740205152082650513412) (lf 17249050817) (lf 9445525687243228184608) (lf 9740205152082650513412)) (node (lf 125905424130211) (lf 837764098019508268) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738221977629) (lf 8412580074508629049372) (lf 35738221977629) (lf 35738221977629)) (node (lf 13134604257418583777316) (lf 1062947929356861476) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 46732801155093) (lf 3522857) (lf 46732801155093) (lf 46732801155093)) (node (lf 1342104577880973346) (lf 1026943869671735392) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 70922862534705) (lf 9297969753449839362088) (lf 70922862534705) (lf 70922862534705)) (node (lf 16040943843) (lf 693629115579973640) (lf 16040943843) (lf 16040943843))) (node (node (lf 120409073885339) (lf 3514795) (lf 120409073885339) (lf 120409073885339)) (node (lf 8781505959783715651726) (lf 1116987275252531244) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040714439) (lf 9150593961442522431532) (lf 16040714439) (lf 16040714439)) (node (lf 2056437) (lf 122056528871456) (lf 2056437) (lf 2056437))) (node (node (lf 35736342749213) (lf 139647641542782) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564851) (lf 9150341748868272947224) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441811996) (lf 12013600776) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114816731) (lf 140752387571806) (lf 17114816731) (lf 17114816731))))) (node (node (node (node (lf 286727) (lf 1153060609606975724) (lf 9445624756539425865742) (lf 286727)) (node (lf 123705863954585) (lf 774704907143184412) (lf 123705863954585) (lf 123705863954585)) (node (lf 8120639513) (lf 6198817663272125448220) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161194654) (lf 12617932860) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 148436083138566) (lf 3227913) (lf 8191147095726255112234) (lf 148436083138566)) (node (lf 88859811084653856798556166) (lf 864790093830291508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115557138589) (lf 9298275991627431346204) (lf 106115557138589) (lf 106115557138589)) (node (lf 61029942616135) (lf 936857586157355078) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7822230220957683957892) (lf 3359031) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 59927477723173) (lf 756690508969213980) (lf 59927477723173) (lf 59927477723173)) (node (lf 7121298999747529801888) (lf 9371954888128416448552) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 201218077802542) (lf 93468018163726) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 10478164998020239958036) (lf 3342703) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 11879686313) (lf 105562780532800) (lf 11879686313) (lf 11879686313)) (node (lf 1745107) (lf 7084387492795500675124) (lf 1745107) (lf 1745107)) (node (lf 8389566549) (lf 11409260586) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 2483101701) (lf 140203773386943) (lf 792714904452071444) (lf 2483101701)) (node (lf 8265006124671624773776) (lf 810734803673841694) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 94905178124558541550665754) (lf 8486258964412544385052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101321425) (lf 16577839214) (lf 15101321425) (lf 15101321425))) (node (node (lf 114909770817679) (lf 3473689) (lf 8781695110963702595632) (lf 114909770817679)) (node (lf 57727112224777) (lf 1116994971498381370) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362592315) (lf 8265006123018195828766) (lf 4362592315) (lf 4362592315)) (node (lf 57731273498697) (lf 1071986465699643500) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1253401) (lf 3547567) (lf 1253401) (lf 1253401)) (node (lf 26941189349415) (lf 774706006990356510) (lf 26941189349415) (lf 26941189349415)) (node (lf 1468229559387742214) (lf 9371729710346070769708) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16040927441) (lf 103364025614356) (lf 16040927441) (lf 16040927441))) (node (node (lf 52228882915351) (lf 3416479) (lf 52228882915351) (lf 52228882915351)) (node (lf 1466515) (lf 1026943870007279712) (lf 1466515) (lf 1466515)) (node (lf 15101255893) (lf 1144019866924679232) (lf 15101255893) (lf 15101255893)) (node (lf 974951) (lf 114361826410556) (lf 974951) (lf 974951)))) (node (node (node (lf 11208302727) (lf 70926620958785) (lf 8560081968405024210970) (lf 11208302727)) (node (lf 29140078370853) (lf 864783496760524840) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548349) (lf 7084360458003596869660) (lf 1548349) (lf 1548349)) (node (lf 15772475619) (lf 1112511164086730778) (lf 15772475619) (lf 15772475619))) (node (node (lf 10403094675) (lf 3211553) (lf 10403094675) (lf 10403094675)) (node (lf 101716705222793) (lf 136348770959432) (lf 101716705222793) (lf 101716705222793)) (node (lf 17114325179) (lf 8412490009113151242280) (lf 17114325179) (lf 17114325179)) (node (lf 16712016103) (lf 129751499767816) (lf 16712016103) (lf 16712016103))) (node (node (lf 10805780617) (lf 3424599) (lf 10805780617) (lf 10805780617)) (node (lf 105015240155279) (lf 1008898685172187176) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925339) (lf 9371810775139363586092) (lf 1925339) (lf 1925339)) (node (lf 1153052362329948336) (lf 122056126218266) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 105014032031887) (lf 95667176431662) (lf 105014032031887) (lf 105014032031887)) (node (lf 9002839869819446395028) (lf 6641539518842936737816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070931) (lf 1117018059967332424) (lf 14967070931) (lf 14967070931)) (node (lf 16712016057) (lf 127557308317776) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 84122371432583) (lf 9482770506747171569856) (lf 8560226086891635212320) (lf 84122371432583)) (node (lf 125905692598437) (lf 1026915282369413164) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723839311901) (lf 9371810766343270563868) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676963) (lf 846775147645337642) (lf 15906676963) (lf 15906676963))) (node (node (lf 83418980840614172431630340) (lf 3309867) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 129205167055019) (lf 1144037459983581280) (lf 129205167055019) (lf 129205167055019)) (node (lf 96718788228421268288241696) (lf 864783492264230952) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250155) (lf 738665111853760520) (lf 16846250155) (lf 16846250155))) (node (node (lf 8043492070650799079562) (lf 3424613) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 26941189365801) (lf 837765197866680366) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714383) (lf 9372062976718496792620) (lf 16040714383) (lf 16040714383)) (node (lf 2056439) (lf 140748226822176) (lf 2056439) (lf 2056439))) (node (node (lf 53330676293663) (lf 774702708119928856) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564823) (lf 7895981166252251250712) (lf 1564823) (lf 1564823)) (node (lf 69825498701855) (lf 1044933528968298504) (lf 69825498701855) (lf 69825498701855)) (node (lf 9372081034554964132026) (lf 130857722298476) (lf 9372081034554964132026) (lf 9372081034554964132026))))) (node (node (node (node (lf 1138821) (lf 1139548161054703804) (lf 8781695092272004923406) (lf 1138821)) (node (lf 88521223381137) (lf 864776899690758172) (lf 88521223381137) (lf 88521223381137)) (node (lf 16711622837) (lf 8486213928416270598172) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 13960110160) (lf 1843297) (lf 1843297))) (node (node (lf 96216999387271) (lf 3162383) (lf 9445624771932588654634) (lf 96216999387271)) (node (lf 15503532199) (lf 1008905281906409524) (lf 15503532199) (lf 15503532199)) (node (lf 139101174472861) (lf 756691603649003550) (lf 139101174472861) (lf 139101174472861)) (node (lf 128108608643271) (lf 1153030368271532102) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5838659603) (lf 3359035) (lf 5838659603) (lf 5838659603)) (node (lf 103915460059301) (lf 837755302262030364) (lf 103915460059301) (lf 103915460059301)) (node (lf 9445602264933327044768) (lf 9371972902526925963304) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16040943791) (lf 114358739402766) (lf 16040943791) (lf 16040943791))) (node (node (lf 103914654638229) (lf 3375481) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953460905) (lf 1144019868133081152) (lf 12953460905) (lf 12953460905)) (node (lf 16443416725) (lf 9298023803242437673012) (lf 16443416725) (lf 16443416725)) (node (lf 16980582645) (lf 130853293113386) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1122437) (lf 9445881518900173848766) (lf 846758099980615700) (lf 1122437)) (node (lf 2617548835) (lf 954849991749959710) (lf 2617548835) (lf 2617548835)) (node (lf 138001528627387) (lf 6641602571436743295004) (lf 138001528627387) (lf 138001528627387)) (node (lf 123710025113761) (lf 806234502782550030) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 114910844559497) (lf 3244315) (lf 8560289158177139441734) (lf 114910844559497)) (node (lf 89464347790445215167578120) (lf 954868683447631936) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 4228341807) (lf 1144001175227007006) (lf 4228341807) (lf 4228341807)) (node (lf 57731273269289) (lf 81372987424776) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10330320810210796666888) (lf 3293511) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 61026184060967) (lf 1008893187614048286) (lf 61026184060967) (lf 61026184060967)) (node (lf 126458200121478) (lf 8264952087519248678956) (lf 126458200121478) (lf 126458200121478)) (node (lf 15906709713) (lf 122055723565076) (lf 15906709713) (lf 15906709713))) (node (node (lf 86441664234464075638292494) (lf 3408255) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 93089501971846011145191444) (lf 1144037460319125600) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101255833) (lf 9371954901322555981888) (lf 15101255833) (lf 15101255833)) (node (lf 2023655) (lf 129754989428796) (lf 2023655) (lf 2023655)))) (node (node (node (lf 13355835527) (lf 17249067261) (lf 6493992592248802672672) (lf 13355835527)) (node (lf 55528894341157) (lf 1008898684836642856) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723839311931) (lf 9297969746852769595420) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 891811143248035872) (lf 1876069) (lf 1876069))) (node (node (lf 7748434236364146507923) (lf 3195173) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8560081976655523119240) (lf 1117009265149542484) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9371810785588751483038) (lf 9371720700947792756776) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15638241449) (lf 8190993954647226564616) (lf 15638241449) (lf 15638241449))) (node (node (lf 1269787) (lf 3211615) (lf 1269787) (lf 1269787)) (node (lf 105015105904783) (lf 1134999474738790440) (lf 105015105904783) (lf 105015105904783)) (node (lf 761937) (lf 1035922479140896812) (lf 761937) (lf 761937)) (node (lf 958563) (lf 140747824168986) (lf 958563) (lf 958563))) (node (node (lf 7010483411371519295630) (lf 9664815176) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 516119) (lf 9150296712871999160344) (lf 516119) (lf 516119)) (node (lf 16846119067) (lf 1144050653250650184) (lf 16846119067) (lf 16846119067)) (node (lf 8389615675) (lf 14898937948) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 92919001391241) (lf 3227907) (lf 9445732852826087604256) (lf 92919001391241)) (node (lf 125906229502117) (lf 1144008872681259052) (lf 125906229502117) (lf 125906229502117)) (node (lf 95509714830349899516968988) (lf 1116978477548503068) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15906709733) (lf 1044933531249999914) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108257235091) (lf 3440943) (lf 117108257235091) (lf 117108257235091)) (node (lf 8633913990596238000266) (lf 1144039659006836836) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 106115691421873) (lf 9371810772940340330536) (lf 106115691421873) (lf 106115691421873)) (node (lf 1639378441399468076) (lf 8560136001704948105224) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1286173) (lf 3178857) (lf 1286173) (lf 1286173)) (node (lf 11215908654132681343016) (lf 1026916382216585262) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101206673) (lf 9150449847353957941294) (lf 15101206673) (lf 15101206673)) (node (lf 2056403) (lf 108862657576996) (lf 2056403) (lf 2056403))) (node (node (lf 53330676293657) (lf 864774700667502616) (lf 53330676293657) (lf 53330676293657)) (node (lf 2023575) (lf 9297933715856727310360) (lf 2023575) (lf 2023575)) (node (lf 1576329145255452702) (lf 12013649934) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 70926889492541) (lf 8559955861018387841038) (lf 70926889492541) (lf 70926889492541))))) (node (node (node (node (lf 1204359) (lf 70927023595583) (lf 6272586620770541846548) (lf 1204359)) (node (lf 123708011454621) (lf 1026906486276390940) (lf 123708011454621) (lf 123708011454621)) (node (lf 12416524441) (lf 6641584557038233780252) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329681) (lf 2023516) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 7600770206283894702214) (lf 3293455) (lf 9445804915917683802154) (lf 7600770206283894702214)) (node (lf 15503581351) (lf 1135006071473012788) (lf 15503581351) (lf 15503581351)) (node (lf 139100905906333) (lf 8264916051025648255006) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407143297191) (lf 1062963873282097232) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10268893319) (lf 3195197) (lf 10268893319) (lf 10268893319)) (node (lf 130304007577765) (lf 963856091828633628) (lf 130304007577765) (lf 130304007577765)) (node (lf 1736836) (lf 9372062974519473537064) (lf 1736836) (lf 1736836)) (node (lf 17114718383) (lf 129751902421006) (lf 17114718383) (lf 17114718383))) (node (node (lf 103364630364308) (lf 3473785) (lf 103364630364308) (lf 103364630364308)) (node (lf 1466419) (lf 136349106503752) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 8265006138411358617658) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549861) (lf 114361021104176) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1105927) (lf 70927023841377) (lf 6493974574551758274586) (lf 1105927)) (node (lf 11476967587) (lf 1035914785042776094) (lf 11476967587) (lf 11476967587)) (node (lf 105015911211163) (lf 8264916049926136627228) (lf 105015911211163) (lf 105015911211163)) (node (lf 17248821409) (lf 98415820898318) (lf 17248821409) (lf 17248821409))) (node (node (lf 936845489248256136) (lf 3391773) (lf 1071971067906195536) (lf 936845489248256136)) (node (lf 92919941079177) (lf 1035933476740448320) (lf 92919941079177) (lf 92919941079177)) (node (lf 8523341871) (lf 9298275992726942973982) (lf 8523341871) (lf 8523341871)) (node (lf 66527500509225) (lf 93467615510536) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10330428900450345582600) (lf 3490121) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 61026049810447) (lf 774711504548495400) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729259986953) (lf 9371756731943835041836) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906513073) (lf 140747421515796) (lf 15906513073) (lf 15906513073))) (node (node (lf 105014166282395) (lf 3277185) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916265447589) (lf 1144052853481914492) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711852185) (lf 1144030862041055304) (lf 16711852185) (lf 16711852185)) (node (lf 113643749955258445950943288) (lf 13288308806) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 22541666164743) (lf 17249067201) (lf 8781415878990712094752) (lf 22541666164743)) (node (lf 88255274414891845003001860) (lf 1134999474403246120) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 33539064438813) (lf 9297996768450533867548) (lf 33539064438813) (lf 33539064438813)) (node (lf 13134604257418583777378) (lf 1112518861070893088) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 29139004465171) (lf 3408169) (lf 29139004465171) (lf 29139004465171)) (node (lf 1400875) (lf 1035945571368353878) (lf 1400875) (lf 1400875)) (node (lf 35738221944865) (lf 9297942731852075089960) (lf 35738221944865) (lf 35738221944865)) (node (lf 16040960235) (lf 5682263782215928414216) (lf 16040960235) (lf 16040960235))) (node (node (lf 1270046982769180699) (lf 3342687) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 131404458745999) (lf 837764098355052588) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966989007) (lf 9150539918246993887276) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 103364830920736) (lf 811091) (lf 811091))) (node (node (lf 8191210140627843072142) (lf 125353990381668) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564857) (lf 6862945483724127797272) (lf 1564857) (lf 1564857)) (node (lf 6510321693) (lf 9372063005305799114848) (lf 6510321693) (lf 6510321693)) (node (lf 16980599019) (lf 17180917852) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 756688309476966532) (lf 3416479) (lf 7674638258362913259556) (lf 756688309476966532)) (node (lf 8412490009117514285188) (lf 95666840338478) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139101174472891) (lf 9371909845535072895004) (lf 139101174472891) (lf 139101174472891)) (node (lf 15638241445) (lf 1153019922307088426) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516071190661) (lf 3244337) (lf 99516071190661) (lf 99516071190661)) (node (lf 33538393350187) (lf 1135043454868357240) (lf 33538393350187) (lf 33538393350187)) (node (lf 141300197744801) (lf 1116985074618269736) (lf 141300197744801) (lf 141300197744801)) (node (lf 16980484325) (lf 1044909887320719368) (lf 16980484325) (lf 16980484325))) (node (node (lf 33537051025429) (lf 3178861) (lf 33537051025429) (lf 33537051025429)) (node (lf 1369129474381414440) (lf 864790094165835828) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14698586323) (lf 1144009971320029230) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 127554355527716) (lf 1728691) (lf 1728691))) (node (node (lf 10625756967207516225560) (lf 1008889888743620632) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 3825639465) (lf 9298023787849274884120) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862815) (lf 12013797408) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658288700) (lf 6493992582353198022670) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))))) (node (node (node (node (node (lf 155653) (lf 141304224719037) (lf 8560081961807954444302) (lf 155653)) (node (lf 123705863954589) (lf 1143997877564981272) (lf 123705863954589) (lf 123705863954589)) (node (lf 8120705081) (lf 9371954879332323426328) (lf 8120705081) (lf 8120705081)) (node (lf 140202699514015) (lf 16577282090) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1400971) (lf 3383707) (lf 9445732855025110859812) (lf 1400971)) (node (lf 3154452519) (lf 1135002772938129454) (lf 3154452519) (lf 3154452519)) (node (lf 139100906021037) (lf 9371954881531346681884) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041039229092) (lf 1071955129416925232) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 6641530511650192507012) (lf 3391797) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33538393350181) (lf 783709907710230552) (lf 33538393350181) (lf 33538393350181)) (node (lf 141300197728417) (lf 8412724196293774934056) (lf 141300197728417) (lf 141300197728417)) (node (lf 1957999) (lf 84671925010446) (lf 1957999) (lf 1957999))) (node (node (lf 51131384602653) (lf 3260783) (lf 51131384602653) (lf 51131384602653)) (node (lf 106114751783057) (lf 1008908580776837178) (lf 106114751783057) (lf 106114751783057)) (node (lf 981902380739747986) (lf 9150620984139798331438) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8121131093) (lf 103365502009386) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 729663413244969092) (lf 141304358887647) (lf 738671708923527188) (lf 729663413244969092)) (node (lf 7084274890716363292816) (lf 756691608145297438) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 33539064422427) (lf 7895963154052764991516) (lf 33539064422427) (lf 33539064422427)) (node (lf 70925010313249) (lf 15839158380) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 97316511015049) (lf 3375385) (lf 8560226095687728234544) (lf 97316511015049)) (node (lf 57727112241161) (lf 1008908580441292858) (lf 57727112241161) (lf 57727112241161)) (node (lf 9298010295745849426076) (lf 9150395795362336374814) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076870067985174806694) (lf 1062977067421630568) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14429708439) (lf 3440961) (lf 14429708439) (lf 14429708439)) (node (lf 1062952877965025450) (lf 1134992877669023772) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 56630687899719) (lf 8486285994806401679404) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040960209) (lf 90169885884436) (lf 16040960209) (lf 16040960209))) (node (node (lf 52229017165847) (lf 3277179) (lf 52229017165847) (lf 52229017165847)) (node (lf 1482931) (lf 1117010364996714582) (lf 1482931) (lf 1482931)) (node (lf 14967038103) (lf 9298167921729048674362) (lf 14967038103) (lf 14967038103)) (node (lf 16443416757) (lf 130853695766576) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4764852231) (lf 70926889590881) (lf 6936768489915630878746) (lf 4764852231)) (node (lf 1351717) (lf 783718703467708456) (lf 1351717) (lf 1351717)) (node (lf 9224227824150620029082) (lf 9371720694350722990108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504023779) (lf 806237801720135700) (lf 15504023779) (lf 15504023779))) (node (node (lf 1812111379) (lf 3490079) (lf 1153049056546455644) (lf 1812111379)) (node (lf 101716168319113) (lf 123154631229512) (lf 101716168319113) (lf 101716168319113)) (node (lf 17114341567) (lf 774711499716657192) (lf 17114341567) (lf 17114341567)) (node (lf 15638257893) (lf 9127559176) (lf 15638257893) (lf 15638257893))) (node (node (lf 10805780629) (lf 3391829) (lf 10805780629) (lf 10805780629)) (node (lf 105015240155307) (lf 92368640999464) (lf 105015240155307) (lf 105015240155307)) (node (lf 1794255) (lf 8265006130714777223212) (lf 1794255) (lf 1794255)) (node (lf 1153052362330144976) (lf 103364428267546) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 122606352326799) (lf 86871083409438) (lf 122606352326799) (lf 122606352326799)) (node (lf 6936804533563976614036) (lf 8264843990133075312664) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136353804877976) (lf 1135030259721961544) (lf 136353804877976) (lf 136353804877976)) (node (lf 16712114409) (lf 140750776959046) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 79791760605869319544422404) (lf 141304224555201) (lf 7674737335355692335136) (lf 79791760605869319544422404)) (node (lf 125906229436579) (lf 864785695783780396) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723839311925) (lf 8486367050803601473564) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307766132963) (lf 1071955128611618852) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 46732801187861) (lf 3162411) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816082665643) (lf 1035951068926492768) (lf 102816082665643) (lf 102816082665643)) (node (lf 70922862469153) (lf 9371756729744811786280) (lf 70922862469153) (lf 70922862469153)) (node (lf 16846282987) (lf 8559982879317617229832) (lf 16846282987) (lf 16846282987))) (node (node (lf 120409073901723) (lf 3539297) (lf 120409073901723) (lf 120409073901723)) (node (lf 8781505959783715618958) (lf 1135001673762045996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893165199) (lf 9298167914032467279916) (lf 13893165199) (lf 13893165199)) (node (lf 2007267) (lf 127554087092256) (lf 2007267) (lf 2007267))) (node (node (lf 53328528793629) (lf 702645114081869848) (lf 53328528793629) (lf 53328528793629)) (node (lf 1466535) (lf 9297915701458217795608) (lf 1466535) (lf 1466535)) (node (lf 1826911) (lf 806234502379896840) (lf 1826911) (lf 1826911)) (node (lf 17114816699) (lf 129757942218856) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 286739) (lf 9445872513900345131196) (lf 9445669792535699652622) (lf 286739)) (node (lf 106113677910161) (lf 783712106397941788) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953526453) (lf 6346391615862070296604) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161129118) (lf 13289021510) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 148437156880390) (lf 3260681) (lf 8560081977201117233194) (lf 148437156880390)) (node (lf 11342766243) (lf 98965375221812) (lf 11342766243) (lf 11342766243)) (node (lf 139101174472885) (lf 9372062967922403770396) (lf 139101174472885) (lf 139101174472885)) (node (lf 57731273252903) (lf 1044943977214443590) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1237015) (lf 3408183) (lf 1237015) (lf 1237015)) (node (lf 97318390292645) (lf 774704907478728732) (lf 97318390292645) (lf 97318390292645)) (node (lf 9445602264933595545776) (lf 8486529186987256873000) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 201219084509230) (lf 96766553096206) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 88521223397525) (lf 3482023) (lf 88521223397525) (lf 88521223397525)) (node (lf 106114751766673) (lf 1008911879311720512) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916693) (lf 8264979113515059462196) (lf 14295916693) (lf 14295916693)) (node (lf 8389566517) (lf 122057199960106) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 2483200005) (lf 9445881521099734106334) (lf 8191147083631627206676) (lf 2483200005)) (node (lf 8265006124671624741008) (lf 837756401438113822) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 94905178124557991190806554) (lf 9150341751067296202780) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17248821471) (lf 17181335680) (lf 17248821471) (lf 17248821471))) (node (node (lf 114910844559503) (lf 3490073) (lf 936857580318883910) (lf 114910844559503)) (node (lf 57727649128457) (lf 1135009370007896122) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362592303) (lf 9150449838557864919070) (lf 4362592303) (lf 4362592303)) (node (lf 57731273498665) (lf 1112519965682810988) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13745439023113) (lf 3162439) (lf 13745439023113) (lf 13745439023113)) (node (lf 34637904994347) (lf 837756401773658142) (lf 34637904994347) (lf 34637904994347)) (node (lf 126458200178887) (lf 6862999537914772619308) (lf 126458200178887) (lf 126458200178887)) (node (lf 17248936145) (lf 108861583835156) (lf 17248936145) (lf 17248936145))) (node (node (lf 52228882915343) (lf 3539325) (lf 52228882915343) (lf 52228882915343)) (node (lf 1482805) (lf 1035951069262037088) (lf 1482805) (lf 1482805)) (node (lf 16711868629) (lf 8412724209487914467392) (lf 16711868629) (lf 16711868629)) (node (lf 974935) (lf 12617220156) (lf 974935) (lf 974935)))) (node (node (node (lf 13355786375) (lf 14167680482238421467232) (lf 8191201130125690634266) (lf 13355786375)) (node (lf 55528357437477) (lf 92368305455144) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738222026805) (lf 7822230220953321111580) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504007331) (lf 765699901006102560) (lf 15504007331) (lf 15504007331))) (node (node (lf 10403111059) (lf 3244321) (lf 10403111059) (lf 10403111059)) (node (lf 128104984289417) (lf 138547794247752) (lf 128104984289417) (lf 128104984289417)) (node (lf 12819226783) (lf 8486276985408123666472) (lf 12819226783) (lf 12819226783)) (node (lf 15638257833) (lf 130851011411976) (lf 15638257833) (lf 15638257833))) (node (node (lf 12416458905) (lf 3490135) (lf 12416458905) (lf 12416458905)) (node (lf 131403519221903) (lf 1026913083681701928) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794187) (lf 963864884029227052) (lf 1794187) (lf 1794187)) (node (lf 1153052362061512880) (lf 127553684439066) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 122606218076303) (lf 98965711314996) (lf 122606218076303) (lf 122606218076303)) (node (lf 9002857884217955877012) (lf 7084261376612771282968) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16846151899) (lf 1144039658134208584) (lf 16846151899) (lf 16846151899)) (node (lf 9445854497302812360888) (lf 129756331606096) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 92918464454791) (lf 3162371) (lf 9445669802431304302624) (lf 92918464454791)) (node (lf 99517145063557) (lf 1035922481624170540) (lf 99517145063557) (lf 99517145063557)) (node (lf 33538661785629) (lf 1008892084880998428) (lf 33538661785629) (lf 33538661785629)) (node (lf 130307497681061) (lf 891811143919124522) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 83418980840616371454885892) (lf 3326251) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 6862972516324592599178) (lf 1035953267949748324) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 96718788228421268288176160) (lf 8265006128515753967656) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9224444023324234498218) (lf 8560027915313891016712) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 8043618172539944263818) (lf 3457381) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35737416622125) (lf 864786795630952494) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125265038) (lf 9372080991117006307372) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023651) (lf 93469494558756) (lf 2023651) (lf 2023651))) (node (node (lf 35736342732825) (lf 783709907374686232) (lf 35736342732825) (lf 35736342732825)) (node (lf 2023615) (lf 8264916047727113371672) (lf 2023615) (lf 2023615)) (node (lf 69825364418591) (lf 1112516660436992008) (lf 69825364418591) (lf 69825364418591)) (node (lf 2072701) (lf 140753327095916) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204357) (lf 1153060609204256956) (lf 9445777878926756741134) (lf 1204357)) (node (lf 106113677893785) (lf 85771235688476) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953526441) (lf 9371657643955939688476) (lf 12953526441) (lf 12953526441)) (node (lf 53332690051153) (lf 13959618640) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 96217938927759) (lf 3211535) (lf 936842187156095018) (lf 96217938927759)) (node (lf 11745419427) (lf 1026919680415924276) (lf 11745419427) (lf 11745419427)) (node (lf 103915996946589) (lf 8264898036627138740254) (lf 103915996946589) (lf 103915996946589)) (node (lf 131407277777095) (lf 114361222529104) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5838725143) (lf 3391803) (lf 5838725143) (lf 5838725143)) (node (lf 130303739125925) (lf 864776900026302492) (lf 130303739125925) (lf 130303739125925)) (node (lf 9445602263833815416992) (lf 9150620980841263448104) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17114718439) (lf 9530212366) (lf 17114718439) (lf 17114718439))) (node (node (lf 846764701413228692) (lf 3408249) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 11879653521) (lf 117657408553032) (lf 11879653521) (lf 11879653521)) (node (lf 1761367) (lf 1144013269854912564) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 140748897910826) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 11074183301) (lf 9408965512754617893054) (lf 936830092528189460) (lf 11074183301)) (node (lf 2885984291) (lf 963857191004717086) (lf 2885984291) (lf 2885984291)) (node (lf 103916399583387) (lf 6862963500321660567580) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345490593) (lf 806237801317482510) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 114910844690577) (lf 3277083) (lf 9445732873716808532038) (lf 114910844690577)) (node (lf 89464347826474012186542088) (lf 963875882702389312) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 4228341791) (lf 8412724190796216795166) (lf 4228341791) (lf 4228341791)) (node (lf 66527500738633) (lf 84671522357256) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10330428900450345598996) (lf 3342663) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 61027123601455) (lf 1116979578671136798) (lf 61027123601455) (lf 61027123601455)) (node (lf 1035945575865442438) (lf 8486313016404165951532) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906709681) (lf 127553281785876) (lf 15906709681) (lf 15906709681))) (node (node (lf 86441664369572614550798358) (lf 3441023) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 93091568025198314593337380) (lf 1144039659342381156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711868569) (lf 9298276011418640646208) (lf 16711868569) (lf 16711868569)) (node (lf 2023639) (lf 130854501072956) (lf 2023639) (lf 2023639)))) (node (node (node (lf 13355901063) (lf 141304359002305) (lf 6494019613846566944800) (lf 13355901063)) (node (lf 88253503491431971867082756) (lf 1026913083346157608) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064504365) (lf 9371756723147742019612) (lf 33539064504365) (lf 33539064504365)) (node (lf 57731139264549) (lf 1044933530578911264) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1220629) (lf 3227941) (lf 1220629) (lf 1220629)) (node (lf 8560118005452542083208) (lf 1135023663659057236) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1581121) (lf 783718698971414568) (lf 1581121) (lf 1581121)) (node (lf 136904835899561) (lf 8559928836122088685576) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 32437673631771) (lf 3277151) (lf 32437673631771) (lf 32437673631771)) (node (lf 131404458746027) (lf 1144006673993547816) (lf 131404458746027) (lf 131404458746027)) (node (lf 893009) (lf 1116987273641525292) (lf 893009) (lf 893009)) (node (lf 958547) (lf 90170691190816) (lf 958547) (lf 958547))) (node (node (lf 8191075032088930599054) (lf 116557897359444) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 319511) (lf 9297870665461944008728) (lf 319511) (lf 319511)) (node (lf 1126021967331868826) (lf 1144052852273938504) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8523833403) (lf 15570108508) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 6198790635083801870468) (lf 3293443) (lf 6936741473815424745508) (lf 6198790635083801870468)) (node (lf 125906229436549) (lf 810743599766863918) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557187765) (lf 1134992876326420508) (lf 106115557187765) (lf 106115557187765)) (node (lf 130307766132901) (lf 1062947929759514666) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 117110136283283) (lf 3457327) (lf 117110136283283) (lf 117110136283283)) (node (lf 8633913991695749628042) (lf 1117019160754192486) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 106115691421857) (lf 1008898681950765096) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906726117) (lf 8560181037701221892104) (lf 15906726117) (lf 15906726117))) (node (node (lf 18143888236565) (lf 3211625) (lf 18143888236565) (lf 18143888236565)) (node (lf 1369121227842879528) (lf 1035923581471342638) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 123159329751184) (lf 1026916379263565870) (lf 123159329751184) (lf 123159329751184)) (node (lf 2056371) (lf 114360215797796) (lf 2056371) (lf 2056371))) (node (node (lf 10625612834976808796184) (lf 83572212432920) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9076653869361316282518) (lf 9371720692151699734552) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12913288357932668993566) (lf 16577052686) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 70926889361469) (lf 6493947546356924235790) (lf 70926889361469) (lf 70926889361469))))) (node (node (node (node (lf 1335431) (lf 69826438225983) (lf 693635712649740308) (lf 1335431)) (node (lf 106113677861009) (lf 1035913685531148316) (lf 106113677861009) (lf 106113677861009)) (node (lf 16711622825) (lf 6862945485923151052828) (lf 16711622825) (lf 16711622825)) (node (lf 53332689952801) (lf 14899634270) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7600842263877932630150) (lf 3326223) (lf 846773493143404592) (lf 7600842263877932630150)) (node (lf 15503515783) (lf 1144013270727770164) (lf 15503515783) (lf 15503515783)) (node (lf 7084401006900703232156) (lf 9150359766565317345310) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9076870068535266394310) (lf 1153035865829670992) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14429659287) (lf 3326269) (lf 14429659287) (lf 14429659287)) (node (lf 130304812916909) (lf 1008892088102420508) (lf 130304812916909) (lf 130304812916909)) (node (lf 1867908) (lf 9372080988917983051816) (lf 1867908) (lf 1867908)) (node (lf 131407411994799) (lf 130851414065166) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 103364831715476) (lf 3506553) (lf 103364831715476) (lf 103364831715476)) (node (lf 434227) (lf 139647641436232) (lf 434227) (lf 434227)) (node (lf 14967038163) (lf 9150449853951027707962) (lf 14967038163) (lf 14967038163)) (node (lf 16980549845) (lf 11811913776) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1006706695) (lf 70927023841345) (lf 6493992588950267789338) (lf 1006706695)) (node (lf 15235063971) (lf 1116979578335592478) (lf 15235063971) (lf 15235063971)) (node (lf 138001528610987) (lf 8412490002516081475612) (lf 138001528610987) (lf 138001528610987)) (node (lf 1153045214564843680) (lf 1044933529370951694) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 936845490254913678) (lf 3490077) (lf 1153035862406824016) (lf 936845490254913678)) (node (lf 128104447402149) (lf 1116998270033264704) (lf 128104447402149) (lf 128104447402149)) (node (lf 8523341855) (lf 6420241649148895789096) (lf 8523341855) (lf 8523341855)) (node (lf 13282196222757368004680) (lf 96766150443016) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 88520954929289) (lf 3178833) (lf 88520954929289) (lf 88520954929289)) (node (lf 61026049777679) (lf 783718703803252776) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874249) (lf 7084387488397454164012) (lf 57729796874249) (lf 57729796874249)) (node (lf 17248886993) (lf 87971265249306) (lf 17248886993) (lf 17248886993))) (node (node (lf 122606352326811) (lf 3309953) (lf 122606352326811) (lf 122606352326811)) (node (lf 101716973625493) (lf 6198808653873847435288) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950489) (lf 1144031961552699464) (lf 16711950489) (lf 16711950489)) (node (lf 13872528070710259515448) (lf 122059079008326) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 40134926082057) (lf 141304358772929) (lf 9445498665645463912480) (lf 40134926082057)) (node (lf 88255274414894044026257412) (lf 1144006673658003496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723570860077) (lf 864776895194464284) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280612) (lf 1071944679626792992) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 46732801122323) (lf 3424553) (lf 46732801122323) (lf 46732801122323)) (node (lf 32438747504683) (lf 1117010364661170262) (lf 32438747504683) (lf 32438747504683)) (node (lf 70922862567473) (lf 6862999535715749363752) (lf 70922862567473) (lf 70922862567473)) (node (lf 15906726115) (lf 8191020976244990836744) (lf 15906726115) (lf 15906726115))) (node (node (lf 1270046982634954770) (lf 3375457) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 7010555477762724118670) (lf 94567664255020) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040730831) (lf 9371900847131911159852) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 108862389141536) (lf 811059) (lf 811059))) (node (node (lf 8191210140077751713934) (lf 126453502009446) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1515687) (lf 756688305114120216) (lf 1515687) (lf 1515687)) (node (lf 68725987057693) (lf 9372081019704308629600) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599003) (lf 127558247841886) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 756688309946753158) (lf 3449251) (lf 792723700545093668) (lf 756688309946753158)) (node (lf 8412526037914533249156) (lf 963865987097739310) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 103916399665325) (lf 8412724189696705167388) (lf 103916399665325) (lf 103916399665325)) (node (lf 16443613413) (lf 891811144321777712) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108257235077) (lf 3260721) (lf 117108257235077) (lf 117108257235077)) (node (lf 59926672416811) (lf 1144050654123114616) (lf 59926672416811) (lf 59926672416811)) (node (lf 106115557171361) (lf 1134999473396187176) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906676909) (lf 8560289124092278980616) (lf 15906676909) (lf 15906676909))) (node (node (lf 51129237069845) (lf 3195245) (lf 51129237069845) (lf 51129237069845)) (node (lf 97318524526737) (lf 1144013271063314484) (lf 97318524526737) (lf 97318524526737)) (node (lf 14295916691) (lf 8486511175887282241582) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056518695862450) (lf 129753378816036) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10625756967207516209176) (lf 1026904287253135384) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 3825639449) (lf 9371810764144247308312) (lf 3825639449) (lf 3825639449)) (node (lf 140202699612375) (lf 16577200160) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792889672121417788) (lf 8560054940210190172174) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))))) (node (node (node (node (node (lf 286725) (lf 141304224653501) (lf 9445525677347623534606) (lf 286725)) (node (lf 88521357598865) (lf 711654512359882780) (lf 88521357598865) (lf 88521357598865)) (node (lf 3825541145) (lf 9150611964845915668504) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918371161194702) (lf 12013928496) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1171471) (lf 3178761) (lf 7674638261661448142890) (lf 1171471)) (node (lf 6912548903) (lf 1144009972192886830) (lf 6912548903) (lf 6912548903)) (node (lf 139100906021021) (lf 9150611967044938924060) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 1112511166368432188) (lf 1892455) (lf 1892455))) (node (node (lf 7822122132367603810436) (lf 3424565) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 59926672416805) (lf 1116976280136253464) (lf 59926672416805) (lf 59926672416805)) (node (lf 106115288670369) (lf 9150593959243499175976) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826438291503) (lf 87970459942926) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51131384569877) (lf 3285391) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953460911) (lf 1116994971833925690) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 9371981913024715604014) (lf 1744981) (lf 1744981)) (node (lf 8121131061) (lf 108863060230186) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1089541) (lf 141304358756543) (lf 8560027921910960783380) (lf 1089541)) (node (lf 8264866511433774596240) (lf 774706006654812190) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 94902964506261946789871642) (lf 8264898035527627112476) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 70925010214945) (lf 16577822828) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 114908697059465) (lf 3408153) (lf 1044931877553274928) (lf 114908697059465)) (node (lf 26940786647049) (lf 1026922978950807610) (lf 26940786647049) (lf 26940786647049)) (node (lf 9298023808193998979228) (lf 8264979101420431556638) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1908841) (lf 1071984266676387944) (lf 1908841) (lf 1908841))) (node (node (lf 14429642887) (lf 3506497) (lf 14429642887) (lf 14429642887)) (node (lf 1062952877965025444) (lf 1144000076923781148) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1468220762355195910) (lf 9150368781461153497132) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16040960177) (lf 93468420816916) (lf 16040960177) (lf 16040960177))) (node (node (lf 52229017165839) (lf 3375485) (lf 52229017165839) (lf 52229017165839)) (node (lf 1532083) (lf 1135024763506229334) (lf 1532083) (lf 1532083)) (node (lf 14430036119) (lf 1008911876090298432) (lf 14430036119) (lf 14430036119)) (node (lf 991351) (lf 140749300564016) (lf 991351) (lf 991351)))) (node (node (node (lf 9597689991) (lf 70926889590849) (lf 792718202986954778) (lf 9597689991)) (node (lf 29139809902627) (lf 810740301231980584) (lf 29139809902627) (lf 29139809902627)) (node (lf 9224218816401005428890) (lf 9371729701549977747484) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15772459235) (lf 806241100657721370) (lf 15772459235) (lf 15772459235))) (node (node (lf 5570207763) (lf 3522847) (lf 1071986461069115484) (lf 5570207763)) (node (lf 128105521160357) (lf 125353654517832) (lf 128105521160357) (lf 128105521160357)) (node (lf 12819325103) (lf 7895981175048344272936) (lf 12819325103) (lf 12819325103)) (node (lf 136904835916005) (lf 122054918258696) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10268876937) (lf 3359063) (lf 10268876937) (lf 10268876937)) (node (lf 97318524510351) (lf 954855489643642920) (lf 97318524510351) (lf 97318524510351)) (node (lf 1925327) (lf 9150449846254446313516) (lf 1925327) (lf 1925327)) (node (lf 1153052362330144944) (lf 114359544709146) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 122608365609119) (lf 92368641548328) (lf 122608365609119) (lf 122608365609119)) (node (lf 9002857885867424759972) (lf 9297861658262689251352) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136354475983000) (lf 1144037459110920264) (lf 136354475983000) (lf 136354475983000)) (node (lf 17249018089) (lf 13959397456) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 9740205152083657170950) (lf 17249018049) (lf 936836689597956128) (lf 9740205152083657170950)) (node (lf 99517413531813) (lf 954857688331354156) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221912093) (lf 9150449837458353291292) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638241507) (lf 1153019921904435236) (lf 15638241507) (lf 15638241507))) (node (node (lf 83418980732527781374738436) (lf 3195179) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 129204361732267) (lf 1117015862219309152) (lf 129204361732267) (lf 129204361732267)) (node (lf 96716463925156082222497824) (lf 7084387486198430908456) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040943787) (lf 6936714436824497684488) (lf 16040943787) (lf 16040943787))) (node (node (lf 120409073868947) (lf 3195235) (lf 120409073868947) (lf 120409073868947)) (node (lf 8781505959233624260750) (lf 1144008873016803372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040845519) (lf 9371954890327439704108) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 129753110380576) (lf 2007251) (lf 2007251))) (node (node (lf 35736342749209) (lf 711652313336627224) (lf 35736342749209) (lf 35736342749209)) (node (lf 1466519) (lf 9371702677753190219800) (lf 1466519) (lf 1466519)) (node (lf 69825498701911) (lf 936847137911209992) (lf 69825498701911) (lf 69825498701911)) (node (lf 16846250171) (lf 130857453863016) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1161947396767268868) (lf 1153060609606975676) (lf 1152999578523107342) (lf 1161947396767268868)) (node (lf 123705863954577) (lf 810733704162213916) (lf 123705863954577) (lf 123705863954577)) (node (lf 12416622761) (lf 7895918118056491204636) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918370892693662) (lf 16577511494) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 148437157003279) (lf 3293449) (lf 9445525692740786323498) (lf 148437157003279)) (node (lf 11745435815) (lf 954862086377865268) (lf 11745435815) (lf 11745435815)) (node (lf 106115557073053) (lf 9372080982320913285148) (lf 106115557073053) (lf 106115557073053)) (node (lf 108203214782563847118798886) (lf 1062958375723958342) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2080579607) (lf 3424567) (lf 2080579607) (lf 2080579607)) (node (lf 103915728511147) (lf 783712106733486108) (lf 103915728511147) (lf 103915728511147)) (node (lf 9445602264933595545760) (lf 9150611973642008690728) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1648386740300070958) (lf 103363622961166) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 103914654638235) (lf 3391859) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953460909) (lf 1116998270368809024) (lf 12953460909) (lf 12953460909)) (node (lf 2007253) (lf 9297996781644673400884) (lf 2007253) (lf 2007253)) (node (lf 7852564533) (lf 127554758180906) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 10000343173) (lf 9445881521099734106302) (lf 8560081965106489327636) (lf 10000343173)) (node (lf 8265006124671490523280) (lf 864777999202385950) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 105016045559979) (lf 9297915703657241051164) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321377) (lf 17181892736) (lf 15101321377) (lf 15101321377))) (node (node (lf 97317584773257) (lf 3162395) (lf 8707800060372300988486) (lf 97317584773257)) (node (lf 89462576903014139050622984) (lf 1144016569262653498) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 4362592287) (lf 1008893184392626206) (lf 4362592287) (lf 4362592287)) (node (lf 66527500755017) (lf 1153051258992459884) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 18143619751945) (lf 3211591) (lf 18143619751945) (lf 18143619751945)) (node (lf 26941189349391) (lf 86871082860574) (lf 26941189349391) (lf 26941189349391)) (node (lf 117661570228358) (lf 7084360466799689891884) (lf 117661570228358) (lf 117661570228358)) (node (lf 16040730801) (lf 114359142055956) (lf 16040730801) (lf 16040730801))) (node (node (lf 52228882882575) (lf 3359103) (lf 52228882882575) (lf 52228882882575)) (node (lf 31339638464533) (lf 1117015862554853472) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150809) (lf 9150593972437638709312) (lf 14430150809) (lf 14430150809)) (node (lf 2040055) (lf 122058407919676) (lf 2040055) (lf 2040055)))) (node (node (node (lf 10134610055) (lf 14167680482238421270592) (lf 1044919782925369370) (lf 10134610055)) (node (lf 29139809902597) (lf 954855489308098600) (lf 29139809902597) (lf 29139809902597)) (node (lf 35738222026797) (lf 8264952078723155656732) (lf 35738222026797) (lf 35738222026797)) (node (lf 15772442787) (lf 792721498770374688) (lf 15772442787) (lf 15772442787))) (node (node (lf 14161207443) (lf 3277089) (lf 14161207443) (lf 14161207443)) (node (lf 6789194545579406164104) (lf 139647305891912) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 17114325167) (lf 9150359772062875484200) (lf 17114325167) (lf 17114325167)) (node (lf 136904835915945) (lf 140746616209416) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12416393353) (lf 3195229) (lf 12416393353) (lf 12416393353)) (node (lf 96218744414351) (lf 1035920282936459304) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925259) (lf 1008900880974020652) (lf 1925259) (lf 1925259)) (node (lf 1153051262549885104) (lf 129752707727386) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 122606218043535) (lf 102264246198330) (lf 122606218043535) (lf 122606218043535)) (node (lf 516153) (lf 8264852997332330070040) (lf 516153) (lf 516153)) (node (lf 14967070875) (lf 1117019159478976584) (lf 14967070875) (lf 14967070875)) (node (lf 2056315) (lf 130855843250256) (lf 2056315) (lf 2056315)))) (node (node (node (lf 84122371432581) (lf 3195139) (lf 999887084515459104) (lf 84122371432581)) (node (lf 125906229469349) (lf 1116987274916986924) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570810925) (lf 1026906483658915868) (lf 68723570810925) (lf 68723570810925)) (node (lf 15369789605) (lf 936847140192911402) (lf 15369789605) (lf 15369789605))) (node (node (lf 83418980840616371656237060) (lf 3359023) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8633859947400709554314) (lf 1117018061242564708) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 96718788228421268019740704) (lf 9150449844055423057960) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1941613) (lf 7674638242969750470664) (lf 1941613) (lf 1941613))) (node (node (lf 8043618171440365453450) (lf 3359079) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35737416622121) (lf 95667175882798) (lf 35737416622121) (lf 35737416622121)) (node (lf 1712209) (lf 8265006131814288850990) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 96768029491236) (lf 2023603) (lf 2023603))) (node (node (lf 53328528777241) (lf 810731505138958360) (lf 53328528777241) (lf 53328528777241)) (node (lf 1368215) (lf 8412490000317058220056) (lf 1368215) (lf 1368215)) (node (lf 1576329145255452758) (lf 1062947927477813256) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 70926889607261) (lf 140753461313646) (lf 70926889607261) (lf 70926889607261))))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 9445804900524521013262) (lf 1335429)) (node (lf 106113677893777) (lf 954848892238331932) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953526425) (lf 6346436651858344083484) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329693) (lf 16577593424) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 113811198713999) (lf 3244303) (lf 1153014971685896234) (lf 113811198713999)) (node (lf 15503515811) (lf 1035926879670681652) (lf 15503515811) (lf 15503515811)) (node (lf 139100905971885) (lf 9150341752166807830558) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407143526599) (lf 999913478498795600) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10268893331) (lf 3440955) (lf 10268893331) (lf 10268893331)) (node (lf 130304812884139) (lf 85771571232796) (lf 130304812884139) (lf 130304812884139)) (node (lf 15369674885) (lf 9298194933431208296488) (lf 15369674885) (lf 15369674885)) (node (lf 16040911023) (lf 122055320911886) (lf 16040911023) (lf 16040911023))) (node (node (lf 87971467575444) (lf 3424633) (lf 87971467575444) (lf 87971467575444)) (node (lf 12953460881) (lf 123154966773832) (lf 12953460881) (lf 12953460881)) (node (lf 12618104422856248672278) (lf 9150593965840568942644) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114389) (lf 103365904662576) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1220741) (lf 2105473) (lf 999880487445692436) (lf 1220741)) (node (lf 6644080675) (lf 1008893187278503966) (lf 6644080675) (lf 6644080675)) (node (lf 138001394393259) (lf 7084324429206577840156) (lf 138001394393259) (lf 138001394393259)) (node (lf 17248821457) (lf 806241099852414990) (lf 17248821457) (lf 17248821457))) (node (node (lf 792721505079378056) (lf 3293467) (lf 999913472794525776) (lf 792721505079378056)) (node (lf 89464347826477860678582280) (lf 1008911878976176192) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8523341883) (lf 9150593953745941037086) (lf 8523341883) (lf 8523341883)) (node (lf 66527500738601) (lf 87970057289736) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10330428896601853558792) (lf 3424585) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 61026184060943) (lf 1134993977180651550) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729796874311) (lf 9150395803058917769260) (lf 57729796874311) (lf 57729796874311)) (node (lf 17248919761) (lf 129752305074196) (lf 17248919761) (lf 17248919761))) (node (node (lf 86441664369572614550765582) (lf 3178881) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 93091568025198314593337364) (lf 1135043455203901560) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711950549) (lf 9372062987713613070400) (lf 16711950549) (lf 16711950549)) (node (lf 2039929) (lf 140750105870396) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13356032135) (lf 17249067257) (lf 765699903757565984) (lf 13356032135)) (node (lf 88255274414894044227608610) (lf 1035920282600914984) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 33539064504349) (lf 7084387479601361141788) (lf 33539064504349) (lf 33539064504349)) (node (lf 59930430971941) (lf 1112516662047604768) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 15944596496403) (lf 3326247) (lf 15944596496403) (lf 15944596496403)) (node (lf 8560118009301034123400) (lf 1144030862913814612) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 35738356260913) (lf 8264925063722461151272) (lf 35738356260913) (lf 35738356260913)) (node (lf 16712016041) (lf 8781289765007005958152) (lf 16712016041) (lf 16712016041))) (node (node (lf 32437673615379) (lf 3293535) (lf 32437673615379) (lf 32437673615379)) (node (lf 131403384971407) (lf 783720902826508332) (lf 131403384971407) (lf 131403384971407)) (node (lf 893021) (lf 1135001672419442732) (lf 893021) (lf 893021)) (node (lf 958515) (lf 93469226123296) (lf 958515) (lf 958515))) (node (node (lf 8191210140627843104918) (lf 117657408987222) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 93696104730989123072213014) (lf 6346436649659320827928) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057749) (lf 9150621011627589025888) (lf 68725987057749) (lf 68725987057749)) (node (lf 1702429936701104186) (lf 15838576732) (lf 1702429936701104186) (lf 1702429936701104186)))) (node (node (node (lf 684626317392527492) (lf 3318163) (lf 7674611236765148987428) (lf 684626317392527492)) (node (lf 6641602578041397330052) (lf 837765197531136046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557187757) (lf 1144000075715379228) (lf 106115557187757) (lf 106115557187757)) (node (lf 16443580645) (lf 1071955129014272042) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516339658901) (lf 3178801) (lf 99516339658901) (lf 99516339658901)) (node (lf 1417261) (lf 1135033559263707238) (lf 1417261) (lf 1417261)) (node (lf 141300197744829) (lf 1026913080728682536) (lf 141300197744829) (lf 141300197744829)) (node (lf 16980484331) (lf 9445624753240890982408) (lf 16980484331) (lf 16980484331))) (node (node (lf 33537319477275) (lf 3309929) (lf 33537319477275) (lf 33537319477275)) (node (lf 1369129474381430828) (lf 1116988374764159022) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839167571) (lf 1035923578652524590) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 11006607396) (lf 1859795) (lf 1859795))) (node (node (lf 10625756950164884652056) (lf 954846693215076376) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1515577) (lf 8265006119719660945432) (lf 1515577) (lf 1515577)) (node (lf 140202833862871) (lf 16577101844) (lf 140202833862871) (lf 140202833862871)) (node (lf 68726792364093) (lf 9445426598155821203470) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 1204363) (lf 115457138711704186634747966) (lf 8191048004439824875540) (lf 1204363)) (node (lf 123705863905425) (lf 1116978478823964700) (lf 123705863905425) (lf 123705863905425)) (node (lf 16711622809) (lf 7084306414808068325404) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329633) (lf 16577708126) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 7600842271574581174410) (lf 3178773) (lf 8191201142220318539824) (lf 7600842271574581174410)) (node (lf 8486285992611741450374) (lf 864793392365174842) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9298023808194401697964) (lf 9371720695450234617886) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9076870068535266394278) (lf 1112516666208354398) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10671546515) (lf 3350935) (lf 10671546515) (lf 10671546515)) (node (lf 130304812884133) (lf 1026906486611935260) (lf 130304812884133) (lf 130304812884133)) (node (lf 15302557828) (lf 7084333445201925619756) (lf 15302557828) (lf 15302557828)) (node (lf 9372022478413690945710) (lf 140747018862606) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1302559) (lf 3539321) (lf 1302559) (lf 1302559)) (node (lf 483379) (lf 1008922874427998292) (lf 483379) (lf 483379)) (node (lf 14430134471) (lf 9298023806540972556346) (lf 14430134471) (lf 14430134471)) (node (lf 16980549813) (lf 122057602613296) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 4764803079) (lf 70927023808609) (lf 6494019610548032061466) (lf 4764803079)) (node (lf 11476983971) (lf 1134993976845107230) (lf 11476983971) (lf 11476983971)) (node (lf 138001260044443) (lf 8486276978811053899804) (lf 138001260044443) (lf 138001260044443)) (node (lf 1859683) (lf 1062947927880466446) (lf 1859683) (lf 1859683))) (node (node (lf 936845490254913672) (lf 3359007) (lf 9445732879214366670928) (lf 936845490254913672)) (node (lf 97318121824393) (lf 1135012668542779456) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953575611) (lf 6641602578033813061672) (lf 12953575611) (lf 12953575611)) (node (lf 13282128667113555558440) (lf 103363220307976) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10805780631) (lf 3244369) (lf 10805780631) (lf 10805780631)) (node (lf 91277957943850287122169894) (lf 810740301567524904) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1477237857751474246) (lf 9297996777246626889772) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 17248886961) (lf 90170288537626) (lf 17248886961) (lf 17248886961))) (node (node (lf 88521357582479) (lf 3342721) (lf 88521357582479) (lf 88521357582479)) (node (lf 103915996881045) (lf 6346382606463792283672) (lf 103915996881045) (lf 103915996881045)) (node (lf 136354475983060) (lf 1026943867054456904) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872496543863466164280) (lf 127556637229126) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 9740061028098481635332) (lf 17249050873) (lf 7674638256163890004000) (lf 9740061028098481635332)) (node (lf 88255274414894044227608580) (lf 783720902490964012) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 68723570860061) (lf 7896071240443822080028) (lf 68723570860061) (lf 68723570860061)) (node (lf 13134568226422340206628) (lf 891811143516471332) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 29139004497941) (lf 3457321) (lf 29139004497941) (lf 29139004497941)) (node (lf 10994520702001000833058) (lf 1135024763170685014) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 70922862567457) (lf 7084360464600666636328) (lf 70922862567457) (lf 70922862567457)) (node (lf 16846266603) (lf 5903651732698609958920) (lf 16846266603) (lf 16846266603))) (node (node (lf 102815008792731) (lf 3440993) (lf 102815008792731) (lf 102815008792731)) (node (lf 8781505959783715651750) (lf 1008900884195442732) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448463) (lf 8265105209906579554348) (lf 14027448463) (lf 14027448463)) (node (lf 111830139851395718072385586) (lf 114359947362336) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1318945) (lf 136349106659448) (lf 1318945) (lf 1318945)) (node (lf 1515671) (lf 8264898033328603856920) (lf 1515671) (lf 1515671)) (node (lf 68725718556701) (lf 9150621013826612281444) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980598971) (lf 129757271130206) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 756688309946753156) (lf 3482023) (lf 8191147092427720228900) (lf 756688309946753156)) (node (lf 8412526040113556504708) (lf 1008901983371526190) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103916399665309) (lf 8486511165991677591580) (lf 103916399665309) (lf 103916399665309)) (node (lf 134706081079461) (lf 936847140595564592) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 117110136316053) (lf 3309873) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538124898341) (lf 1144052853146370172) (lf 33538124898341) (lf 33538124898341)) (node (lf 141300197728441) (lf 1144006672785145896) (lf 141300197728441) (lf 141300197728441)) (node (lf 16980484269) (lf 9445777875628221857800) (lf 16980484269) (lf 16980484269))) (node (node (lf 51131384569883) (lf 3162479) (lf 51131384569883) (lf 51131384569883)) (node (lf 11879702701) (lf 864793392700719162) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 9150593962542034059310) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 130852890460196) (lf 2007157) (lf 2007157))) (node (node (lf 88521357631641) (lf 1035911486507892760) (lf 88521357631641) (lf 88521357631641)) (node (lf 8120639541) (lf 1143997876692123672) (lf 8120639541) (lf 8120639541)) (node (lf 122610245099679) (lf 12013830180) (lf 122610245099679) (lf 122610245099679)) (node (lf 114852675792886373586534460) (lf 9445498655749859262478) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))))) (node (node (node (node (node (lf 155655) (lf 139104664527037) (lf 9445579720543152078862) (lf 155655)) (node (lf 106113677910169) (lf 756690508633669660) (lf 106113677910169) (lf 106113677910169)) (node (lf 8120639529) (lf 9372080980121890029592) (lf 8120639529) (lf 8120639529)) (node (lf 8265145767599913156766) (lf 16577331248) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1215997190170861574) (lf 3211529) (lf 792726999079977002) (lf 1215997190170861574)) (node (lf 6912598055) (lf 837768496066019380) (lf 6912598055) (lf 6912598055)) (node (lf 106115557138605) (lf 9150620974244193681436) (lf 106115557138605) (lf 106115557138605)) (node (lf 61029942616163) (lf 1044938479656304700) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 7822230218758660702340) (lf 3506485) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 59927477755949) (lf 711654512695427100) (lf 59927477755949) (lf 59927477755949)) (node (lf 141300197695649) (lf 9298167911833444024360) (lf 141300197695649) (lf 141300197695649)) (node (lf 201219084509286) (lf 90169483231246) (lf 201219084509286) (lf 201219084509286))) (node (node (lf 85837127663781805736280084) (lf 3309935) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11879702673) (lf 1135009370343440442) (lf 11879702673) (lf 11879702673)) (node (lf 1531287651155091538) (lf 9298276001523035996206) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8389566565) (lf 114360618450986) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1409359877) (lf 140204578824415) (lf 8560054943508725055508) (lf 1409359877)) (node (lf 8265006124671624773784) (lf 783713205909569566) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 94905178124558541550665770) (lf 8412471988117571960860) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12987084341976450596896) (lf 15973376110) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 97317584773263) (lf 3424537) (lf 8560289146082511536176) (lf 97317584773263)) (node (lf 57727649128485) (lf 1035930178205564986) (lf 57727649128485) (lf 57727649128485)) (node (lf 1564735) (lf 9150422816960100646942) (lf 1564735) (lf 1564735)) (node (lf 66527500755045) (lf 1153049059969204328) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7895918115861830975622) (lf 3522881) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1433647) (lf 756691608480841758) (lf 1433647) (lf 1433647)) (node (lf 1468229558448218118) (lf 9297942734051098345516) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 17248936169) (lf 96766955749396) (lf 17248936169) (lf 17248936169))) (node (node (lf 17044242358287) (lf 3391869) (lf 17044242358287) (lf 17044242358287)) (node (lf 1466531) (lf 1144031962760986710) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 1135012667535720512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040503) (lf 108864268189756) (lf 1040503) (lf 1040503)))) (node (node (node (lf 10134560903) (lf 70926889394241) (lf 8191147086930162090010) (lf 10134560903)) (node (lf 29140078338083) (lf 837761898996252712) (lf 29140078338083) (lf 29140078338083)) (node (lf 9224227823600260169882) (lf 6862999529118679597084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789603) (lf 891811142845382682) (lf 15369789603) (lf 15369789603))) (node (node (lf 10134659219) (lf 3178785) (lf 1153051255569743964) (lf 10134659219)) (node (lf 128104447385737) (lf 126453166161992) (lf 128104447385737) (lf 128104447385737)) (node (lf 12819325087) (lf 8264916056523206393896) (lf 12819325087) (lf 12819325087)) (node (lf 128108608659625) (lf 127552476479496) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 101715631349897) (lf 3408215) (lf 101715631349897) (lf 101715631349897)) (node (lf 97318524477583) (lf 963862688898400296) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695883) (lf 9298023798844391161900) (lf 1695883) (lf 1695883)) (node (lf 1071986469257216176) (lf 10335518746) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 87421577519247) (lf 94567664803884) (lf 87421577519247) (lf 87421577519247)) (node (lf 9002857885867424759956) (lf 6198817661073102192664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136354475966616) (lf 1035953265466703944) (lf 136354475966616) (lf 136354475966616)) (node (lf 17249018041) (lf 122059750096976) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 9740205152083657170948) (lf 17248821441) (lf 8191291205416773091360) (lf 9740205152083657170948)) (node (lf 95119098552453) (lf 1008900883859898412) (lf 95119098552453) (lf 95119098552453)) (node (lf 68723839311917) (lf 9298023790048298139676) (lf 68723839311917) (lf 68723839311917)) (node (lf 128108474425509) (lf 806241101731463210) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 83418980840616371656237074) (lf 3244331) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 129205167038635) (lf 1135030260728823904) (lf 129205167038635) (lf 129205167038635)) (node (lf 96718788228421268288241712) (lf 9297996775047603634216) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15772442795) (lf 7674584199774221926408) (lf 15772442795) (lf 15772442795))) (node (node (lf 6862900449933387776138) (lf 3391845) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1450033) (lf 810743600102408238) (lf 1450033) (lf 1450033)) (node (lf 14966972559) (lf 9298276000423524368428) (lf 14966972559) (lf 14966972559)) (node (lf 2007219) (lf 130852622024736) (lf 2007219) (lf 2007219))) (node (node (lf 53328528793625) (lf 756688309610414104) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564839) (lf 6641602569237720039448) (lf 1564839) (lf 1564839)) (node (lf 53332690001951) (lf 1112503466297262088) (lf 53332690001951) (lf 53332690001951)) (node (lf 16846119099) (lf 140753058660456) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 1106053) (lf 1153060609606910140) (lf 9445732842930482954254) (lf 1106053)) (node (lf 123708011454623) (lf 837755301926486044) (lf 123708011454623) (lf 123708011454623)) (node (lf 12416622745) (lf 8264852999531353325596) (lf 12416622745) (lf 12416622745)) (node (lf 9371950412022486253726) (lf 13959299123) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1215997190170861574) (lf 3326217) (lf 8560181056392919564330) (lf 1215997190170861574)) (node (lf 11342766215) (lf 963869285632622644) (lf 11342766215) (lf 11342766215)) (node (lf 139101174472877) (lf 6346436652957855711262) (lf 139101174472877) (lf 139101174472877)) (node (lf 131407277777123) (lf 1071965574978715718) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5838675991) (lf 3506487) (lf 5838675991) (lf 5838675991)) (node (lf 130304007577771) (lf 810733704497758236) (lf 130304007577771) (lf 130304007577771)) (node (lf 9445602264933595480224) (lf 9298185926231953539112) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17114718443) (lf 108861181181966) (lf 17114718443) (lf 17114718443))) (node (node (lf 103914386186389) (lf 3252619) (lf 103914386186389) (lf 103914386186389)) (node (lf 11879686289) (lf 1135012668878323776) (lf 11879686289) (lf 11879686289)) (node (lf 1745045) (lf 8265006135112823734324) (lf 1745045) (lf 1745045)) (node (lf 7852433461) (lf 129753781469226) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 11074084997) (lf 9445881521099733975230) (lf 8707655917696434176020) (lf 11074084997)) (node (lf 1335331) (lf 86870747316254) (lf 1335331) (lf 1335331)) (node (lf 105016045559963) (lf 9371702679952213475356) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345490641) (lf 720654009127665678) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 114909770817673) (lf 3195163) (lf 1062958370959097926) (lf 114909770817673)) (node (lf 89464347826477860678582308) (lf 105562444988480) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8523358271) (lf 1116979577060130846) (lf 8523358271) (lf 8523358271)) (node (lf 66527500754985) (lf 78074452492296) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 31338296188937) (lf 3227975) (lf 31338296188937) (lf 31338296188937)) (node (lf 61026184060971) (lf 963857191340261406) (lf 61026184060971) (lf 61026184060971)) (node (lf 126457663250566) (lf 810742495758942252) (lf 126457663250566) (lf 126457663250566)) (node (lf 17248919785) (lf 9932865556) (lf 17248919785) (lf 17248919785))) (node (node (lf 86440483642843358226989070) (lf 3383707) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 33538661720085) (lf 1135030261064368224) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711950551) (lf 9298167925027583557696) (lf 16711950551) (lf 16711950551)) (node (lf 2089207) (lf 127555966140476) (lf 2089207) (lf 2089207)))) (node (node (node (lf 11208351879) (lf 141304359002361) (lf 1153006175592874010) (lf 11208351879)) (node (lf 55528894308389) (lf 963862688562855976) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222026781) (lf 8486313007608072929308) (lf 35738222026781) (lf 35738222026781)) (node (lf 1053968771944571042) (lf 1112492472791433248) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 14161240211) (lf 3178789) (lf 14161240211) (lf 14161240211)) (node (lf 8560118009301034123428) (lf 1008922874092453972) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 17114325151) (lf 9297933724652820332584) (lf 17114325151) (lf 17114325151)) (node (lf 16712016101) (lf 5460875831733246869512) (lf 16712016101) (lf 16712016101))) (node (node (lf 6789122479188201341064) (lf 3162463) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 131403384971431) (lf 1116985076229275688) (lf 131403384971431) (lf 131403384971431)) (node (lf 128657491869834) (lf 1026915279751938092) (lf 128657491869834) (lf 128657491869834)) (node (lf 1007733) (lf 130852219371546) (lf 1007733) (lf 1007733))) (node (node (lf 122608365592719) (lf 105562781081664) (lf 122608365592719) (lf 122608365592719)) (node (lf 466967) (lf 8412426949922274918424) (lf 466967) (lf 466967)) (node (lf 14698569883) (lf 1144040757645852744) (lf 14698569883) (lf 14698569883)) (node (lf 8523849851) (lf 140751448047696) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 92919001325701) (lf 3219847) (lf 1153009474127757344) (lf 92919001325701)) (node (lf 125905424130181) (lf 1135001673426501676) (lf 125905424130181) (lf 125905424130181)) (node (lf 68723570810909) (lf 1035913683047874588) (lf 68723570810909) (lf 68723570810909)) (node (lf 134706081112293) (lf 1112511165160472618) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 99516071190675) (lf 3408175) (lf 99516071190675) (lf 99516071190675)) (node (lf 8633913991695816810634) (lf 1135032459752079460) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 96718788228420168508112928) (lf 9298023796645367906344) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 68726792429613) (lf 792708307382304776) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 8043618172539877081226) (lf 3424615) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35737416605737) (lf 963865987433283630) (lf 35737416605737) (lf 35737416605737)) (node (lf 184724396580936) (lf 8486367060699206123566) (lf 184724396580936) (lf 184724396580936)) (node (lf 2056419) (lf 103365099356196) (lf 2056419) (lf 2056419))) (node (node (lf 53330676293661) (lf 837753102903230488) (lf 53330676293661) (lf 53330676293661)) (node (lf 2023591) (lf 9150359763266782461976) (lf 2023591) (lf 2023591)) (node (lf 1576312652513853470) (lf 1071955126732570632) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 70926889492573) (lf 666610816350584846) (lf 70926889492573) (lf 70926889492573))))) (node (node (node (node (lf 1138823) (lf 70927023726687) (lf 5903651739295679725588) (lf 1138823)) (node (lf 123705863938193) (lf 1008892087766876188) (lf 123705863938193) (lf 123705863938193)) (node (lf 16711688377) (lf 6420223628153316507676) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051105) (lf 1466460) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 6420178585566483398790) (lf 3260687) (lf 8781695107665167712298) (lf 6420178585566483398790)) (node (lf 11745419399) (lf 1116991672963498036) (lf 11745419399) (lf 11745419399)) (node (lf 139100905971869) (lf 7895981169550786134046) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407143526567) (lf 1044949474772582480) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10671562903) (lf 3506491) (lf 10671562903) (lf 10671562903)) (node (lf 103915728511141) (lf 954848892573876252) (lf 103915728511141) (lf 103915728511141)) (node (lf 1867988) (lf 9298275998224501112872) (lf 1867988) (lf 1867988)) (node (lf 17114718415) (lf 127552879132686) (lf 17114718415) (lf 17114718415))) (node (node (lf 103364831715482) (lf 3449251) (lf 103364831715482) (lf 103364831715482)) (node (lf 7084346957107568115856) (lf 126453501706312) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12618104419007622332438) (lf 9298167918430513791028) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114357) (lf 108863462883376) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1351813) (lf 70927023841401) (lf 6272613645666841002010) (lf 1351813)) (node (lf 11208532131) (lf 1026907585788018718) (lf 11208532131) (lf 11208532131)) (node (lf 138001394393243) (lf 774704902646890524) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101206689) (lf 891811142040076302) (lf 15101206689) (lf 15101206689))) (node (node (lf 936836693155233928) (lf 3326235) (lf 1062963868517236816) (lf 936836693155233928)) (node (lf 89464347826477860678565896) (lf 1026926277485690944) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 4228243487) (lf 9150611968144450551838) (lf 4228243487) (lf 4228243487)) (node (lf 57731139051561) (lf 90169080578056) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10330428900450345598984) (lf 3457353) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 25841409253391) (lf 1144001176435408926) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120453641) (lf 9297969755648862617644) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248919729) (lf 130851816718356) (lf 17248919729) (lf 17248919729))) (node (node (lf 88521357615247) (lf 3211649) (lf 88521357615247) (lf 88521357615247)) (node (lf 93091568007182266614972436) (lf 1144050654458658936) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101239449) (lf 9372081002112122585152) (lf 15101239449) (lf 15101239449)) (node (lf 13872528070710259515496) (lf 114362497499206) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 1122313) (lf 17249067233) (lf 8191120068630932701216) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 1116985075893731368) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570860085) (lf 8264979100320919928860) (lf 68723570860085) (lf 68723570860085)) (node (lf 64328477483045) (lf 1062947929088426016) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 29138736029715) (lf 3375401) (lf 29138736029715) (lf 29138736029715)) (node (lf 8560118009301034107016) (lf 1008923973604081750) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 35738356162593) (lf 8486285992607378423848) (lf 35738356162593) (lf 35738356162593)) (node (lf 1117020816129425576) (lf 9445372551661757775880) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1270031589472165906) (lf 3318163) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 131403384938639) (lf 810742500590780460) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448519) (lf 1144008871808401452) (lf 14027448519) (lf 14027448519)) (node (lf 1007699) (lf 96767761055776) (lf 1007699) (lf 1007699))) (node (node (lf 8191210140627843104910) (lf 123154967126112) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515699) (lf 6420223625954293252120) (lf 1515699) (lf 1515699)) (node (lf 53332555767837) (lf 9298276029010826690656) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114833147) (lf 15972810844) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 756683911430455428) (lf 3326211) (lf 7305703376888051138596) (lf 756683911430455428)) (node (lf 8412526040113757855906) (lf 864786795295408174) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557187741) (lf 8265105201110486532124) (lf 106115557187741) (lf 106115557187741)) (node (lf 134705812644005) (lf 1153014971685560362) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 117108525703317) (lf 3211569) (lf 117108525703317) (lf 117108525703317)) (node (lf 26941055131685) (lf 1144040758518464614) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115691323553) (lf 1035920280117641256) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906726061) (lf 8560226073697495678984) (lf 15906726061) (lf 15906726061))) (node (node (lf 51129505521691) (lf 3342697) (lf 51129505521691) (lf 51129505521691)) (node (lf 1369129474381430824) (lf 1144009972528431150) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430150867) (lf 1116988373153153070) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 122056797306916) (lf 1859763) (lf 1859763))) (node (node (lf 10625756967207516225564) (lf 963853892469833752) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362543157) (lf 9150449835259330035736) (lf 4362543157) (lf 4362543157)) (node (lf 123710025162911) (lf 12013748250) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852675792889672658419772) (lf 9445453619753585475598) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1335435) (lf 115457138711704186634616894) (lf 6936714443421567451156) (lf 1335435)) (node (lf 123708011454617) (lf 1134992877333479452) (lf 123708011454617) (lf 123708011454617)) (node (lf 9150449853405299277976) (lf 756690504137375772) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010313297) (lf 15570722920) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 7600842271574514024582) (lf 3195157) (lf 8560181059691454447664) (lf 7600842271574514024582)) (node (lf 1384489) (lf 102263910105146) (lf 1384489) (lf 1384489)) (node (lf 9298023808194401697948) (lf 8486285987109820284958) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9076843046387410583718) (lf 1062971569863491678) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14429642899) (lf 3375425) (lf 14429642899) (lf 14429642899)) (node (lf 846773498580123812) (lf 1035913685866692636) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15302557828) (lf 783720897994670124) (lf 15302557828) (lf 15302557828)) (node (lf 16040960233) (lf 84672327663636) (lf 16040960233) (lf 16040960233))) (node (node (lf 18144022454287) (lf 3187075) (lf 18144022454287) (lf 18144022454287)) (node (lf 417827) (lf 1135023663994601556) (lf 417827) (lf 417827)) (node (lf 14430134423) (lf 1144016568389795898) (lf 14430134423) (lf 14430134423)) (node (lf 16443547861) (lf 127555160834096) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1543626759) (lf 70927023808577) (lf 6936741468317866606618) (lf 1543626759)) (node (lf 15235113123) (lf 1144001176099864606) (lf 15235113123) (lf 15235113123)) (node (lf 7010609527555859234970) (lf 9150359765465805717532) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6913040483) (lf 1071955127135223822) (lf 6913040483) (lf 6913040483))) (node (node (lf 1204243) (lf 3408159) (lf 1062971565098647644) (lf 1204243)) (node (lf 97318121808009) (lf 1144019867797536832) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953575599) (lf 6862963506918730334248) (lf 12953575599) (lf 12953575599)) (node (lf 13282196222757367775272) (lf 108860778528776) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10268893321) (lf 3260753) (lf 10268893321) (lf 10268893321)) (node (lf 91277957943849737030778894) (lf 837761899331797032) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12101532530700077023240) (lf 864785691287486508) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15638077617) (lf 93468823470106) (lf 15638077617) (lf 15638077617))) (node (node (lf 122606352326807) (lf 83572548526104) (lf 122606352326807) (lf 122606352326807)) (node (lf 134702859460773) (lf 7084252369413516525592) (lf 134702859460773) (lf 134702859460773)) (node (lf 123159665344664) (lf 1035951066443415624) (lf 123159665344664) (lf 123159665344664)) (node (lf 13872528070710259417144) (lf 129755660517446) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 9740205143286557491204) (lf 141304224751841) (lf 8560081971703559094304) (lf 9740205143286557491204)) (node (lf 95119098552483) (lf 810742500255236140) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738221977645) (lf 8265006121918684200988) (lf 35738221977645) (lf 35738221977645)) (node (lf 13134604255219359170596) (lf 936847139790258212) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 46731190542357) (lf 3506473) (lf 46731190542357) (lf 46731190542357)) (node (lf 1342097980676988962) (lf 1144031962425442390) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 35737953509409) (lf 8264952085320225423400) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906726059) (lf 7674539163777948139528) (lf 15906726059) (lf 15906726059))) (node (node (lf 120407194837147) (lf 3490145) (lf 120407194837147) (lf 120407194837147)) (node (lf 8781442908838841073806) (lf 1026915282704957484) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14966972615) (lf 9371909854331165917228) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 10738171936) (lf 2023669) (lf 2023669))) (node (node (lf 18144022470681) (lf 138548129915004) (lf 18144022470681) (lf 18144022470681)) (node (lf 2023609) (lf 8412471985918548705304) (lf 2023609) (lf 2023609)) (node (lf 8389369885) (lf 9372081032898448162936) (lf 8389369885) (lf 8389369885)) (node (lf 17114816747) (lf 130856782774366) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1171595) (lf 3514795) (lf 8191201135623248773156) (lf 1171595)) (node (lf 8412526040113757855876) (lf 1035923581135798318) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100906021045) (lf 9150593952646429409308) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906676901) (lf 1112511165563125808) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136348821) (lf 3326257) (lf 117110136348821) (lf 117110136348821)) (node (lf 59926403964965) (lf 702645114417414168) (lf 59926403964965) (lf 59926403964965)) (node (lf 106115557105825) (lf 8265096200508301541416) (lf 106115557105825) (lf 106115557105825)) (node (lf 139104127590573) (lf 9445804897225986129928) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 33537319477269) (lf 3211631) (lf 33537319477269) (lf 33537319477269)) (node (lf 106114751783081) (lf 102264245649466) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 8486529190285791756334) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 140748495257636) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521357631633) (lf 1116976279800709144) (lf 88521357631633) (lf 88521357631633)) (node (lf 4362543145) (lf 9150593950447406153752) (lf 4362543145) (lf 4362543145)) (node (lf 140202699612319) (lf 16577232932) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224768189) (lf 792711605917188110) (lf 141304224768189) (lf 141304224768189)))))))
set_option maxRecDepth 524288 in
private def p32444 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c453882d10f61c644918a7b06da139286dc411083a105c1fa83d907ae1eb4041808113da2a2454785af15162a4402d8847108207c454c8a9b026e1f5c4518447105a220c54387190e2624241ce84a914e62a541418a4f8f520f52525c3d907ae020c0408aa1088e1f8c3ee8adf10762b722ccc2b10106020452b87ad232e294486d8a4922c621043c88a5b0f961f5c1eb83d907ea1074208882f105a111c4f38a450bc61c643898a4703e20e6c5218a5509521ea41438599149e16ac3008a4d14460384086813307aa43e445145998f52043c1ea890f10fe252c2cc85231495436e8cb8a510f5a020c040801f002e105c3e587610ece1df43c987910f2a1e5c5298a59149a291441c839b14b6130c417882d088e178c38c8713148e295414e87d10f5218fc1f9810b0b46293c2ba90ff21b5465e00b80110b7616d42d789e700f22934527810f232e27128ccc2990e2a1a828cbc07f0ae202dc05c81dd0442083410b8367071e29245118a071482100425680df08ca04cc2729195914e265c491519389861f5c8c3882ea323020c0408a21147e2a14538918d1559463e2488196a2e3274c4df801d002227040829170a31b054c22c903f85b640fa8c5c405056a04dc46e898b1151462600e80170b4606fc09351878a96151c040807f003e005c0088607225e081c0e851858f420f2276dc081003a0044244810703293b66040807f1d9e3b6c0d58ed8a30716ec4ee5181829201e28bfc5ab0a3145f62d98606a2f702dc4e751798b6a14628bbc01122eb16dc28c5173824e0fca8b8c0df1d6145be14e83f2a29b3c7c79081771e5d3cfe0b98eb2856345341588f3ea2ab21fc4554f3fa2aa2a02158c2b122aa3cfa8b6caf9088a2aa28b5c60103b545a6572854b0a8e2aec89a88470f5e2be43eb882b105a133c3034f3f8e6600441b085190cf2199433a858f0b123cfc4ee838f072a29b455d82db155245a457d883b15f21f744045169874a1ebc3f1877a9e7f45a452b808301023dac7c78f891e4a3cfc18482490fde05ec7c18a9715f2125c50e516993ba0e3c5364a6994d2092c1248a9294d329a41278a5ea2cf2adc1258a62a2cb0e8c1e25159802214621e4c3a307910ac68a6854b0a8e020403f91590e520ac402b915514ae2b244ee8a8100b615c405a89ff15ca086c1028211157644d451d8a1d06da211c3d78af90fae20ac4168607099216b45548ad102a6175c822516394b229244238a50a2c327e4500884713e1457602d89be85634554158453f828a01e2158d15d22b21cc42b686a50106295c5798ac90dae2a04141853f14da0da415889399eda3e0446fc2ff1f410ac652b8a8114da0da414180830102007c008824304ea0ac41d188d7110623b448888df12720b6c554843f088a435425e8af915f620ec55d493981063e0246fca6d1502237c50e849708fa122457c8aa915761f4486e48df88920e8c5368a8102e2237c57c8939157611cc55484b122bf0b6c86bc7d1084f0e74213493995f2020426984ab1076128457d87e321ad237e540808308fe2aa446cc2db1f0114fe0418323064211241218271152e0e6c1fc82b311b2237c43c887f120624e41d983b10a7e1e2c3c7852315f22b4456d84990b5a287406e89fea2bb456439886c90d862a048af915d15ca15c44ee515f95da295c00f801104f229b412583691ed94576041801f00220c8c190827b090e125455d914f908e2be28a6d14f229a1ca48ac515b80b627428acd15522b2454c4ee515980fe005c00889dd22af01e405c51558d9e0d828a9c07f0172052405d515192da26bc451514f810601fc1af914d86c20e1c36789dc86c3004428d435f86be0f9c1b0514b8dbe4526041823905d90f0e1d183c29027204c3b0880e888b0e943ee8444a28f1dbc3415145874a10fa8a1c79b1021450625584ed07aa44fe87c891e8a271ec414a864b0d39143e28983d90a1d44f66788ceb107a33b289dcd43107e359242dc85b098620ba89cc41905a925d62d0852c90eb21d44ba5137932e243289acafb15ca210455d51338826106411548f3931623ca898c2910d410b4616883db05ad44be08b81150c0e152c011409b80fe026a896c6ad0d722952895c2992253190c34e512794961abc563512594d61abc52050d980fe026404d807700ea048c265841921b1448e29c910691cb267c471486f90de239416f5121833e447e0218088a23b15e43bd511b8f321dea88cc02905520182474c87511d1445e0459115a1ca0b7a889c9a111c9444601d808aa21f010c886c3350115442e04590e5a1ca2392884c5cd0a9d441e01e8060a20b0cbc16f42cb859601da881c419059d440620a8510a1ff1d744a389a9131924ae4cf892aa1fb23444d08886a1f70f5448090f9935e242287bc2bf00ed43d6349852ea1e704b40fa50f1802a146a877c043011543b64cf8890a1d704ec1f950e9933e22b2873c8af21cb268444948d3931e234a871c55d013543862a28572a1bf0f3c1e884e88f1317543c487f892bf25844af50dd89520e7416d844d084d436e2ba8594a1b31ec414883f2a1af1ebc2648447105a0b64381833ca1ab13243f1844284df15a404f426184c209bc01150d3895a07a427650d185321a8a867c2910d3943361fb839b04a2117c1d950cb87ee112c27350c98c7e1a323dbc7a50f6d) (ReplayFast.packedGroup 6 0x147a84fc0111d0b1be428f446f8f362b2440485230d621c9484f43f9843627721d8c41d05621664525916b0b8a10742cc8a4b056245ac1d88a1d13fe2b940ee8a9701020074008846f14760434742919f1576211c2568af90fae0fe40cc880d0b22041a1fcc3f908921264536836f09ca248c43d88a722da04da742d19f226911be1008e84876327fc0ee8a9707f205c406e846f0762240c43c88a50266043c08689dd15b628ec1058e85a26a1bfe2678e84876311241fc839b01060ec41da82430492093c3c58a6d15da2be424786ff045a46861c78320a2d7077454b83f9073645ac50e91a313fe037423784492342229443c890307620ed41218249049e1df43c58a6d15da2be437f91471011468609c916d80b62b22237ca1d152e020c04091a108de11548b651a3843a27728d0ca1d152e007400889ff02060374794519f842a27728cec79d101945ae10b89dc91032204493508f872a02ea811c1731e8d292e5259158949f265c4534a4b874610742cc82b10a8e020c040801700221e8c52585b70b5227fc564852d00f22b6c087805b0f562a7c5798a4f211e3b1c8118aa922bf12f421f508f80b61e8c2398aa91d8e408e3d886b715da46647718a8107ce457a527c41d0562166452585a915b62b242a380170a5a00442db807913fe016c54f8af30f621eac08787a3003e2aec5278afb107612bc57c919915020a0c1b6908f101a202424a86f914da2bb413c824b2045423e3d884050ede1f7434f8aa907b60e741ea89091106228c46b8135055a034c12183c8949f107415885990b522b6c5648547002e14b400885b700f227fc02d8a9f15e61ec45278713105a1dbc34d4a4f8f620f9c5634a4b8f460e8c20e859915ca292c56d87b30b5a15dc56489ff00b6293c55d9135108e07c457c87d70ef6423c26684cf150228ec141836d021a462c35886b715e6190c576508f80b61ecc742882d14761c4c38c810d15e62a0414286b106da462a527c599083a292c56d85ad13fe1014564805b0f662b943d183a30562102c7378af910722bec26190ff0fc62aa47428a3b021a079c09b88a31106242452788310e261c645798a810f52457a527c7e315523a1451d84b3073a1dbc3d985a10b46209c34d83f315e60a045274e85810201fc091916a9cdf102c3d183a3003e00448474a4b883a2b941d1854b0a8e020c040859314960fac3b487af088e181457d9135155220e42f28af91cde392424584231d0941563eb880c9497107457287a307461664158801f0022292c205905515f620e457c908f89160f1440986f90dfa09e282ac7ab0f46020c03f84c3211e27fc0879055105a1f8c554915f15020e141af515f873a101420583a3050612c41ea89091216220c43c88a31226457c28683c703ba466e0698132a0ab27fc57280830e322a048cd848b090e12242398af914da2874554836905b607b42ed908709fe41528cdc40b0f460e8c2c783c6a2bf12c4224848b090e2be48af8a6ca11f130c20585930f460e8c2a38083002e03f48c383c7159214b4418848708e61c4c38c8a6d15522bcc54082db0a461ac48474a4b8b262b943d183a30a8e020c00b8abb226a45a442387130e322be4579853315021f5c142836d0956292c8cd89ff01fa0f1c564849508fe148c3588a6d15520b6c847519b8b2604a42e2515d8e4a2022525c3ff0f56164c57283a30a96151c041808100fe0f641ee840f088e20bc4ff8aa90c0e043c0f8839d03a20f544848883123e139422789dd03fe287220ec5990562151c00b80110f5a292c2c9841d1df645642dc87950b6a14b454589ed00f21f2c548805b07b6105c54f8a89152a21043508713153544fe3eb88089df71eb43cb84110f9510763d682b1002210743e587930f2a147a779c71313f93bae53c81329da71be44044a79a2de229220ec41d082e0f6c1ec83d70756292c3d585930f5a16641588547003e005c00880790a5a45642da915d021e29e402d8a9f1da62ae4771827b227e2ada769c05b0a8e005c29683dd07b60f642a5808100fe3bcc30281db1da63b8c571884115ed3b8e321869e9da70eac00f801104f63b4c35b8af110822b82769c08100fe3b4c7718efb1dd606ac1278a36a32f190c28d513f849e408a779c3db07b20f5c1fc839b010602045638ae303e2211c09b8af511461f5c4418447105a24245538719095229fc14183d4958f1c4c3504a9f8d62148c7794a7987f20e6c0418081155e2b0c423884103e22b2c56687d7088e20b454f87130e3212a42258ac714f20a141b683d5227e13928aec5930a8e005c2968083010227c48b089f913e6210450187d7088e20b44f787130e3227f44f586b10a460db4779909f211e457416d838f13d145e6490916f9352240a86dc3dd07b2020403f81d10c5a076a56cc7e3105d2b061fc839b05520a8c87d83b694f7220c48483d4949700448bc82b10f5a458c3e590db07a60f44208841d082e0fd41ec859922b216ac5478ab313ee2b5c5608a4b108e21040f8805b08962b7456f87d7105a1c643898a7b15b20db435884e5056a248c46dc99711b5458e3c98360a0471adc7755021a046187c81050ff803e005c416882f0e321c4c2d1916ea1b71eb42cc83d907ea105c20e90db22b216ac2da8ac1156627dc5258ad700b612a42258847108207c456e8adf026e)) (q (ReplayFast.packedGroup 6 0x299c2038ef323ba477c8c984c323a60e3453e828321f60c8c18f850b0df6102c13d50fb95ce1dfc8c987a50892121c2468475234e285c551839b01ba12c487d83b4a3bf299c77989f914a2007c00e80110fae1bf44078809235e46b43cc8a91142e040c13d8ae101ba093c7914ef3a3ae2ba48f591be94bf23641588843107a477c8f68a5f239e3bcc538848f236d47b652c8a4123d7123c8f4c6fd1025297e8ef84c30562210c46c87a5010602042038a5f14de28048e98a830506299489291e923d6228c441890907aa12c455583a508ea10fa8f5c081026e04d40ee81ed01a6065450f51e9810602041cc839b073a469c5558487087d449602d8aca94cb043c0868add0dfe28f252fd1df09861ebc3eb882d11b20ac43da801f003a00443898a650b821e6c737880d101246b424786f90e3e040c50489e9224a09d452f8a6901ba4092532d1df09861ebc3eb882d0e262364158807f002e004437f91e914ca1e6c406880900f2123c39287230172271a8f4c4c30f5e0e8c20590fe94cb020400f801d0022041c8f4881303321bf437c871f14ca2824892827514be29a40719024a3d302048d68479091e29945048a61144a297c8f3c0e30bae054c80d51df8562212441e88d90f6a0074008919314c6292455f86fd080e1f5c4078809093246bc3cd81030b82405c37f822691b30ac446c91bf23be479655f884915d1477e15888d923261f5c4b78a5113f22ad48ef836f080e1e948d48a910f3a2034404844908fe125c37c8aa3142e2b8425481eb0f0213943de91e3924647864cb8994a353117c8d2496f8562464c3eb82f5010602044248a4912de2a2472191a50892114c2228a9c9c871ebc35286af0d6a2ae455b8aeb8e26190c34e83e7105925be20387d70f5e1e942a5854707461e7440486ed0df2459c55b86b50f021ef44c9887912ce196c31e863f0ef62ae4389882d1056133c2cd860691b30ac4575896f23ae47844218e43091211cc20588d9143d390e8eb91d31506130c3d791a9080e2bac22491a71c860e6c3c28249234a287c1d986af08ee240457a8aab11061c4c16d84b1122220b43e68426a3c30ac44b791a915d611248f091a723be46928f0d1d7091211cc20588d9142d477e35c8ac2a3bb043c0868ad70dfe28d28ebcef315d220dc5734ef3908620f457e48d9a352020c779884314022aac0f691d315060b6c46c84ff1ea9474e041807f070a46f2779c4c3010601fc5518ef309fe23648de8a7c91b3020c1b488d8a397007c00b87130e320a72779d1d30a21390e0b891a915d6112417a801f003a004413a8103234e128c8e58ef3097a1ebc3f1882c92df0ac4575844905ea007c00e80110922122c23c82750206390c8e587af09861f5c4b7882d141e3bcc54351cb80220074081903f23ae20f44fc91cb1521475e5018a9b239703741248f22a07f285c41e8a2092df004400e81030f5e130c3eb882d12de469477986af0e26286a4b7c703080e1e943898719152a29cc357828506d20b6c258833d11da23c4441887b132225bc3de87510d193bce12491a50d5e3c8c06e8ef29c87004400e82b115d61244245810308f2279c5288a07148a20f406e8a5b213e130c3eb84fb1c852bae17a8081003e00448af903f108620f45758a59148e296c40987d723961be4406819904f2294c3ce8a07148a11648eac2511edd2bae81f8843107a457c8ea8aab155a130c57551d585ea40fc421883d003e00448ea91d909862bac50f845923b6142c205827523ae469a8edc39513bd2bae3d782f5003e004440987d70df2203441682790f3a1c4c38f8a691ef21abc35a8aeaa3b30bd400f801114422bf422c88130df209e4578824b1edd47560408197042a27840408197042a06644ef91cb803a00443eb880d0f361e74083503fa3aa472c8af8aa30106020450b845923a64764205850b098212fc51a8a7d02a640fa8ecca5105ea007c00882751522475e1248f6ea3ab143c8e9c39513ad47461ca89e0a39f20f41c68a70a35b124424c91aca39b079c51651cb842a275a8e4c137238f45544cd43cb87460f2a8e2c9e713da27bc22991a50df21ad44fd51c393b2272c4e686b52383114c8d251bf907a20fc55a51bd8e320d7a721c083003e005c4f38a47148a296c50387af105e037441691890e261c6414e8a4307e60b6c721515f810602041d2915ea3770ad43de91b991ba262c4cc51b7810646dc53851b18746102c1e3516da36245b28dbc6fd064546d61c68a08a3670e344f451b1907a212455f8a630fae1bf440550178892020403f8a8914c62afc4f88a1107361e1424180dd03da2a741da90171206054c43c8a2d114a133c0e8810b026546be2458495235b298c4248a66a357054c16d9036a35329444218a58a34f2a444218a98a34b101c3d2839b0f0a09248d1c7bd0766467e8b78992a32745b45738845156945b642188491579408e08b8a4b899e07422ccc117083b13040e841d383a60fa40eb42b1883a292c54b8081056245642cc8195143a427c06e89ff0b6e2b94811916b9ebe45360bd8f3aa04702043119022a13f02048a645998b1e45621d8c7af23250ac600883b1056211be2d6851885630ec420e82b10b32292c8b58ae50a8e005c0088adb07f22aec89a9169108e2be438987190fae2bcc2998a8106da11bc84f88090f32) (ReplayFast.packedGroup 6 0x5c2d4852d155e2acc35c805b021e04dc45188ab110621fc484894513361ef43a987550f0216542cb8ab71032148c1ea8ab905021ec43618ee28b8723640f585c30b1e00740088105042e273a2e1c8d904460ac400e8011107e163c082821713c107ae11188d9056207ac2c78081003a00440828107092e065a0f5c08100fe005c00881eb13e217d451681d30c5201e48bd41eb8102065441f8a03144207ac2e14223856223641118ff890b7279c00e80110922122c407ca07148a040c8ef45f58102065450881df0b8745ac84f4397951a47cc506433b9422125c54442238fae1ebc00f801d00220cec0ee862d0c6e216c417882b094e132426784cd0e061c4c2e1880f0bea0e5c3ce8799144628b451c8a2b146228a40838a3704f61abc22580e12352093c512901f09321bf4111480f8f4a279c4f889eb13ea27f4203828306da1e0c35787bd13222654441887b12da248c86484e513f61124346c6f910250e5e31b85c30e0607743d2801d0022102408685f50f3a1e6408383971486293452a8a53148a0384143863f0d4e04cc8a8868c872f007c3ce80110f3209ec3be8409152a0e5c4078223042e12648e189c68447020c11191a109350e5e1cd87990f3a1df404086fd100e29a40cc839701ba3c8a2fac5c300223a1440445c38a8e01fc00b80110f3616a440480790a5a1c9438f80b913a227544e289bf13b6016c54f433b8fae020400b801123de29fc19d877d0f021e1440688090df22adc5298a3713f62a4c0f2849708fe01e45628a19154a016c0a98edc872f101c3d28a0b14360a0c3579124867729fc8f787d70f5e1ed43d2808300fe243c25384c9099a170c41585e30c5217d44fb89e71492291c5218a23081243ec1ce81e50676220c4518991026e1ef402b86a5016e1d2c3a186fd072d0cee45e8909036a0f5419b833b20b127de3eb87af0f6a243c2e1882b0bea18a426684c9094e29fc8f787a5080e28cc71787bd1322220c4848e4b13ca27ac4fb828302260f52725c7d70f5e20ac2fa91ef21f6392a2e1c3e90fae1ebc2a3801710521c4c31d87230a5e20243b2879b0b4e170a725c407099a129c8f787d70f5e1e9403f882b0c5238bc3de89911336220c43f890911560f541418a77144e079409b8057016e2722717c6a50d721ad43a186f9158928ce041807f07360e7454e89ef14ea28ac543836d03ca1e747268e4b1c5e202419c87251cb5243e53f91ef0fae1ebc3d291dd105a20bc38187130e32178c31485f5121e102487d912914660e6c1ce8a95153a29d4515879d06da079440487251c9944a6040807f1492291c5218a2314aa0e7425481e5050e0f54484890d110621ec45188c1026e04cc0d9805701a6054c05b8195138129fe8f787d70fd61ebc3d2807f0986216c8e991dd105a178c31485f50e061c4c487840921f6252c53f91ed148e290c52a82db073a12c414383d5121a21ec478833d06ce02ec4e24a7f8f5e216c2fa91d3098647742f1882d0e26243c87d84090e0628cc1cc839b22e6102c54a4a338f4a28cc53f8aa7050612c41ea8909110626443de86b9224d28ce3d286af050a1ef44c88883121225144b683d50d1a1d642ca8aa1096628ca54ac7a514e62a54543828309621abc1ce912587aa1ef4484908f935e26424a5c77d0f021e14406880909161be4549490f8f4a279c4f289eb13fa27bc4fb8407050612c4357839d02260f54484890f110621fc4c8894b0f7a1d4c2ca4ff99ff223641589157211e44a452c8a01157a0dbc8fd912523f2101c53287af0f4a04dc8c588a3114e1a9435786b5110621ec57a8aef1212248c389915b22562a0a8fdc1dd03ca47bc51e51f9810601fc140828505062bd454191bb8e2613341b251298562020c03f88450efe29244f891f922ce44a41b38369237a29da8b3c05b155d44a620387a50f7a266443e88dd0f5e46ec15b8281050a459c55c86c30e2644a28fcca490d722aba8ddc4070f4a46ea8abc2b122ae47de4ef8845139d47d64c588dca3e3020c03f837d2379456e04084ab050613941ea844907320e7486a8aaaa2af236403f8017002215c41c79156a11f298c4228a6e9ff3236403f915b1ff2423c4e34ff991b23fe48f891d3139147c603f908f844215c48474ff991b20ac47fc91f1044201fc00b801100f20e5405a51f381be427a8f8c4c323ba10243d289c513be27343bf845b0fa20b6c25884271222220c4c887bd0d7227428f7c08100fe17e40e951738f5e007400b882d105e43fc8e585f922e54776041808120770e943f184469ff3456c26188d923a627ac8d389e913ce0da47fc8395137d3fe64f489e7010201fc00f80110a22102c86d827513da27941248ff920a2067c81d515b91b201fc00b801105ea456c8d991a700f202d44df51a7844226fa8add1a711b20ac4008801d090e12340818475098602048e9838d23ba456c28890db23de2a1c5148a0d03be054c79d51ef88121e941cd878523be282c5078a05050612c408683d51212220c4c887bd23d71ae450951df81ba427a8adc011003a040c00b862d0442083c03989c11396270c06e915b1db14776008801d0206291450380dd213e08844e251a78986297c205838d0a1543ee087810d1465297e041838d0646020c00f8011071a1bec13d831e91b30ac4041801f0022236452f8a5113f2))) (q (q (ReplayFast.packedGroup 6 0x25b42d68ab10fae29247218083003e00441088a11121e25bc531838f0dfa0c8c1908809235e19dc13d496d9492101c3eb87af03ba1e942a585471566273c1088205142228b430385e7022620bc25384c9099a2a7453b839d02a60a0c4a2c1b307aa44dc460490f8bae3f4a454d1bf23c90cee03981430f9a042c158880f0426086c10388a9089211e424789c1128a050c2d6890f13a2272c19d89c6915301cc103821302961f3408582b1115240fc26187d70ea62032454c07304361f3408582b1115225161d8894393ae20f44f048a9a2be01cc10387cd0286203c08585ad102622a4487c08114a229345228a2323ce291a46cc2f5239e3bca454c081003e004437c86fd04f629a47b78f2310b705e40c28f468f9b042c03982b12326475c3e6881909861ebc20a885b027a22948c3882f10621dcc8e583f2914b0044237485b8986477420a80110a1a14441c684a301be03f428c4819942e210c50f40df81be427a3e6c2b10216464c03980810022084c0ca80f70a311d4e3d7854b0a8e1d843b3882f21fe181a2e1c4c923b90cee35c91a4856f0e6c1da42238f5e1f5c41541df8f5e1f5c41587231011064e0f089ce826b26a44a1410ba2ee01ca06fc08122d6020440c4073856201fc00b801111b2088c039810b0812077c09a883f106e2af452c8193143e037c2d4807915962b7402d86b9021e3ac406e833b153204dc20587a311520f2443e824311ba0adc1b389df04420e5e2b880ba81bf064c50f8ad301be427c11089de832702041cb4135821610243d28081002e004452d8afd108a1dfc55f81930b5204d403c8acd15be016c35c810f0f7a266c43f88ab026e077419d819514410cee0408f3e83272b5419d80e101be2a6c0c98a208677020419d83978432065219dcad515fa020403f8a210bba427c80d8fef0c5a083c81a81ab147d064e04082190912064a0efc2b1044601cc08588d9003a004406981df14b62bf4422877f157e0cec09a8105043212248e8850e826b10243d285a9159a2b7c02d86b9021e1ef48e381348677020400e801102062a6c10c8197159a112424686b903d7469453841df8562088c039810b11b2020400e8011107e20dc55e8a5903be2a640818219032e2b2c224848d0d72469453741df803a00440ef8105043212248ed850e83bf296406984090f4a005c00885a900f22b2c56e805b0d72043c7638135114622ac441887f128a266c3de87530f02165c57785230d862bd2085ca01106e280a039c8d90562007400881eb040601cc0ef810b0205077e40791a713da279c4f986b903be112424791a513d1077e8af850f102647148d9407391b207ac101822305621e94204807303be203c19d81dd0442083c4e58785138a27044f089c301ba12ec0868ac10266471c3de433b91b207ac10180730b86077c407833b23be0e5a2e1c05700fe27042b880b6867707ac0ef880f00e6236410185850b86016c54591df1425077e46c81eb0406007400881df0205080e10c87cc83bf07ac46c801d0022077c10c810a83bf07ac00e80110f9a042e737810480e70ac420481eb11b20074008807304061f3408580d30206041409a848b081616a428684c121f5042e46c81eb0562102403982030f9a020403f880f03be04d4085810d213e107450241df91b207ac158840900e6080c3e68223010201fc0ef90db09820744286810b0892123c42d8137067620660b981811e8d0cee5068a0923d646920efc4090a96151c0ef8a0d01c228542d4860f138215c431d41df81ba28a408681df026d080e0ee8219041e04e409b80d3021a203c50280dd145101ce15881eb11b2005c00888a510f2240c101858506760864110807322e10cee2c2801d00221f34082880f0f0610242c283970736477c0708a07076a0edc2248249236a143a101c1eb04060cec3e6801d0022041450a880f23be2a32407c3a30916102c3ce83c68677080c2e182b103d6088c46c87cd067628842c78e6f23be2a6a19dc33b0f9b02048c7433b9cde22ac43f899b08121e9419d8a0d14261e1435c87bc867716a4455887f1336228c441894508121e94040807f003a0044737810323be2a3c545810f0d721ef43a9833b0b2a178c0e945c383d6020400e8011149a216c7378197101d080e0f588d90442271446c81eb04460ac400b8011044201cc10782190c5a22ac43f899b1146220c4a284090f4a007410185c30f7a1ae44e98e6f151628bc509810301ba3b622e1c20f04321e9400e80110ea61df43c2833b020a2a3424591b0867716a473790fb14522a3c2f5859484072b543e68e6f0f0a2a6a0f5c22311b20ac43d28017002207ac0ee833b107e100c52d8a0304062b542d48079159a2b7c35c805b021e04dc45187cd11061d4c3c089450b2e2bc42918af70d863b1a101c40303ba1e0c2e187cd027204dc06f810d1442080c51f47cd8f4a22ac43f899b0f7a17d635c8acc8b87016c566433b8b8623640f5863703ba088c1588abf13e229242fa8ab10676459c3c184090f4a1f3409c8ab711561ad443f899b0f790cee04080df0676066450847cd8f0610243d287990df2204c40484490f9a1f7454e839d096a0cec09c88a3114a22ac441887910fe2444481899b084e0ed43de8a890d4a1abc24a87431572298c38a82db14ed0cee06f80e1067517d620487a50a8e) (ReplayFast.packedGroup 6 0x1ebc1d1879d10f61dec37c864e91bb01cc28685f50e26170c454839d0fae0cf40858449093621e68d6894310f1220e039833d07261d4a43dc7d70f3a202243cc87b10922adc5448879157121ee5488ae115c621e63c282510d4e07aa272c0730a1a17d4040807f0dfe21e21fcca171092284219ec0730a1a020403f83f90bea0cf42e188a909ca28ec37f84cf10f3074408b85c489cb01cc2868ae507f22aec0f4833d00fe020c2fa836515021f5c08584e514da1bf424a849910fa1e6c40444e581060dac16d90530726277219ec0730a1a01fc04183f90bea0d9454087d71576042c224808103ba237424b849508fe287453688a906d60b6c19e8a3b0452054c1c9903c867b0b6c55d836b095617d43d786ff099e45a456d882f0e061c4c3d585e315e60a1c19e88ed11de23c4441887910f6247c489894909ca43741e787570b292376039850d07f22aec03f80830bea0d9454084ab0fae0d840858449152e0e6c1fb890311ba1bfc267916915b6477438987ab09362bcc37e838906420a1c121826915da1e341d98901110624241ea810f13fe08144ee490395760fdc0ee84ab0bea1f5c2248499090a29b4454836b09ca247c490888310f2244448190dd0e9e433457689438f323b4a46eca3b152e17d43d78ae500e6152c2a380830102287446c8227045210640a4839305aa0f8c1f38447105e22a430385ad23ce2b421fcc0730a1a042c209839108f2123c248848b155229b450e83f91286237457d8ae50a96151c0418511098212fc3058a3b150217a40f182db20ad250e54b8a1d0826007400889ff020603744b6894312df1304288496d95f62b942a585470102182c51d85e902a640721fcc50d152e28741c884130106020403f836509862a0428882db11b20fe44ff80dd2032054c51d8943841627720f5c1eb121f1e941fe91a291bb086c46e436186c201ca46ec94313b9236600e80110286040a1b0c6d106c1235e81f8a1c8d1b12cc3d28409021a04dc45188ab110621fc45e899b03661ef40a9878514190d962668719051a0d92286c7ad08361e44346410b80e6042c28686d51df51436085879d20aa1432454caa9153a2124551450d821601cc1d1840d0f3a0f1413283c70102020c22285f50722143c2858143098212fc28680ff0b8d14362a3854b0c16020c04091911152143481f883d14ce28d48c68a7c91532aa441e8aa28a1b02045368ae51476287422c850c82170044085851890fb0074008810901be285c508884914391d4e4eb8849139d17d64549134821701cc040801f002e00443cd810b101a204c0cc81970ed21f5c07b87530bea22a420982150df21bf41c8827d0a160f9c03a82cc8ea71d4c03945f58102020c222854b0a8e007c0088ae515522a5c57d9135040228ec30586f90dfa17a45768a6d04fa0944229907e82171e6c0408083088a042c82a80730bea44d4407c7ad0ea7106c34645f580e6104c2fa87ad0d1b1b543e545f58826152c2a3808115ca2aa454b8a1d15f611541c8850b098228ec305850d8bd2054c82543b180221f2c125c6710a35042e3cd824b00e6203440987d7207e042c548883d1535042e0408083088a007c008810b107a2ab41c886f90dfa11548db827d23aa2bc2085c0810106111400f801115461154085424ba0aa22a20f5ca9110922a22085c6f90dfa09f457091d514cd01ce04180810562042c3e6833b049621242fa8073115229243eb81eb088a2a748ce8a890a1a28441d884550f3646948b6450d8102065a1d8cab1151200740088a11021211542eb80e3206107ae3e682b1021601cc454824b109229242fa81eb151225bc8d741eb8892101c3d2808307361e148d287bd14c6264c37e887912060ecc1218321071e273a039c5f50562092c41e833b0f9a1fac0858073010602041d88a5b03d6203c24580f5088a143c55691d9239d07ae41e8a5b0a1a2a6c224848f03d517d6158824b109220f419d87cd021601cc34683b10bea296a1d8c4150f5e0ec426187d70dfe20b4288875322b914360418081088a1432346c8a914921f5c721450d907a020c00f8011082a143c28684c3097e296c54d8aad239e2a1452f845304920b6c13a907284971f3408582b1003e0044528824b0d1a235c35286af0d6a2b8c57086430f321be43418275091e297a346c10b056201cc3e6833b14a2092c43e8415003e00441d1879d0916143c1e288d90d1a09e246bca511522235c8af8a5f1546470453348d78892123c8d28a6690fb1054261850d15861124247848b0d72299c8d28a9084970ac40858a51080e1f3403987a5010622a455a87d712da27dc501890f0f7a266443e88dd055e090c1258a912352299c37e8321071e275a125c24307461e7420783c5235e092c46b490f8efa1e0446bced315c10cee3e6810b00e60ac43d2814b02860cec45487d7121e294455a840712da27dc5018a130eaa1df43c1878513da2b3c54882050b5a0f2451a8ad7048612b408982af07aa43e446b4a1394061f5c4fb840703ba1e9404180810f7a26544eb887b042208144918a17146a12b42728449089e11145514a0386da0dbc53e91f114cd27de3d786a50d5e1ad45718aeb15c127d63ce83c893db243c08589d692db020c03f8281050a0a0c57191bb14f9243e158833b1092273c1588849067601cc08587cd1152)) (q (ReplayFast.packedGroup 6 0x11443e8874314461e240a98a070422279c20084e91246247c4cb89af121a24442138329065a39041fc83d48f130204041807f1fea0cb48204743810601fc0ff820d140e29442ed900d065a42521fcc10d02a6279c1088a06876b29641b68a8286cb020c03f91bc84070dbc1b689c723e227220d7c1af04060ed42e1807f01060d9421287af13ae277c4e688470e860fe43e889dd0daa106c77d87cb13961e541fb89d309d21e24493892913550ed610181af0b8601fc0418365084a1ebc4ef89cd0e860e741fc89dd0daa106c2da85bb0b5e3bec3e589d3137e27544e5877d0802043c0708eeb07691d0e4228742840706bc03f808306ca134c00b854703ba007c8f7887f0b6216ec29682030a8e005c296808300fe27444e489d513b6277429191f7214242441969008803f0774040801f0022005c2a3807f1152074c30084cf03a244bc4eb81f1137d22a64e181e913ad21fe4e181e5137d1a360a280748a9b265c48241af835e1b543d7841b22c61f2a1fcc4510a990f1607082b6835f170c03f808306ca10940d78aa915f20e7422887d1066e21fc4238ae50ae20f141fc80b913fe083410b8057080228ec50e810d02a61a3409b4883935e244243fc33700fe020c1b28a810022005c2a3887d10fe40147fe832f202a1c4c441900b159214bc804853520261b4428d4883802e151c03f80af0e522b242978ed7202614e4804487f866e01fc04183651502170c554842510fe4234213836b066a244c53690991352248427483f708022a5c4ff826522a61c8c190487f865a3e9243ec08300fe3fdc82d832d20c10cde03f81dd017602d42b8807115ca07c44ff41af80fe020c1b284d30b8606bc05d80b50ae201c48c985c50dfe0cdc43c89f910f707a44f2487983ca07c451a475395ce07c45004337884a020c03f8ff720b641843a1832d150506be20187a50b8601fc0418365084a07740d78337015e1d0c5558acb0a9a13a44918997132a1efc3dd86a50d661e141688aef04da2a622a6c0830892112c2268a990a9a29ba3a1c4030f4a020c3bf87bb132a265c49184e9089211442318467150e29842a6c265063d109625484ab14e90cde0d781dd0806170c03f91530172015c19b89951336265c4b08923115610944f78a010952114427444258b8604dc08790df14ca04342288aa10dfe28aa19bc7a50f7e1eec352877f0e962b2c38986ad15e906be0ee84030f4a01fc041836509a6170c422919315562a0c31b83c5041a085c1ce84a90172280451e8a1f00ae29940a9844f026e228c4d78909117a24441ea81af066e10920efc1df22b1064e4e0819313850fe61c980ba878b0e4c2b8915284071ebc36587132261077e0ef810b00e61e6c2d486370789077e08585b70f3601cc28687430c7615c40ef820307221532101c63b0ae2077c286801d002227744f0883f139e080c287848b07f227023a1c10b0b521e6c0398629078915364e789dd107e27821e2c0110a8e153400b852d0a361be436888090e9a1d0c3b487d707020f1438e468d915610a443f89168cc70074008814302090fe608180de878b0a4477143618f32104c1d1848b04da0f1219ec6630ef50b5e3d686d30f9507ae0a480748217042c039801f00220d840f584130722123c245833d0e8a1d2c37c827d059e0b5c1f384e50a210cf608581eb09161244247847900e60e44209833d06c211242a6854b0a8e007c00883f91002201c37c8723129609f416782d707c60f9c1f7828d0522144438e864f11b20524417877b0b36181c105868d073a1d4c43c89cb13b2020c03f825113d229ac52e80dd0d4e409c7f8832d205921e65068a0904a228623a9c011003e09f44e5890f10f240843a98a190d4e286a3a9c90f01ba27f435389fa8d1b004400f827d14c2283c54389ef154e2a9406e82510d4e40921fcc10b03d6122c24780730722104c1b0854d0a8e007c008874d07f2139416882d504fa0a341488799227e1c722c5c39d0966054c3d28409021a2512272c547015e15ca1fcc07303d60e4408584910826143400885110986235c28c858f01bd07ae19e836100e61434085808300fe00442fa83650b8622a40f583e7099e0fe4272849b0dfa0e2419082690a351396039810b067a0d8403f80830a1a17d41b285c3115207ac1f384cf07f213941ce87d70d1913963d7854b0a8e1c4c56382230b42181a1fcc497235e0fe42c58227045213941c991388b17020c040858b156a29dc51682db03c6054c81b458b810602044248a3514fa07848d544e58292089a0f5c0730a1a17d43eb87af067a042c2a6854b0a8e01fc00f801d105a20bc38984e51106181c0df81eb074610343ce887b07e6160c404858b0e461c944fa82b901721d4a0f5c50d0bea170c454839d0fae1124041868d09361bf41c48321048609a443e81eb0f021e14549488389ca01cc28685f50fae1ebc4168713105e170c454839d067a042c2a6801f0b361bfc43d868d114a089a43ec87910922adc3538ab890f32b843538ae28d1b112443c44e59106007c2a5854d00e6042c1b0850d0bea1f5c3d7882d0e2620bc2a384e50c0e166c43d85e30b8622a419e91bf010601fc46e82f50dfa1264190874d10fa09a42d68573016a015c476884915c227e451a8ae303ca1a9c34648ed802200740818ab515120ff480b487b8fae) (ReplayFast.packedGroup 6 0x18ac101c1df1f49069e040808300fe080a0c9c01f020e064c7d281a705623e94083854b0a8e109446c860f03ba01fc2cc85b38c5202ea2ccc5b110fd10960ef8a3c834f064c7d2801f0a96151c30588d9146a28b44208a3e8327007c08381dd0a96151c041807f032621e430588d9120628b451e88a910ba1cac39d80b500e228ec1af8a2f1446289c35c81a68327077403f862f03ba01fc0c9887f0c6a02ea0c9c835020e0774040807f0c6a02ec46b819313be12b40ca8197090a217c06980f701ea11244e689dd13a6272c2018783219645e415b43f78ea62af21cbc8d91479007e08381dd010201fc00f885110ae2af457381e90ea6408c51e401f83ba004400b807f003e0e5c43c89170dfe02d44a28078872f07748f7835b10fe273a00fcfa5020e077400f835b03be277a1adc07f072d007e7d2810706b6007c158c1df1579007e7d281dd00fe007c42480b500e20ac21adcfa5020e077c57341e38d2a14ba083c1dd00fe1fac1fb810703c60d6c55a85990b86007c1b280b500e210945288ac30b66229c7d245b387fe170c5518451106a21542738ae512461e943bf86b9132e26543dc459983c60fdc1ad8ab503ba041c3f5854b0102151c03f8ae90bea20ec0e985b31f490d6e0ee8107010201fc1ad88590b3217d60f183f70a96151c51a860b11b10d6e083841503ba17d20f1c10703ba078c1ad84150beb1444261891086b7077408381e31f4a211c41c835b07ee1fac2a58547145a21f48be88d886b7020403f811706b607442678abe83c7041c1fb87eb03ba152c040854700fe078c0e9811703a2209426085b38c0a0fe62d9886883c7078c4e1890103ba0fdc39581e3020e152c040854700fe02d40a283f90c16216451681ef032a28121fcc07f01060d7c51383f90bea422430b90868beb0ce47d143f980fe400430b8ffe83c7041c48083f703ba152c2a381e903c6236430580810a8e01fc42c8573142206540a280b4834f422c80183392151041e1fb81dd0a9602040088547003a01fc3e6887903a623bc0d386050f6621ec7d283f90bea1e543cb810711da06544a5ca171072288243dc7eb0a96069c1fb87cd10f20774040807f03a6151c302801122fe21a20d3c3f70f9a21e40d386ff10aa171243cc87b156a21e44fc487b929621ec4f8494b83e247320d3c3f703ba1f3448b8011002e01fc05a8079128a1bfc3f58fa5034e45848e68ab4928b17142df8855124f1e544074917803e273a3e6c1dd07ee1fac48b8927083a21644828fa508261f32493c1dd010201fc0e988d9138510762a580810a8e01fc305841d0c09245e0ee83f71202152c0408011002e151c041807f016a01e42098905122220d4395886506be171448b860b083b168c20e491787ee0774040807f03a6236451a89e5147e289c51d81ed0f4e1f3c25c877f08121eec5028991132626bc4d489ad134e207c30b87f90892065a488c3f703ba152c2a38fa506b6182c46c8a35107228fa482c4c310b21442480c3f703ba152c040854700fe02ec4eb8901120624144df81e711ae13041ad81d10b4621643024905920624041fb88a50a96151c8c384c30c09240e0ee808100fe074c46c88d692030fdc03f81dd0176275c3f5854b0102151c4e78847003e22a40f88fa510d2074c4df85b30c090fde0ee807f07ee241448189010c522362482c90111b2244448281dd0a96151c48b85110986183c49388ed0c52143c03f80bb138216a476d4927920a152c48088d90a8e24440ee89170a22130c2d8860e922f24447d2841300e524064828900922324141fb81dd00fe219c317c9cf145a02ec31788d891db02044768f4088530e740a9842892130e74214490583ba020403f81d30c560774040807f03a60fdc1ad8629120702ec4e748ef810201fc1ee83d903a10d6e040807f06b50fde0ee807f11de3e9441d83f723de240c05d89e0920707748f7857113c10fde1fb890191ae15c44e148ef8c6a23ba478c071016923be1fb81dd010201fc46b862b03a523b60bb8f9a91bb26bc4d643f789a60774040807f033a12b446c88dd106a18bc05d887f0326065c0ca844901a603d407b89cb13a60fdc3c782b722f2139a46ec8d91f4a2114314819d03ba01fc05d918310fd235e0ee807f11ad2366040807f11b2411c0cf900091b3020403f81a1034a3fca46bc0bb1385229e573883b034e2ba243ed19315751e260d581568e870fa428843f98bea1f2c36a8072876b0854287435b898214441ee81d08407132c1ad83ed03a1075e497898f112906be044800702ad069e0d780731f4a06bc03980810022005c03f81a703ba075c1b689c5017602d42b8807914a204fc0f48a4b1445075e0ee83650102004400b807f1486080c05d80b50ae201e453e813f03d2292c51341a786ca0ed42e1842507f229d4521839d08a21f441ff820306de13a452e8923123e249c4cb89af12522414453891112c610a40d38a0b02a6289c0eb820d14fa176c7ec41d7899e020403f80bb23de1e240eb41a78b860d9453a839d010201fc3a181a7144e07fc0e980bb23de1e262f1856d10f9069e03f81a703561e2405d856d0ae221f63138a7c8f1301fc108821713d629f409b862700ae15b405c474380fe401c7fb8493042207fc53989eb144e1e2c1d9810d054a04da1fcc07f06da21f452389c5073a)))) (q (q (q (ReplayFast.packedGroup 6 0xbae04182ea812f01fc04b426f80fe09ba04fc07f013d20ae3d7882a888f0e9422348338f5e20ca416c7af105911061d2844085df020c17742f381060bca176c08305d905a604081688f971eb43e548318f5e20c2068c3a901a10f1e1d183c68d3f1ec434f49e58f624342351c7b10d451a6e3d8869a93c71e3486649e18f62433a34ec7b10d391a863d886a084830e9c120409d80fe027204cc07f013122a603f90e28b4f1ecc2d3476d810622a23a9c76d0ea5238e2ae88e28a1b21742864073906a01ca4efc3132295277638589db8be227664c18953930a254a4ebc2c104f12756340851e93a715842a749d1805e08e401149cf868e0fca4c3c957130d273633286750ef5272e40b870a911f141440cc04700920fca35dc08310310b1634486ba80fb2474447407b80f6003c03e427f858a0fca13bc27f002a09da4e4c5790ba5270e62082151a8d22be4d088ae937f104c28448a98dce22a24bdc07f0b9a072c4bd49ad9eb23d0c0bb8faa935709a41684995806e146a3ffc0810ffd26361d290d490af020c42b497b82d2006404c496d8fc20e5a4a6cd171a0e20f468d494b86a20fca221c3a5098e110a0bac94b02ea060c7a3494b9ebe05f479d4949874a110a49ac6e90ef523fe48e88fe924715dc3bd49198556448a3aec98d0eb9245e00d827891670d5437288b291872584461486392f62684431489f81ca221c033c9a1113d0196033800100c9244626783969207265c49a48a1931e2282480c997129123f611c827a91df1b9c2a748ed8dd21b9c3bd48e380fe0114052809891b307cc456c8ad133e231a46bc54f0dc31b8c370877a919b13640fb48b385e6006c04f48ab864630d2454c23f05e5229e3ee8440914b23dc448c9a112312226673844b19c121fe20a850890fb170c115487b860e3efa43cc9851199218e47b837490c3238c4cf88f490bf26844a648578dca153a428c3550dca4522417c07f008a028404c48198dca0bca3ffc0c90b9a05a23e6c7b30f5e18123a9c3e30eee1a7238bc50504551c3e4c288b28dff08e4192462f806201e2306c7ff10061dea304c04b0a5d17d6188823904f1170e27c850707e516ce1d483a70045162e14f83788a97255c47e45478dbe153a22ec1bd03820fca21fc0310a35109601b851c883b18342a1860887f315142a4860687ef1c5c387854e87631ebc2648ad8872f1ebc41743658192008a1adc0310a390cee1d180f5081e0f1a081c3a502050cde2c7810484273e6c2a88f98841f022402f81a79122267c442410b90fa464c8a78ae4820f0f741ec81da8207131c21f401f803e040c0838f9b02fa3e52083c0811e81040e00f915f020e042c10582150442283c0818fa510b2281450b854b0102151c041860b144217a484e904708464222081ca1f106a080c4a584170986142a00fc1070216088410a821b0022007428184fb1f4a007c50b8a1f1032278c50e81030f2a1e5c0828a15141a1754070902882071eb43e586d50675007e08181070a063e9427984fb021608842a5820b0436007c0408547034e1ebc1078f9b0bae18542ed8ad3140228f455581531c8a411c8c4860707e616ac140858b15f1083e0408212834f040c08385031f4a042c110820b0102069c1078213946a0cdc551420f810220e42ed8a3f155a054c82241a7820e042c11085470a96082c305808115ce28f45558afd02a617a48234103820e140c7d284f309f6042c110854b042a082c10d80810022151c041801d074a170c22384730c16475c3b4876102063e6c0d38ae7143e280454c861501ba40aa0d3c011003a040c7d287ef1296176c4fc8a9115ca03741d8902e8217041c0858fa513be069c10c820f138627040408f9b0bba274c10989cd066f054c7a042138b86278441b85b513b9069e4ef81a702163e944eb82131072105c4f085c309860d944e6850b13920cdc4e085db1f350cde041848d138e0b6c842861f210d069e2a381a70ae50ac64c788888427277442189d68407206450e41a78c6e041a0c9c3bd05a1042e083850322be277c4e6810b040608044e1886513ba069c0c9420393ae277c4e085db08ba426a0d3c77f0f4a140c8af89cd106a007c04081531382084c4df810d08121eec4cd8961115604cc06981988327277c04080832086115c22d89cb138e0c7c191826504e227144ec872f0d6a4122085d15f139a020410c820f1382270c22e81532085041e7ab801f820e042c4ef8193003e0774248850f10c2007a0c9c8ed1382042e00f81930216218c101410b8326007c430810b1f49064e0ee835b00fe064c0ee80b5003e004400b841d120a105420980788327041c0ee808100fe074c1cb401f820e07742a580810a8e01fc00f819303a60ac430281a7157a2b9c1fb8afd10820fe47d241dfa11e26b20d3c1df034e273a0efc1a70102077403f819303a6152c00f8547056218140ef88a5137d077e0f889d6834f02040ee807f0326074c2a5801f0a8e0ac430285a103be3e9409181d107ce1ecc0d380bb0e561cec42e86a1084a3e7c19b81f115ca2b0c3568ae28b3326844bd433780fe077405a859915920cdc52b86b115e516662cc912700e227ca2ccd12d0d5a01c44fe4425957e29dc55d8aaf15721c1435690a883bf20d40ef42b183ba064c040807f03a616cc04081dd00fe064c0e9810713be) (ReplayFast.packedGroup 6 0x10cc0b64eeb8f021eda771c7151dbb0a6434e46d38da60b3a76dc5cd02d50a4e01185b305260fca3edc10d03ce04da3ecc7d90fb6153a40ec2050126076225cc4b910393b66007801b04f93b4e02589289d0b1e143de4e6f8fa6242272dc0510ac6026a726c7cf103911163ce87dd129211141ec84c513be45926e6c7131061372625684e887ef0fdc4164dc7892e0cea67cc10d01c204ca221c15d08851aae3558cf919ee1a9c67a46ab8d561ad43578dc68d5737343558dc89c971f5c1cb4e458aae145c28c86c3001e14ba721c5650a9d275e01b82390cf2275a510c0431441056e061815a9c831a24717c6bd10ea24c268bc0a7038608aa542c0271509339e0a5813d07e5288e511888499c3159c0e18098928308cc006407d80fa250257ec23304ad2bee7d48af98aa23eaa57bc5670c0d2bd631686069477070c51d4af3a1da23d2578c1a50119239619690ed11ca443400482de95df17340ec47ff83961ffa56fc7a115bd29ae3728a6a95d70aa45754aed8fba2522575c0290caa2a1c87e8256839b073404c4007800e0172574c6430ef52b9e2e586e90a9d2b962e585c915852b8e2e5854e95c316942964adf84e2459256ec5ef0b2614b246bc56111ad2b6e19a808c85bf0bec16f4ad98dca28424bdc563009614bc4bd852c95af012c4b54ad587fa1ee2047c08f064e0bba568c33921dd2a9e44988af02ad017e072800700bd1f8e0618aa689931f8c264882c959f0ce488589fa959723542f74a03808a158c5014a1b8672286a564c0550d3a14aa54cc1a50c2e2a62563c54f158b17442e78ac38cd219ec3bd4ac1807a009c29c89f114562a1255fc709157b261c44c4abb8cf209ea0a6c031087e14643348a3d156228e209fc14d027e0fca3ccc7990d05273e04c89cf01352ae620783c6956f049c4a5435786ae0d641f94ab584720c4c13c494b869a252a4e7c4cb139d2ace0178045014643da558c5d10a9d2abe28c851b0cca28e2556c26300452aae0a78aa987b20752553c1a102ad2a96026804f07e52a8e53a854e954313243f18440945b00d45164a9f833e28865108156953b1b845084a9b8d861c7254cca9303ea2a5e43c88968a7f00b429f4a9580aa0fca549c1a501112a462cd8582951f08e41858278951b0ce40464a8b8db228460408a10951308fc3274a878552448a542c12d00bd2a0e146835c95030cb404540d784660bdc12980d710e129fe338843e86830d041764a7d8356023253bc1c30ace20ba53ac6dd0db61dea539c7a322c927ee11989fa94e31e743804a6f8db215a42a74a6d8d6630aa535c35505e50cde01a833694d327f40d3805c94cf008413c4a658cfe2652531c6df061e0bb2530c1b7013d297e2e7877a94b706ac0444a538a361464529854e944f00c45134a598cfe10fa52bc0ad006229560a48a2694a7172c3348a3894a310343d183c6949b00dc33f851e9497026c0ff809e8cdf13243f18832867b19bc19e4a498c861a72523c32d21dd291604c804d07e528fe2c7851e947b1b7436d8a389477159c3054a398b1216343bd4147828e43aa51bc23905e128d62628948946705842e785d105e208fc3bd4a318cf61c043cd851e945f00c4516c58f0a3128ae4958884945315ec0684a27809601d2512c0c302f6055a090c7e70885047608e81210045288e876808894431c3c44b8088943b030c0ab4a1ba22a023a50cc01900e9284e11982de942315948844a0d8f3e1a0a502c02b04ba03ac32885850a3d280e28c80750b5a14b2500c5a10a55056e17682ef045e108443888b102b527fe0a4807a90ef03ac123887693fb00ec88649fb86720b7a4fcc4e91243244c490418b8e3a107434285930a5104160c5810493ef19b4340877a8d8b1e4c36286430d0504ee09d898e93eb00c4025807693670f544d949f38186056a4f8c6890a4d27be29389d18e1226ee4c3893093732054383488f89ee223a4d7c03b011126a62b0852c934f029c1a585690139268e2b18051013d041606481048dff1b9435d86ff05dd26860d58789000e02224cfc0511251265e004808e931f0af416483f29317158c0288098930b43b4045497d8106012c4e848b38ad222ca4bdc04521b1243e3c2890e9167020c45949758106151a46fc2f711bd25ae2af897488570e7421545958f5616523ddc7a50f751efe3d287be8f731e943dc47bd8f4a1ef22cbc7ab0b2d207e3d3881e903b1e9c40e43b387360eca1dbc39b076d25a625490ca914f0e9445349618ace25ea477c08311dd24a62b090f491c324a447048c5925223121eac99707a924764cb8968851324741444877923a21da48dc91d123523ae48e88ea916f247445b489b923a226a320c9a10c8100364d0800c91a3268446848bb92c222ea4b3c98b12d524de4c589368ebb26a43ae49659352269a4abc9a912cd244e4d48912917326a445c48bd935e22f24a7c95713751f564c287d4925f26144dc4871931e21c2486c98f125d21ae4cf886a9217267c4be48d5933e253a3eac9a30fa919064b2864087ab24341ea486d92160f52144c8d505110036436800c90ef21dc006487390e60032438c871001921ae435800c89cb18dc27242d788360b5a4f6c7b1233127ae3d88ee293d31ec489549e78f6244c20b5c08102d5059e040816682db02040b6416f810205ba178c08305e1)) (q (ReplayFast.packedGroup 6 0x29c1a481c1012d41c6309861f20e147163d885329db309dc76c83930702026a1a2c6df068a0bba8e1c3a9074a05b28e0c61b0c4a43028dfc019013146f62e88a5e946b0bc451a82ec888b09f422287009fe71b7c7f951bb8042059a8dbc5490e0146d62b381c3013946ce2b3809ea36303240b74a458a8a1c0222ec45d148946be3d9812307e523ce4798998a2d312740ae84a4808f02b40235031805640c262bc3ff18ad2a7e0bb8a9e946715245194459844645a222ac45908a933e61fd8cf895ab0ff456a51378c6644da40ec4cb1039243e1cd890ea33b0c548ce4209815e08228abc4af22ad422e3c2908aa0ff0c4483f49d78616275a222c47f08893a161fe8e849cdf12d47374a918b922a428d6c17b13e546ae2b381cf099a027a842c6df21092a263738a88a04b103c8124dc78f3a371a16bc79305ad2ee65db8b91108a2ee28d4c86b110a01828d3c4bf06c5468e20585109fe710cc7f98166a2b718547fc4ae7805e456a0a3c08315cd04ee32186c713c1011e0238075027601da023c049008e051c4c7807aa34306ec2e6818d02d1467636f842d05dd1a36052868ca33316242d351938d121c228c8c4cb06b907ae02280a103d50b2e01882caa31f155c296518d808e415c2e2518b91a6239a549c03b152523be477877a8fc705cc3f151898dca0bba8c3c05d0012095a8c1c32f15fa0dcc46988f8a2ff020c2a788ef0dd228e28bec67913292e5e3448b96a2f7194428b4a3f806a28fa8bcc7d9101945de36f82eca2e719c428b517180621462090c163024145b6152803b0052238c030516b8b4216fa471c88521da2a02104c04511c600c47fe820900e942a629c89f086970114051834a8d1b0114471868d2151457e24182e3098a229a56ad15f233e2b528b4c8310762130c25051678fa21fe24d6c17b1fa905d60ba89ac95731e8c07e8ab8a2c71e0435a9161880e1ee215ac05b0569457e3c283b2a2bb1e748b24a958f0a2a528adc2bf04f145662668830a2af20ec40fc7cf103d45462628446a29f19fc13e514b92ca264a7ffc4cd1c95010620687a104da0f2201fc03f00820f52569c411078d287e208879722c9285650a85d70bb62b4a50aca150baa287a346c4cb1ffd00b6016868ca2830a641b15137904a071430541d7a21e010c0eb89f0a26b02bc8014af391362562246c48d0a1d02360468af306e944c626d87f3109944be1199104a25b0fcc4a5842d05d510be219842f06b93bce0c78ef2a2570144011512981523ff2820c3032081449e4fe83352229432686486baa24b0cb4540911595e60dca885ca97135d43fe1968372a1e7060487949d18d120cbc4e850fb88320b3287cc56300a2262c296819d0b2617ba87bc3ed059928760b98a1ca1eb103c1e1486f84660dcc43788f69403157c50050eba1d6022a4ffc0ad13fd3cfe02189f086970d2c79f4917801e245a875c899130e1c2a871c01b0a2614ba86dc931130e1c1a543c029150d436655f911093a3274429349498d361a843b7876d11de0f9c2e68948a1ab1c24475c8eb131143462ab8608a19f190c34d50cd8c6e15ca865c5570ae528ae5158062a1930ec438e50a9808a22a2850ca930c3a205c0d2909f912e254c2f8509d82de0084175509b807a14e48918a2b13e142661889148a1230c7436f907e8cfb19f4335877a93bb026404d819d064e2772847c09f041a026a846c50309fe1d2a845c3fd076d078e2b4805103c5422621982ee956302045585087815e18dc0a4822aa10b0c4c51b43bf84f209dc11d83bf0ef5410626c8378a00718a4820415782ee055a56ec8d521da185c54981a500722b72292c92b21da010c29280890b26400a83fc23920e710cc1784527807a149a830c23905d5416e04c822b009a013c2e141398d8627a2098c139079e04c254ac3fd0f75014e0298a94a0b301c420c814ea0af155c2ac85a6a0ab205c3835053855e46e43de407d80fa15ba825c6b505424492823c0510ac614b2821c7bd12ae264a820c5590ae50b96172854ea07f01b428e438b8716143a69dc1ab135d34ae2ae80988bf31e0c3dd446b8bf203ee267883081e303ec0788022884b27dc212445988ca11ac22c8d88986730cc22a8c31089630d222acc33089e11546964a238076288c0304c33986634ac2308d3a9a7b3e541808f809a6f40fc6a38d37089634f281fd03f1a76115c696503f88a2118c695502581fa409208ac119022a008a81ec32505e140de38a852ea06b0d3c1a983f2934343a487689a0927f1c3c49f5031854e0ebc12e502f8076010c75f5029823e008a813c7b10f5e1c72812c7a30791405680a8f94a047406c7d8902186063dea80fc23d059d047608e81daa03b23744ad4c5786da0a0c8a04c4d989a315c22b8c80a0370c141838f6e95ab1e1456a49a59106269280cc03b00c1405e00a82f0a02b0c247b6501380a614ba806c37515e643ba805ca7d0f13439c3c45009903201e2803c013001e049a802cad712d6014405a5003833a181a4cbc05112d50b7e17d832d06ea23dc47a911321da265c16f50018a92058c17944438fba110a7ffc07500ee0a3409f4ffd8aba15ca7fcc8170be1149602185249fef17340dd860692f700c44bd4a038062280a7fac6df05e13fce01082f09fe300f42924fef80ea01dc08b898e9e7f15a404d4ef38192) (ReplayFast.packedGroup 6 0x4a3e01b827ca51b0e9c1d28a6aa5171aec7014df79be2067c6fb4e33a5160cbc19a8e32a51738fc1968e74a51337f4943c037063a453a942c31523cb0e9c1d28ff4a38743948f24b7d87c60f841d383a505d60bc4372836296f30e941d18b7916fa115c5c7425b846600ac12d4df7833a0e941d48df11bee06940b785cd1c352bbe1f083e5074a0ea40b38aef2385390e36c8e42a29f0e9c1d1914e95770e9c1d18abaa4bf0afc92f52838aa2385a8dfc5cd237d4a06633845718a92a7e0618a9ea4ff01fc02281c0a4fb04844d151ed819210dc8f65279a4f2262a93dc01302dd49e61c389a29597185c56550bd8c921a72565c1f51596231a85dd0bb0c2e42f293bc3451eb949d63f984dd109949ce9118fd8a4db15447ba52698aa23f52931c5510aa63f5286dc6892152205c86d4fef945a3fba930c67f147d475e92582c11c3d3fbe01691d71eba3b047968fef15823f227f7d1d71fdd49760e5809e95ef17340e58af6a3af00b41a290ab23ae36fa548c0cf1521475e8eb85511e5d475e560926ea157154c2a887331fa942a601e90a89fdf3f1439985551f953aae0d08eab0fc53d869318fca9b7f15447614c7d930e4152515c02914552ace06491ec94570aa484d497b861a42223b5c6890a720aa432a8e2f0a4d0d2e29c803d055228ac4f842cb8f3a0f2a0f5c8af143900b6559802c814700c40f5402d805a028c2a88e188147028c70a802c8147028c02282cb005a1dac3af843f0e721a0a016c04500fe0704933802d12f615441a58fd692f70d2c7e648b7916e1f8a016c04500fe00b40e0c0310b6500b60e08045014600b21a2c5511ebd07061a280450382011e01880468dd715542a990aa868f191437587610d050d16933926924c2028c1a28f731ea63de44bd8f710a6a1a241a39272868b31f417a9269008a028c6df83471cb6025c7df8031068a01dc7f7851b24ba072426384c1008249b26dfcc7d24d2498402280a3069614847b091d70d1214d41a3809b0ace49cc018807700ea14647af89e70b6e3aa46df52738146011404d85670a8a150c04b834b24e600c47f7851b0a32131c267866914721be43f452739fba00c430d807700ea14644f385b71b7d49b60ca849aa3af49bc7b048b7a3ae22dc4ac4f61808a028c7e58031068e026c04b85430a8a146c28c8fef068a19a451c84c7099e3d8440087e898fb31f4051897b24da49c62a88fb8a4db31f4930926f008a028c4bd8031069614d4344807713ce49b2937c5511fa549b61c48d5098fb028c4bd803124c201141a58fc91eba3cb47db8689068e026c04b85671f8e146c7f780750a323f1486781c90b6e060430b819518f90d1e0518045068e0d24935c031027e01d286ad0d5142549a6932926780621a32932c55324c5485e29a9216a4c715547e2526181460114165425b875e096a0e6c5670399380e7018e0107e5497e017924aa4bb3e1417e8fa69ec33e1c17e8fa89d5722bc4a885f093b7276c3834ea98c42184c7b04e599d523aac1f94e579cae39641f9525b832a2c2a92cd1850939495e0b78169031a11021a2c0450146025c187834522ee131c00a8feea38318848e050b58c4642d2453c8a7228a30ca453cc3102da30d44538463188114fe025853ea4ab2bbc0b6525388ee05ba928c90b1395463e025918e9a5f330c1278d2e971349441c7838d171149465ad83951a7d45ae316916aa49f08f4179524d902e2e420abc19f02ad3fe60d58ff8a4970e8c1d38274a493159c0e58098a48f0aa457e52458c92153a912c3a32449414e1d283a705e533862e9854e8a0b029c8da83490c5a070c90c8ce1009e159c2824d17880e414a282cce708ba141468b5243809614c2920c771101137ae3488a889bd337ac6f483f2841f00ec107523f957a272a91ed1bd02dd48ee2d0855f0c0d19de11782f28ccf19dc333877a926b0bcc3b68934a4731314171835ca46f46642e3448f891e089a91ac2ab213548ce27181faa46308ec011522f8c3a138c0fc522d88660c92915c35504dd48a614c86a0a00f168c8035227836e4872912c40b07e5488e312856ea4431f242e2519180a2158c2978e5b0532464290fc5670386027a90ed07f0866486e0c6854902d521f631c887ca4331ecc3d7841ca42f1a2435e5215860e3eca909d1ab0fc220b2908c5630a5d483e11c82f2a41b12fc285520b8f5a1712904c4db20d523660d088d90fc5481e2618830a40b2a243bd5203854a2b52900c23b0c9d0ee611c8311077209f28ffc5690f5e1ec48fec3550dca1c728fdc3e907da0d728fcc46315a947de1ed835ca3e7032c01151d387460e9c13d519f84ca103424983c290db467c845432b8d12474a161c2c305720fca194c329065621b28f8c42105c147be2b48355013547b60c7816c99ab0dbc1b58cd4a3d7045c1f940c78046031c4a551e7862221428f2c2ff1425477e262835ca397158c8e551bf8ace072c8df816ea3bb108435d51db865e1c2a8c3c2b1230d073e1ac81cf04dd208e411862b0c151f163e286d6a3b3138c30e81f684ff0aec13f51d7834217ba8eac433094146464c591911cb5474e1978708a3a3138c1bc51cf80fe011401785b2955b09cc5564a678026299a8e6c3a3074e09f28d8c19b2362065a0e6c04d0399273e02789cea3971ec43d980510a65471e0db816a8383))) (q (q (ReplayFast.packedGroup 6 0x29ec40f8e4d034606a481c832f085533fe5918b25106e2c82642c369161131e635986b71a0931c61b48d16973f210c41c8c8a94db29b45cf4c29985231c2536cc790d6e29b263ccc850d72309a636cfb11f420be47c74ba796b62d843598b5e973f31e46364b9d85de483c1924b3785f63e0a597c171173a2e7a2eeccff0bba341a2f5c5eb174e2cdc2f28b2e974f179c2f48ba6a48f13040ea4297897e0a5c9124c87840e321a646c83d1919320663f8c81106e320a7a1c23704f1216e42d8f429a2f0a0c68b50f790ca3bea609cab918261e8487b8ddd21e943de87b8c128bd72ec45d085eb1661321e2608c8698df10746068fac985331bc35686b9185146e6139851898df307c3578c6e9bbb03e428f4dbd8f5e130c9124d139a061ae46de42ad880e0ab48dc87ba9a1b12fc3d882992449321e63b81d098e331c461586b1190d216e42d8f1f02fa3cba685c8371a1131e660f86b518e11aae3558c790d521adc3598d1298f331e435686b11a1931e668586b91bb931de92a8166973b17742ed8b9c98272ae420783c7181f03e428c4c0d981a303c63b85eb1905303e2f485e718f130366078c0d0bca304a695c04f1a5548865cf8b1b0baa2c5a5cfcb23173e175c5d750f78ec21d7c3b28ab907461092852c52f0b4d263e147898ea0f7106482c807121ed248625589208da7106c36946e38dc6153a81bc0212479401e0288557206e396a77ccce7244129be0d28ada94a70994959498f8516008a490c36b21ba2484273488f83f6232442f85e089ef1f7c41542c98abe25ac5298055217a280215ec07f14dd06fe0a489ff05920af427b81c5037e46bc905898e89ef27fc0a480ad243208ac44784f700ea401c4c74ef1904a132c305425d8dbe0bba12ac02900b9001612e800504a93bbe3f38a349dd33bbc83d8ef11dd13bbe77790a5054a3be2777c2a705523bba8a3c6352195365e3b0914699c3365c2258dae8eeb1dd43b785d28c9b00a4923424184821dd43b7864d19c14bd62ae854ea5e7155c2a752f1895212ac5b452ef87ce0f6416652ed865a2a0418cc2f706312a8e5728aa2a5d7166437852e9806a2b0c28d42d785ae10fa91dc5cd24754b9e2c992e48d231a4436d518d804205ba09fc07b00ee012409f435995c62aba16bc0af006214642c486370292433403d92bf05ae4632137c35904dd173e2e885cf139905b62bd857902d94b96303841d0b964af24d2c7d10fee269448443fb8d6a093c1fd52b3881a45724f3c6cb13cd1ff614692b28ff71fec3a787fc89df0e8c20683f289d713bc1e684ea9b13215495e4d6588da116c6c44d5f887a24d26aec5430a8a1fa264bcc971aba32642f58d64992f357c64b85e51939357e2f385e91abd3636226846708be3632971c3db07da4b86516814ea5bf012c0188a2700ee16b409d9242a35300f429b91a8a5bb014472d921f0179441e01482a5220d4ac6018804b00f13b9677291ef854a3bc61558f789dcb3bc41538ee4a25f15a48f75071907e4ac2160c03705810ede20083b69fe70c547f946218c4241c2619c2f7225d2aee20b8c328fa700dc55d478f806e4a5a070c78f01c112d625a87d2a4cf49fc933481d822e207274cd2831d31412e3d2904a831715940c5518385ee460a02fc02700bd0efe8e983bea5b71f7c2a752d9a1a23b4c34a88baa5af02bc86552d593fa0cd455f52d390ea2232805c0c302f6402a968c7e70ef50d2e014834a841f04b410752cf836e029c4c548238b9a072c4114105806a050c2c78104a59b18dc89451ffa51a47fc9334a038142280a030c029054a0182494c929001e092a965c7750d054b262718fb4a58f265428c866d147143f603190fd248d47be03f91ef0dca0d5400d854f013a048435d52c5806a14620f5c1eb112504e638a8138a5871be43cc52c18ab6215a95fc03100e928660098a18946f0c4451b49bb9e7e26ec8c952bd8e32133441652bb894a0b8c24f52b98026006403b52b7849e420e41c9082a56b0d7c26282f0a567132c8d752b1906e20f46d752af8aee4ab682b8572a22b44540454a9983022a62107c1a5041d439e0d58a2521ce447a955c5f313b21c1a38dc71b053242f28f6c5d123d94aa63228682a54f1b742a2804b22e24a842bb852c94a7003c00b8a52a363173404085590a9d43968d88eda85c34394170414d81020532924c96b140247e600780551492146a8d9c6df0dce1a0a62ad249039646fc02791df0139241e0e5860a917710fc50691708c9701148d94295852a192c34f40c780fe08e40634187856e061c45d89069867219436787ca87f721148fc43b783ca3722070c3fb01c20eda22acc3308aa3154623844d1891315622f845318a94a9601983bd04f9046608b811901313d0e7d58f2902f63d0a5c7c837171d1b6e36d864ea54716ac29652a1958610fa94fc09b0996026294ecf631fa6060479947d38fa6109a919c67f006e09e28f9c02f04f21034161881923e5208e2b28822a423188c919411f8afe047c068514f8b0a03aa509c05124210b061d182c1229d0c668728a1285830c64160867304ed4a6e19c8e66a25701fc1d383a92255453e1f183d7229e4a5c18c82d4a5330bdc7015297874e0e8c33f827aa23314ec88c52958dbe414a949c3a5075206dc0c68166a20b4414197929190c20dca580c12d1601) (ReplayFast.packedGroup 6 0x303474e8e7f0e4e0d8c32d401d80de0e5400e41a988de0b6a04bc7a107462ba414e401d80de01a420782b90352304c0a283bd01f209fc03687a1091211cc1d1851107d6130428e801d012e16f410180e8812f15ec15680d080df06a46098145077a01bc036848908e6025c26084f1003214760b380e889e309cc03b4097881e025c6098489028a06a41de806f08e603a495c8c768353103c609814500da09cc03780f9090e1224239848b074606a42d6864b012e01dc95c8c870092059c6de841d181a19cc278851d027d19ce28884bf1f3a196e5868c851615192e2078c13028a06a4036806f090e122424582b900d2192c5568a07141628241ca8369003d192e23983bd09120e8c2bd80d1055a196a16dcd5d0c090ab61f584c102d617444fb41a9881e304c0a283bd01f209fc03687a1090e1224239848b07460ab415c806920c216f43d9865b098213c40d48aad023e080e2bf8edb02d61744325905715d242920d4c1a9141e282c504820305b64252325c0690176268c32585a70afe2ab232dc3950a210ab60a2806d04e601bc07c827f07460ab425f85bd0f6604fa156cc13028a090c037805701f209fc243848909160ab204bc02d012e1442156cb0d16122c8c50a8b2116362c2c1b4828310860ab20a2c06d081e05148c2429d8746489440c829c8beb1bcc9544595a3660bba037c06d04da01bc812851881f3103c07c806d230a09cc8ba4587906e2d4a2a2c74b0ce61d2207cc0f922e90afe6168837185d0ae625f83830a210a5e7ba8f9b05ee3e2213fc27f052703f4607427f881e01b48c285b9237105b63f489f681d31d8c7a38f2f02e63d7a036c5170b72145c07e90251826121c207806d09fe053c01782bf122e0e5403b406d8a2e409412180fd00da304c243848908e6122c224840f0ff203a421f814f0b6e16b40ee82070a0605b20d9cfa50fde3e820d1c1130bce06ca0b6c16d03462ebc5c38b35174a09ae2f381530966044c0d9c1b3118222fc48089130b2a1d5c21441a38bb62ea45988b5d17422e545c18bad0f021bbc0a984b30f56044c359839d0fa20ae44848dbd122a0a0448e83d50cb6101c31f8b4905222eaa0b6cb1d16162c8c5908b1b0dde210c7f540e99566304c2438517204a1fe407e87a3081e0e8c70c8f9b01d205b40d1826b174e3f4a135c2c704fe13cc0a741a3890e271c5b08b5f08e6122c1d18a67122e2ce47a1923105261ad46de9225094e1304279923d034505b6609848716c22d7c2458b630a2e40942398449005e09ac7618b390b6e0aac2c340e980da3f5407482fb1f1103a670c85170f4640942c28c13090e1224239840f02520eac1d19061146e12fc6868297129640d42a286e70dd248947898fd70ef60a340b685770bea3d1c299802501863ee4074910f21da2272559c51701fa3cba49cc84316b91fe628b80fd081e086c21f814e8ec71d8c8a68f208ec706040bb8f1e8eb324e418287628d372cbc7ea45dd8ff2452c3de4097898212fc04b458796ba210c34d914b1dd504d64cc899312ce04d432f87590b0d175655985dd0bb617546104ab39a02341c2eb8c2c94bf210c41c8d68939f3f541828f7491e32acc8f68a5e8ec70bec7b545dd8bba309234dcb6316b22d843bf916683472d545b18b5916c22ca45b28b390efe20dc0d14293897e0a4a347c6d70d1e1d222f5d2ef0a2101b621f806c85730ae459884b317050ae65988baf175a2e0c5d881530efe20dc4d2428f823e03442bd85bc80db01b46de8c130916121c8db848908e60a3c10f821b040e13cc281816b0572489428ec7ad0f6617ac7248ea1085745847c1428f881e053c07e8ddc832710ac612406d9826121c207806d09fe064c1de823715ce053a0c9c3a3081e304c2458487148a01b41ca80ef08e60e14244873321ee1c9427f850103260f9c812851d0026003c00a80f918ee321c14e83c90ec61a6c29685b1165e2c5c7a340ef87de273a036c19307ce304c243840f01de086c2888735017a01b47a19025081e0f9c077821b0a221cd481f80bc81df064c609848b090e291424484730892103c14790f724aa393477080f901de0ef459f8c87009e23c259fc3e71a2e1bb45978ee916122d445a28b4f16922cfc5938783108612cc0a989a4a08b3aec7cf82a91ed93b861f38d17236e053c103850302d62c5c7708b2f965e4882770cee1209a413c82282ab16a22d3c4218b48962f3e0c8b0923316122c5c58d8b23163a1ad42ea90c29c9b4954609848b090e0a3c20783e71a2e03f472652558326304c243835b204a08dc0178278a4673f640bd8f38a2c340e484681531636210c591508d970e210c5c150399662210c59a4f8396422e140a98b3291e30f9c1f7807f0526026a147c28f1826121c0c98f430a3b409428f42bb809e026215cca45236e182a147cc13090e064c00a9233204a45ca0c9c391032601bc135902522e60b420c9cc130916121c52283e7051a0a3c0c9840f0722345c478851d204a03f415c82bb1c9b053c52287010ae61b6484648f1843623c20c9c09f0136081c03881929a2f087c433851083270e44609840f0a22053c3978192885312cc214481f8bd212ec40f4a17880e1efa50acb170f062c8204bc045012d23763978324885730bc2f48c088353285450b41a38fa20e743d28283080e45844c8888311ba)) (q (ReplayFast.packedGroup 6 0x1f2c130424d822200fc07c83bd1bc20aac01d82631c4d044607c82030ea61cc421480f90ea61b0c21f8de101f21d4c0888e26807f080c01f873b1c3d044601d826b04c500fe101803f022238ea01fc0f9007e091619a8e26807f00fc6f0803f049a09141b9826b854a45f46fe424d807603e4752874504c629940a942458076261447a41118e6210a201fc06b07c60f8407c836304060e9c1d290d105b609ac13d873b0e620a7416c82f3085215241f08773105a0f8c1b18e27066a434402b8399074a0e8c1b88b6b00f62d9c5b98b6916ee2cec1ff92f108961ea414284b5122a236c01f83d50566443412682451126003408880310a3216b45b74371866a0e941d480af06e22b6c887819d1ca205bc0cf8e4686e322642a583751bf2138c715429d84061cc486880f906e2080c398829d085338f41dec5551c710a7607c826904061cc439d90d1053a39747358e8d1d2230cc472911312f223d421f897f06ea1944385883b0de10a7607c826907c21dcc101873b105a1cc41f1836321de22642a58375053a15c41908d291a4221047568e65019e39e214ed0d10ef20f945b68b730a462dbc80185a684f70f8c1f080f906c63a9471d8e8b1ef209fc94a8e71186623a444c910e84d701ac1f183e101f20d8c10183a7074a09ac71982f304f63a9419a8e3a84f70f841eb873b0a2202bc03d821f21c109ae16d820321a201ac1f183e101f20d8c1eb826b0e761cc428880af00f6087c870905306422d52135c3e307c203e41b182030eee1dcc3b3843f0d062aec13d87350df21bec135882d05390b6e8be8e1e84d338cc741929b1c69098613082691a3e35dc37d86a71ae509a635486ad1a4a1bec6c042619aea348c6c186fb0d6635fa035c3bd01f2080c16d83d707c60b5486882cf053e0f841b1827b085209a45be806b1d0638d473d8e670d120ce4691406b84d203e41d48e3314ba09840358b5488530ef41eb83e3087e0b5213dce811d4a38ec13d8e8a877b1b448be83e307ae10fc166437187c60f841eb83e51cb23a0c7318e3f1d1e033c73a42db8d961d4a16bd1cf05a90ab601791d2853b349469488371a4d0a4e619886106e10a3e2aa8e9884f7010c131c335222907661d283a319ba115c67241a9874a0e8c44483a5074611442318cda828b054c0ec40df86ce0f5c1f0850b1d4e037c74340f984061cb470282630e561c8c39681a9028a0f8c1eb8e2305ae03e414f82cf07c60f841eb83a707ca0e941d48e2b1be237e46fb84e305be0de470188f50d7625f4876832721de382a07cc1a90e461cac13182d71c460f8c1f083d7074e0f941d283a3051e00bc13a827b0ca238ac6f88df91bee138c16f8e030d760c4419380f91c110a3e0a2872304c609fe3b3877704e71a0c21f426b9d4e0a9c73242638352051413183e307c20f5c1d383e5074a378470f8df100760aac88a8327065a4a2a103c03723a506a60d4820704c71cb470242078352025c39292831cf906a60d4872304074a0c70841a99c4606a403b41d9969e2d343538b4a835305141eb87670e561f2c1b3928d0eee0f8c1f0927f05aa06a401b868302a60c8459c8cc9199a15c40548cc70a22330c66086b310923a9a0d4c777028a0f8c895869f07ae0d9c93f82d50ece1cac3e58e1f225649fc1b383e107ae06a405485111bc20aac7158e0b1bf214e42718ce8835337841558b4f169a1ab45a141a3815243320a9d1ef07c60f841eb83e51bd20a9c6f141458e3e1ca404b40f98fe2136c43186f081bf136c5bc40cf865a470c52340979d3201de2a98e1080df18042678123072e1dc42d3406d896e043453d401f8cf62a8a00ec01f003a103c10d8293029d01a62fd896c803f0074207801f25c101265d68baf106e2ec200fcc13040e03e413f806d081e050c8c2801f0f6616b4281848908e6122c024842b0916121c239848909fe140c0248069165e0e8c7cd8f47243a059c0b580cf1f12174417d867d0d3501a65b1893916c101265978fd8803f01b42078143230a090c0208c130a06081c0ee80f904fe121c24484730916112400f804916462c845888b0916322c1c585877f0f4a101c1ce86b9022612cc3de8c7113222c3453d8d0d050a2c7a024c04917062e145c38b81165642342ed85e72466413c76d90c0809301245988b2716662cd435c9039080e176c3bf87d10bb901260a984b300d2068c5d68baf00922d22034cb4717462e94024c6b90fa2054c214891523c201245d68baf1692101c3bf87bc809312cc0d18b4717462e9420388430f7d007e5bf8b93172a2cb41358b14803b05240368c13090e1224245801d0a0205141de826d009201fc041801f01be281c50483691382282c03791528093304c0a283bd00da09b413f84890cf201243d88df51c3237ec71081811851012603681450092098c13980231826007427a840f091611cc244848700da09fc07c8501028a0ef4024867904e6098c13687a1074601dc14780cf00d21dbc322866b012e0bc40d480a506ae1d1a0d4c0bb00df1cac1af4069851e033c03b84f50ef617440b5806f00d206a40ec406f8ef6174428080a5120a1fa437986e10e8d01a6067877b0ba220840ec816a8093103c6098145077a01b4136801d09ea140407c827f090e122423983a3003201240348045103236f46438c770f661ec490c80e91852) (q (ReplayFast.packedGroup 6 0x1e5c569410382ba040a08ac21120f6416412f8267022904963cb8411079104463c087bc81f3049481440df890a2bb203bd10b03e901ae40b8eaa807f044403b803f05ea037c8f2928300d60bdc73887311cd901ae06f928300d601dc7bc87311cbd037e035803f1c460c146fe406b81f201ac01f82f5074e0e8c06f86d1251d037e07c87d300d701ac01f82f507c60f5c16a80de81f301dc01f82f5005e492c1638e1e80ef1a94035803f05ea0f8c1f083d707ca01dc07c81451c0637f45be82d701bd0516711806b007e0bec70240f9807e04440a282f901f238220a2c03f05ea4794700411180d6381207cd28900ef00fc17a807723ca01ac01f83e307c20f5c1f292991c0901de711806b007e0c14702406b807e0bd43b98767074e0e941d182030e721d0403582431c460bfc03b8e0105d60e14088406b84061ce471182030e821ce43b98767101200fc17a83a7074a0e8c6fe80df07020e44175849d00d6380206fc3a7074600dc13a40779bfa0c24704406b8602382201fc03f00d600b403b81531d320b040a98077250600fc74c87371d361ccc1eb87670f960f843b980f9105a3a5c3a981a91f520c6c035802d028a037c1f182d31cbe0aa46658cd1199a1c1441f8cbb070a33020a9c06b007e03e439f875303b2284c0a941d9807e1cfc1eb87670e821f2c07c81a900ee1ce47d88ea30ea64a0c035802d028a037c3bb85390d1235441c4831704c106a601f807703521ce471141a983b206a401f807700d600b41608e9883b3112403b806b007e1dcc3b383a507460e3c1ca80ab04d634da0d4c449007e01dc941806b005a051406f80f90eee0f8c1eb82730d46054c13f873f0e7209a475182d31cc20aa434481a9199634541c681d884ff00fc03b928300d600b40a280df07c60f5c74c8e5f1fde1ccc39b8e9705a63a6c15490db0d123a54665837d236909ce224807700d600fc3b98767074a0e8c72d838506fa34dc134826b9d321cdc40642698ee61d9c39c87411015054e03b9283007e3a2439c8e8c80ef154c01f80770e7e3842088c809093901de70f803f00d6054c1c7837d1cb6382c01f815300ee0f5c3b387410f960e2407c87530dda1ddc08882618d061aaa088c0df0d1200fc03580770e8200b408886511c5637848548539125a24c42cc898710ea1bc438388370589054e2a98e1100d603e43a980df0dda00fc01687770ece054c3288683006e284c925829f1bc2475c7058207a1521a2429c8e2e82a700fc035802d07c60f5c2ae83a31db20b4c3b3815280d700fc3bb8767040e080c39f873900d6497c139406b8406081c07c803f0e7e1d4c86883d70ece1d043e583e10ee620b439c80df074e0e941be838d00d638f47568ea31d1a1a2413083391ce60bcc18585f5087d09866b78d85107e360a035c03f0712080c103873f0e821ce413f802f00d60ab2103d2831c2200fc39f87390e82081c01b8261022201ae32883d70ece1f2c1f0877301f220b43a980df007e0f8c1d383e5074a37c470f8e2b00d6492c1c0839105d6380c19c8d1d1a5220fc692406b81be38ac1f0877301f220b401f876707c60f5c1f2837d07120c5c185880b1c06382419c87f100d6361c3578cd884c3081c01b803f0e7e0f5c3b387410f960f843b980f9105a1d4c39c928301be0f8c1f28ea3028a38f4756803b0a32098429c8e8d0aae14ac50085a91d3e15cc85080b31cad09865c48261109220fc6e28571173509866a9838f1731081e1f1803f0e7e0f5c16987390ece1ddc34181538e821f2c07c87530d56387a0a2cde50e7237b2088c037040e0e248e640df81f2389a01fc03f24fe051407c80df1d1e080c08887311d4a1cd41eb87670f961d4c70283e31bde0b5415585390d561bec661414581f2080c08887310ea6284c01f40df87c21dcc07c820302221cd441687311c0a00fc1f183d704d2144406f8571014a0b540a282850f1e054a0a2c3d707c6080c0888731007e037c05282d507c21cd413485110ece1f2c07c87531c0a0e941d186ab0df61be48f2849d1a6e0d74734832f04c1037e1eb83e10406044439a87310ece1f2c07c87531c0a00fc2ae83e3074a09ac007809b06ba42148f29285059e1bec37e80df24fe0512135c03f24fe09aa142c3d70ece1f2c7298ea704f7138c89e426b9c0a080c088873107ae0f8c16a929702a60f8439a82690a221d9c3e580f90ea60e941d1851b0df61be46658ccd1986127469b86ad1d0d09a610192cd007d09362ae90cc848b44f44a6883b108a211c6ec422583320892088c27b1c4500fe01f8e0480d71c246c28d8312fe20dc975403f87c60f8407c836304061d9c1eb83e5022200fc3528269048a09ec035826b1cb101ae13d80f9040601ac088803f049a434413482450d4a0f8c1f083630ece0f5c142826b1d190a16352876707ae1a2466b8d231c461cd437d87cb1afe1ad46c1427b8aaa385a134c20302220934868803f00d60f8c1f080f906c638dc1348e33252a10a2134c0f91c7e1a2466b8d23054e38c415686fb08510936088803f0d4a0f8c1f080f906c6080c3b383d7049a09ec1348e3c84f70934088803f0d4a0f8c1f080f906c6080c3b383d707ca09ec155803b04c63964134c735252a1f2c134826084f70934088803f0d4a0f8c1f080f906c6080c3b383d71bde37b419a826b8e6a) (ReplayFast.packedGroup 6 0x364c079899d1102266c8aa83a31092100c20680fd04ca355c08084e9076e12ac6588d790ffa1712080c4030892119c06f8dd319621e74086919b078d03f60708d93081a37146d48bfd03e23744079899d1102266c8aa8849080603f422491650f46171a07ec4e909d6437c2558367026e35e402b838c81e736a46e2884908062b342fc8db901fa2ff40f887bb0f7e1dfc3c086a51ba6372c08b8cfd0082103413680d301e604048ae898f08920b4c167805706ce04c48ca84ea822f100c3dd87811b961dfc6e987bf0d4a1d543a787a307461e943578dcf0f6204e43218d79258612ac1b68c5704e213b40878d57123e36ec441857721ba0a8c3bd40fd9b52100c6e288490bf236e455c80fd19fa0e2c6ab91631b96112420187bb0f7e1d3c3bf86af1ba6373c23f81391b3e24846bc40fd9b52100c42485f91b7203f40208dcb0f021eea070cdd11b8a36a442480e1152904562fa854e81c337446d48dc5022a2ff407087851092100c4c9899d22de22041d982b701a6054c63a81ef03c213ac2748cb1094e12ac2548d791b3e2e6c08b8367040a4164049881d19fa07441248d5705c60d7c3888a1082a726744408dd1022a2ff407088490806054c37890d309d6139c4b48d79196207742538d9f022e110a0a9cdd108061e14070899322de0adc06983b304862674440811517fa0eac4248acd06ce07f40ee81e9173632c40a9811719fa0db41fd82491af2372c6ab84cb0126207437d80bb03a21564190815f05c907f66e484e91962129c25584a903fa045c6bc8d9f088705740e880931735045607087851092100c54a81f11326266c4ce916f22aa22041d982b709d6372427490df048603741b38cb1095612a409b8c751af2367c02b82a500da33f46ab82d113c61b446e540e19092100c566844908be1184231844b1aae31d46e98d9f22be1f742218d7919622a544c9899d22de2204869836706da2e6c67e86fd064a090c84580d3022a2ff407091431b710e2e2fc91631b72372c138902481bf119c06f8dd286d3034c02042a38fba367a06fc44d08ca367c63a815d098e037a081c49514a501b62408102803b101c1b3836906da355c5cd8da9090e102c56f8dcb0d6a1e0400e86450a1e129c25e84c103ba086c6cf8cb117fa0e74086904b0cb900761b48d5706da36a4243840b15be372c5cd838b1b8a0d9c41a806d0a120fa4151801d17f901b641a9163133645544cc896713220db46d487810d6a2e6c14184070f4a086c1058bfd196201b43ed875b054a197a151c7a5080a12f425f84c11b3e35e4658839d050601b4451899105461f6a378c4ab09cd0fee6c98dd10e0a0fec378470588921bc66e886b51b26093c48743fb87f6374c12786b5080e112c22f8d9f1aae457c6bc82af11c226748b1883523d11b9e096886d0f791b0e15786a99b3e457c6bc410385c6040a34fc79315750e2e110886707151a6e01d91248d331e540fa43f7a5b60fda341c4090cb919ce552809e8cd7264c74246618436440232ed1c90f79191620584870a1513963d8829907e511ce0c081831e5108b60a388ee84570a5401142098cba1d4433041b98eb208220b6c149015e18dc2f3807b007e05b489981b9045619ca104cf8f11be3dea0dcc63725ad05b60dc81490c6e02bc03d864b0e82171442e86d5128a12242df803f21c2177450c85e709ca00c421f92bf0b12263c40c82cf0c8a05b20dcc637015e048c0dc8765255906e6104866b08e61f1c4328a2d015e052431b822d007e179c0cc81b90ce7206495f4209a26a02bc0a486370cd611cc432822d0b561f1c3a0873b024601ec104818d03b60f9c167802f0a3111ce31b80af02460524239466b824618dc057814900f6203c239d2af0b8d11be239846e845718dc2ee83e707c20fac1f4822b10fa130c325865b0eca15dc40785c68cb7169c82b860a8c9716fc49385c48c8b12f426390868bcf1ecc90545dd8a8615ca0ecc28d03b116660e182268af71a54304451d906621a2280c71310d10a6e35089ed053622a227acac30a2d13c605990cc896b1ecc3d8852a855b0c4c156448b9bb2376c4228db08913106420d85c488e711cc6a388371a8911ce41f883b1acd11be6b58d49108a35a2222cae51c8510ae18e92a4885308f41a6917684d30bdc1344261854a00a413043ff87ce0f6416a43c58d9627821dec0f521e9046e08d90a48753452480f82ec855f0a0c1b682ae85431e941508a7b123e264427682a385561efa150c2a1054613b48f187be874f06347f941698b9a05a20dfc62d037d0e662c2917a872b0c141c8c2a5224d0e3e209838d851a0b321c4c7891a750e16146827505a90df669d81ab01862a9a0d3c1a720310dc617682ef047e10d451c43178b121462185c6e9086a28da180c5590b92153a16dd29f06b90b5e21982f1047e23c2163d09105590b161608c6518d220f462f42c18582322c4208c7e858320fc4248c82855b1b7c84282390cfe00dc222429d8556449a142c335102e1c3213fd29f03a909d61ec836284e7015434c852e84d71a24134c32f21a9069e0d3808a84cf4a446194261807640640d3910c84bf10fc32188ba818f00cc06341e183c237220f2c4030f06079467c8a79078907d620b87ca83b3132c8f541a98b9618120a9c41920f601c482c824307da2b5435282d4828b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f5c70c8fd5014645cc3388ec30a3614dc01e875b09ce099c00a88851f1224ac29386850db628e43978fd90c321c9c7e8480da4de49b43e885530aa23f5c7ea8f13221e29fc44a8ec30562139a405ca3105291ff62a88fd88ff7067441747f9908e0de23abc5d10ead062e02190ed1256022c0c5911e8fbb17244e6843e8fb728e48b947d38aa23e6a3e8c5530aa23f5438f8fd28eaf10f43ab42af854e0aba3dcc61b0fc624fc2b747ab86ce112426c850f19d117d618183af0be91e9638088050e9507ae890819f03d50abe015818506060ebc1578303075e28123d0c3d907851e5e01589408f1f0c141818fb08f13159c92e47798dca41fa3bbcfdb1fba29fc762476794ca3f5226ec71d1f4a13747ca41d187e20fac0e892188ec70cbc61988eb13951d6e03e80608eb30c34219909c8eaf447c877819d064e05bc01086ba8e0b154c38292688eab102c1e147518dca15940a3911d0a9d1d3e2b28857028e44723a1c04325d91c9e2b381468e0b154438287331fa51c7626c92c88e230d541764705a4de29fc382447186060ebc3f984708e0b0d142a88ec31eea3e6c29b84e705621cbc49e92728de310dc6ae464580861912371c43505e1062e0ce832703151b1e4c389b90c0910b6216835105dd0a5618a872101061b642b482bd06aa46748c49177086a08fc14a877b0e3a1724275412181061b640228569057a0d5491581210d760a5438e8721099e17fc27546c38086449235ac3af189d1abe19391148d53173492981688cbb1884837430986121292322c33913dd0bf617e89fa8bef3bbc17845f58d1234ca1becea91ebd05e60bc837c84b70bf412d44c38986214c72545eb89b60de2133c32f054a0bdc13345db831a10cc8e345d78dbe0bca2dec7a3081a0f222c1c2910d8e27aa2bdc0810ba2235a295c79f124503b68c790d1087e45c409d85ad2561039e41d883f1769000e076800301cd14262648ad9076113ae4b692db072d139e29b910689ab0d542ad86e505e622cc14a871d0e5617fc3f0891089830c3418a84ab9f4215547cd4495886606348dd82f28927155c29691f90a55121e8f790a705560aa483e447b85e611ec176447f88fe1254178447d81262ada0efc77f03bd11ce20487be82631ecc09841df88061ee40ef915688d30f7c1f5850a889f3cd479282fb1e4d01c603890fa888707a46e4421f843e44021e9c4a913f20f4a220cfb120423e82213c3dd07da0b521fdc28d234d0f4e3e884a908a2109a1e3c28d25de0d8a1dec307166d0ede29c89d08767119c6b241118d6604421d1c839103d0e862b0857a858f0c74163439f8aae14ba139c56104e50e761d191f2871f112445340d791a6035a1c6c17311b10e2e181903086f706ac79d43698bee075219dc791227d0c2625184bd0a210b9625f835c8223102408842dd8136082c04f42d3882617aa159c7a307950abe0058252854708cc150c2a5235109b62b3807f0b961b8a124c94b0ce507f61ee874283c33d14796817b1f890766940844b08c631620c4cf7906123eba0bfc6df08660c548c682f082a7010c0d28089027f2a5c46641379f3e27f47f240f59d863ee47eb92351f35038607a80e1030605fc7974135801e004c2ce85830a8614b2098c7ad0b79045e222851a82070d4c37282f305da10b41924101806214640a6858d0b1210fc2a18ac3087a46346af40fd806204fa07ac0e11e4206147af40f39e4e06047cd40e19eb211cc7d540df8b9a159c483406d898212fc04e405986fe0e3a00ecdd11b52100c0708d9301e626648fa801d081e01646ab806d08922b7c6e580df1ba611a42288c751b3e03d419d919f077a1d8467e82430d6a0abc6bc84c505c6110206fc40f08922b7c6e584031b8e040c8ae8c7519fa090c22786b50d8501b602c8d5701c2364c00e840f1ba203cc6e2806d1b8e040c24a8c7519fa2ae456f915d1b72372c12187830bae1ad409a406d80b2355c6e880e11b2603cc4c989651b5237144248dd310d21dfc7da847b0926367c63a85db22cd016600e8dd101c2364c079899d1102264c4b288b91322220c6d48dc51092100c02c806d1ba621a43bf8fb501be31d423e8d9f09521f4486b84e705f61fda06fc1ef0bb613ac3fd836f0dde33f40c483691b9501b602c840f0746371c63a81ef03c213a42758cb1095612a41b78d791b3e33f45cd81d908fe0814727405988ce11946e98dc718e900766e880e11b2603cc4ce88811b523714424840301fa33f4080801d1aae0dbc06f90d31961007608080fd19fa37146d48bfd03e237440708d9301e62674440899b22aa26648fa8849080604c40a984d5003a35e402c810d196201b46cf84511ba61bf408b406da2be01b46e9846918e901666bc82f5080604dc0998027054201641cf839d074221cc6cf88e905c60b7473b415389da3e942558d7906f62e6a098c10101fa33f46e28da917fa07c46e880e11b2603cc4ce8881133645544cc91f51092100c43486fd022e13b425584a90d51045e224840306ce135400e8d791736457c6cf839d089e31d4192824304e2372c35a8117054204da08bc3d3021a0acc6588057012607fc05a410181fa33f46e28da917fa07c46e880e11b2603cc4ce88811092100c27484eb095612a41b78d791b3e355c23d915f10d23ed207ecdc51b522ff40f88dd101c2) (ReplayFast.packedGroup 6 0x3f3a060c71f01810d96897831e81831c9437680c085af1b6451887010e4245e2064cef305ae47b42e6859101910af65ad8c37042a34fa0c7c32d05ee44520adc499091d04261dc82a71d6d0306060872302b503263b283c10ba603240c78108855f1dd42a7423b81020d920adc08500023e647e4815b01723b0429c82ab055e498411d42af80023e647e48ec1055614e404280b91e5a009c80c888521da43bc52383271f0e277c11dc2d11685056e0008fc9145e00047e28f991c2a3cb411d815b1f520abc7c382bd1ee60efe19483ad8e423f3a194c2a7030a17ac26d88a508e10af604180310cfe0ab41898239057a4212157c03100860004540889300ce234453282af1ee5056e11d80011e5a3e6436c804314ca3dcc153802b06523e1c18a86af02b50ca615386c2847700c40008f991c2a0bd411d8fa905f20c0c7c38f7301060ab411c90850cfe0af621c82bc84770bd40008f2d00623f147088f991c2a1b6402187211f9e29947b982f7054e00ac7c3808302b60c9c87788990a960ddc26984e31eba146c28c81170cd228e47e38801086a439c250818d1e89056e79690891e8a07840ad40c181823c6406083be8347020456340c1945a03040d1872d0651068e060823b065215a47d08f351fc60eb476482ab004e2464446854b0e563fac1bc84e303463d921d6ce2524cd0ca60008fca818328b406042959dca3e52120c2411f51048626a81211ded090626e920920b9030639280c08243135477682a71dcd036e3cd917881a30904011858101a1030611d87230181031600c8166818300047968f991f923f145328f73054e0a540908ec1150e22342a580c11f0e0c542928fa881832a1c446854b110e234442f803d00560a9c0008e131c1e08cc326879704a6194c32b80c1018a030c1d680d901b63d145458fc706e61c841948fcf0eba18543f685e082430a540008fc91f323dcc1538521088a048418f44459f8a3cb418a8444852b00047e48f991ee60a9c03f86d90ad2153c7e28e111c2a3cb414a8fa9030a0ebc29a82d1182a32f40cc83cb158a29c229ac03114620f2c6188b570142066a14ac0011e5a3dcc0158fc91f320a9c7088e150db2148429a8ec105a200f45438b39110e02f446885790e02201c14a8f8704661e5c12980c301b23d140c68c148af33f247088e150ca219ec32682951f0d14d67e28e111c2a3cb401887b9088b3e1c119843f005601fc36c85690a9e384470a8651088a095c7e388cf21d22b147a287e3144a1fec7ae45258e4217ac7e7423b945a08ea273c2f9060641d226ad1ef21460aa483c43b9a3de41121cec3d707c60b54925423b800208ec392872d1f9508ee000823b073a0ee42738fa109ce0bd400085211f963dec7f18f351faa11040dc802912321b941aa92c109aa221c8448421115e46b47a644e78a4a000427345258002148439186d905ea38547088f7306060bdc7d48f870e2200543dc439d84760004290839d1e320efe00087231e210e761df839d09cf1c8c7cc43bf9f963b248ff81b8873b1c8c7608e151c223dcc018830305ee3ea43dc8f86847700041ce823b07733c443918f18847715a411d87231faa3e847f18f35004e2464445887903463cd47b2812d030248443958fea8477015c00082f510a215a403f80371f3238547e58e111f0e19fc52686d91462153c17c87010af23ea43ec83bf0ef6109c1ff823b0c9e1a5c277827c873b00041ce8a651e310e761ce83b90e463b221dcd26714ca38921ceca651f950cce1dc894b21310b6e84c898c81370b6c04d42bd873a09f20d4ca39104e06a2151c525110a24620b5c18d086e05aa000c00124c50a8636e8ae280032994000926c83af0ccc40d870c8003154c2a88fd500021c940eb40018002015c2b684e70d4a0b4415485350542021405c8b4285430a840eb85530aa21c947ea42a18aa615447ea85510002139c0eb8a87056224f429a82a1068a488c32242a1901615440eb8fd11e26139c0008a87056224f429a8a8b0ade184401486d9110a24ac7f88593250601fc2b482bd038610742e48e191f363d1c00f8a3f1e5e030c15082a3045e3e241aa88b305da0c544c6480b83ae154400084e70a6a2a1c3abc2b1127a1fa42b741d789ce000451587268003154400041018dbe0c5484440019d86000493181010e4a139c7cd82a703ae010c94185351c323e24018843f0106146408b86691fa228e43f4856f127643b452d87571e8d1fa630c86458e423f620ebc2f70d850406273800124c64a0c29a8fd70d123cfc0eb8645126224cc4868f9b130e226c49e87090e0e447c2b78327033a17a43f48345224238647c481011e8d1fa60df8fd08f731b6418a880a800300040168f128003498c00084e70a6a1fa41a28f130ad201fc9418031145e3864797814d022e3d1c3dc8fd08003498c94184e70a6a1fa41a28fd71f361a241538269087e194490b897312e225dc468892b121623fc4f8870920820024000832704ae0bd40188e191f123eac28c86df06e11fa60518f128fa32a2451c475b899e09ba056c0ad02924afa273c4e724dd141601f85048e4f15447eb44e7a156139a2cac5511e25011e01f804688770c3c21d859489cf139c3e94705829604f412443d388a20f4a29bc4350fd1149e0db83a689cf49bc406926d0e0a1f442a992830aa2)) (q (ReplayFast.packedGroup 6 0x3f3a2e7c5cf1bd50cde45690f28283012c4d440f9828218e42c783370cc603e42df47dd8f6214c23dcc32109491e8e1d882f08f1f00ec152878f04c51e169318f608eaf12440b3461b80023ee21bec61b06f904268f78108871b04b41c64455a1020ebc81942e78eca4b2a0b2c49b08a901e681285bd00f103e601080f88047059401142e385ce0b8c93e854e8e4b3f742a98fc68d370aac34d46a79022450c4ea43bf906a0efa32cc43f25be45c229ac535254118fe3c0863f0d4e410c32c44bf8b6a145a15cc2b9097e47da27bc4f710561f842a74711865e1c44619472186060e4238fc335007643aa388c8eb0e151c36337915904b91bb65798ff88b3f20c441583d90ec21f2a295c59b0a5503360668ce70b3d1b8e2e587dc8da7188c93a412f8f0a04ba135c2f704d517de3b886e28a57159c36940f9802603e226ac7b30a550f8e2a485f683bf20fc0ef40ef87c603ba1fdc6e909a90dfe372871086e30dfc1fd42c9a0a60dc2085c10b05911b9e914894881af00ac06b412f825e1b9a371c7691abd097e12f90d081df0fb407746d980fe4bd215ac405056900766e08da5107e0072369c1c315e90d161a290628c4b13e428381492011167e2cf81268aff2d845b1883716c903e62bf80f90b4d1646041807f1f260cb478e43bf8b220efa310c04b23010d961b286210c4a42d483346c3900210c424e46a9809615e4029469783961aa232ec56104e6194e25a80528c9b253441c88431a310d961b290bb20d5189630e861520c9188631286210c3241b22c3d2331ea1014e0298ae107e5115622a8fa887830f047d443b387663ed208fc11f004511466348c67106e319201aca65006907660ec8c4718a2114462440e79772039c5c78b8c88cf2d442c38b4e88b7116c2338d988c8b358c6b088451a8517be4a68d0b1a09133e26784ea8bd732045cf8c8d1911164630c861f1fa109be0e4826e8917122c8388dd7107636b22bcc7b32389137626e8ce11b45137626e846308ae366226ecd8b08a2363a229c239062609f21e0cfc5030a3cb21dfcfc507823f1a1d9cf39030a3f621d6c3ad1a6e0ecc6c884531b390eb62698d8d1a6d0d968e0865c85af128c250840b2309069e01d81a6848304b401d8a9883b70714414841c83830eb4675407d80fa44620bed1ef20bd03062678e4a806b07047b981c101823edc494803481a330b44238c24806b0704068872502420b447088ec11f8a38547e48f99006a05f478880b9007609047a281db02163f1a120c6d90ac227142a78e151c22068c0c78f87062a10cc1788701047e201c8de417d83821c94068812105a209040be8e5a848301447cc8fc50ac202f412082f70e423e1c7e7835524564b74847820b1f8e185466a8cea8483090416b80bd132e1c847e780511f8a15847e3861506ca3094663821514961bf46758719075b341c41d8d0886cb01442b0817d211d0b5e51681e08483158414b817d8e2a284a01ac1c11f323ea418180d11f8a00d405c8b3909ba1bf45a8403583823e647d483031f8a014401a8f4502fa090416b836516710b5e0e08fa91f32034405e820b03fe307426d83ac84833d147d4826f245609047c3403583823e647d483031c2a3f14708856101a21b6414b81a306aa0b5c01a83bf1e59108e54491bc852f014472d8a610179090616c8423063e451465f41db9a7606ac44988af144a28b479641c1a4da164406885511d860704789824103b63f4401d853b0eae4462120c9291fa5076e70c9283021507062a88591052e09042a887e901a2154476182a90a761a942c8872505a2076c0e042418aa216441208297933e3f4a120c5511fa20344761859105521c947cd92dd064e0d5414b886f1f11076e0288561142633cc38a908e838302f45a14117802a1462085c96b001e005c08b40d18bd60774068810b23963b4c0e08045005a15a403f86d91c223f148b8843f03b6153c82385790b5a4a8c2c485a9158609cc3178f451f8e28b43ec87e70fc20b3c2de841302ee185c0ca849f10d2090462f45eb81a207040858a031eb9042e0e0810a84ff09fc04c41c18b224a0c068807f0af217ac2c881c101a215447e88f470c36411c2c98a2d116e3cba2bcc0310af117ae2c880d10aa2280c7af41c181a215a436c81c10b210f5e50e88ad03ed0706040804b03820f5c2a741af9192231c45790ed035d15e62b084b5022d0f5e21f84b5158903462f58ed301a209cc39280bb144e440c4fa41db834610fa085c0c11f6d041e7cb82f71f0903462f5804b12d615e453f85eb020e45c402589a9087e19a42b084b504e6182401886d90b5a4ac436982cf07ba0f5c1ec840d082616a40d1852b03b628b4113819910020344280810b1f9d041e21f866922e2158425a8273009626a4304803114fe1b6494181a30a562b5c51692a30292169431785a900820b3c2098107044e0664400850101a2042c3fe40d19002158436c89d30fce034418a849c8bd703047db8591818249c21c5c38b1f59160617b90fe8af303042bc8a571f6d15e60608a5724e10b5e2b4807f063e0b5a29ac031062d04260848ec686b70f2c3d1867b06b5149612d8f8889bb1fcc1d644d5862a1b8a222c02908890dee0d2837a89332bcc2f74445854a2a0447184451129123e219819a888b035c02e41f789c6188c0fb43c18c2a) (ReplayFast.packedGroup 6 0x498c2b6803525060ab401b917d023d0ab62b6803504fe01542a882ad1fad047e823859d145a01442b1807f023e146a156cf8904ce3dd214bc56301060b8a13fd2630ade01541b3856d006a09fc04280b9070a0b448f782ad168509fe2b680350ade0154941836704fe02e41c28f1723de0b441be427f8ac6472c02a856d006a1b7c0418367052e0c54292827e852f015402886df0106158c2a7802323de042c15682970aa2147e7d583031ee90ab629d926e852f01541b380510dbe020c2b1854f00460b448e5856d006a28b450990471686330c871857d0b4a1d2c05e86fb0a3e145c14b858d254616b41a6894b0796170c20f427f855a02f4167827f100a068c38042ad862a10a436f80830ac6153c01a85270eea1a7450940238106421411c803700460ab22b7c0550ade49a4941824b0ce245cc00780151bd609cc2fa8a650ada00d439385511f561c847ba45f587f628e22b7c56d0ade00d44cf8f188adf498c2b785950496003c13986711bd645cc53280830ac6284c39786cb09ee411c2d586df01064a0c2fa80550aa23f647ba8fd1054a18642d485ee8beb1e6c2b190470a9e1f642bb91bd0ba515be94192630abe12d404185470ce245cc2e58deb14710326309861f201d008636f83152122032401044c5851a19ca1ddc313210a277c55a84530852131427740c9819210cc80b40c78066277c22983bb018d132e2d0860e847700cc11d411f8996047a1bec53b168501563e985511d8601542b682bc855f16a482340558aa2186c02a85510aa63f541578a651ee90abe4cb87331fa614ec15482af06fa3d7c2b7893d05620194096858b945a3cba157c997055e284a02ac5510c36154402a803f0aa625ac7ea800f0496042a02ac5510aa60152139c7b30fb901f651c82731585015602a807d24c515e63378459100a128203ecf131fae3f447c4803b067243ac40b857880ab01542c58fd480ab3f5402a873300f90df61be8fd08b173f4430c85798e6e3f6203ecfd31e263dd429d803b00f9158601b89f70a3514ce4e685168a4b1b7c18a854715ca1e9227ac6dd147a13d228fc5470eea174c76e87e70bad0e1601b89df0cfe0c4c11c838504f10fae19c89ca835306a41f5451d8cf619a400a813507f61dea265c4b503b509fe4c5856300a201fc13f41498fca0522157c0a71cb64b3c2b1807f0e660aba13fc4cb04fd139e8b989e90a2d0abe76e871b055d076e33d81da89970fb409185330d3a42f415743eb802e49221e1c23f05d9015601b867f00aa277a139c135062d01561c08a8e80a706348ea40178abe25ac2d0862d096a015400b81c51df2014a0edca750345042e2af84b50215005e2af862d12d61684007801707f20d620d4c565096a09cc2b0862d0b4228040ed869519ce06a48b543a18ac601442d285a104fd0d8e264816e860f0c3c12e41918c5648ea0a4c7e70a9d04fe3808805059d008694283150dbe040421982f1004208f411f8363234e0fac1ec84cb247a201c92c8700805f060c30b802e81470c1c7e5407b8b9a4392017c1a5027e29ba000c00114fe498c0008a7f1ec100060c880a3009628b400082cf0a0600c431c8621005e00d44028a5922e210fc03c86fb0276052424e402f859e00043a3802f00f5064656b80a281f33f7c7bb8c331f15028e3f482cf000200c401f80a31f323edc7e4804b03221d1c7e68a5922e228b421f8f7300f23cb432882a701f200ac8c18f86829319bc1d0924281f320142818315093a052431c85e7086a14d2051c0a300023f240c88fcd059e1d1c7cc803f14ca3dcc1e180f91f8d0f0e4028e1504d63e1c04186df062a1c04572854f078614d207cc1910e8e299429081910bc615ac0008fc51f9a0b3c3a388051c2a3f247cc803f1ee609ac7c380830dbe0c542a78701158a03e20c8c0351ec103e607c8190878710d44108d5c8753049425241919e223d148738f2c81f3178c290819101f10e862d588688457433c350822b0a3e0fb451440018146000410942bd806a498a000c031057a000431086d1087d000615e8a7f00023d821b8c5551f7d0af60a48031007e0b3c31c85e70786188456b82bd09ce00d4532843f145a1464953835b0ca21bec37c813b248616ac57c829f0c7200c428e850706e20ea41d088f70aa223447ba85251e5d0e8626983a106ee0c0c29744e7a4c60af601883c314aa2b5c3108149059e18e42f3803f03ba015c7d48f61006a299421f8a2d0a324a9c1ad86fb0df204ec1e092430b561474269850706e2082c10a83a909ce0af44e18c0b18622ef461e8c3f021a1e2c35686828a3b21a433783ac87871fa47d48f61006a299421f8a2d06b61bec8678fc91f6e3f347b985f51e590e860a486390bce134c2c5862485873fec197901084cb0f2c50f83c308161d8428e41418a4617b2017c503009615842bc802f007e0e840a08a550c421824771859d0b4a0b0c389826480f700fc2b086090e261c5403d40018002154c7df453f865a0cd47c8452f9efa0cd4783450190f63e9a268c3bd18d910c63768a7c859f1d3401a874a84cb18e430685010f821dec21884d103fe127c13284a080f7012c4d487b30b4a09cc2e186390b3a15842978ed30742052430685010f821f1c3bd86a9059e10c429f807b09a204940ff849e823f14b4871811e8fd3000493846638ffa))) (q (q (ReplayFast.packedGroup 6 0x20c01f8471147246f43f387e110b606641f186ff13560d4c1a78715023a339c1138699185217ac7f341799c323f447978fab237a05e47a3476d86161de42e9469b917207ac0b6872d10da1ca4341c555078b3f4c7cd8f8905f61a6a0dfc001007e06fa1b8c3af0a490b7e359884a83d7236416f8085078a400c05a847103d61f7416f83c503d628b48b88589007e18a42c6856515ae11c41b880430aaa3d3454f8f34878b00d438d81eb91b20b7c04285f5200607ac1e280b483d717d416f900311b202140f580b48acb15942e687cd153907ae16f803f145a45c456b85890b1a3ee47978e19153a07ac7a342df85be0f5e7af84710fb90b7e16f83d7145a03a21ebc8b9145a1cac16f876d0e5a1a0c3d28f491f3a3cc41eb8fe08f4b1cac2ad88ce8edb0b7c45c872b0e5a3f447cd8f471fb222244d088c685bf28b43d282df1fa2060479842df8f4a28b416f818108e2227a16fc7a5117223640d2808502e22bbc040872b145a156c7978e191fb23e6c07088a309c63b0c8b884710b1216347ea86e10a9e2ac416f91bd0ac23e244e78433011a0c9c3b648d98e5a22e2467c471119d22ee76482411e691e9645d84710f4a22e439584710e5a22ec2ad88cf8aaa06947f58fa103ee231c8768add223e3efa45dc8b911763f443958a2d034a3cbc7ec8ec30c3a04b403b48bb9fa222e48b8858d0b121cac238872d1c32385c45d857b0ac24b6245dc1a51fb23e6c7dc88bb23b123362b692770ade09042fa48bf830206940fb88bb952e447a45cc0350f0922ce0b680008213042482240cf9f363dd47dc80cf1f110ee602b83b8915b15547dc48ab8f163f4a453c5551fa1229630b909e854714e4151481b8c46206a451c12d034a2a4c54b922e913f155479a488f82da3d5a444c1a523b102be0578eca873b0e7433e487d8aaa3f4a43dc5551fb121ce3b2924090df365c4a142ff8caa0aa417f90fc90db155476148678fba3d7a431c739016921867eb88578aaa3fa2429cfd702ee3d3a417c1811fad20a61b384d1115505d60cb81751625207e01d881e904f0bec30c481f854a238c12a47f58fea2c8a40ec5551e5d206e27187ef111d0e0e3ec8382903300a40138f22902315547eb432b86563d8a289c3150dbe4344398851322ee203695a9140901733fc2b885ea900f0c147bf48038ab20a8436f86e706021dc49024499834a126453747fd82ee186a3fdc559221110ee0418557096a46f421d47ed960a15c45ff47e982c225d23f2cac11f7d03fe07f83ac8f672bec0cd83af178243d462547738ab2051a3b8c5590602007a15ec2bd1f410f5601483d48d4f1ecc2b040cd87e203321c1c0370d4d0ae61c182b8830b136c0c2457b8ee215ea011c083004513461b384d08bef1dcc2fb452b8b9214aa077c3db01dd11c6391803486530c0c1944185830a11c23d5c1dd0f5515ee3b4857a84fb1f64404427984f2294413e416b8ba205aa3acc97b0a921d623eec5551ec91f4e2aa8fa08f8315547f547a58aaa3f723c5c5551fc51d362aa8f7a8e97200c4764727a4ca165238dc5550c411bc62ad80348ddb00a401d82a514d11b0e91f8a6e8d530fb434e90128d230cd48878abd23251a0e0d2819f1e9119be1348f8a81470cd419c8f808097012c05141658096059222ac04b08a90f0602583c08243012c09041e180960782335c04b1bcd18fe0258e0e8c4f012c7e646258096384a310c04b1f95187e0258ec08c37012c7a2461980963e1a309c04b0c4d183e02590ac8a7b012c29e4541809615022fac04b1f89165602590b68afb012c749456f80963f1a2b6c04b1e59154e02590b88aa3012c76f4547809641a229dc04b212514c60258fb68a5f012c840452580963dca280c04b1f9112760258e1488a7012c788443b91da4bca1bec37d1f150f56154865500c64b4c36043c5a26a3d7a1c9d1df02dd0e168e58e0c86fb205c7c94287850e0f521a0c5011f2d0c6e80d9014857b3dec15381b906e5012e2b682bd00950b8e7b88f971f7a03247c2411f823e0bf212dc2a10a69047e8c5825a8097012c3f44041945a0102023c30f00621b7c5188a7f087e14d402383430875010618d84ff087e14d44ff804700821b0a02ac535029a2004378404b80aa00c4941926314fe047c02a86590682012c2b680ba84e70fec21a82c9047a469c24e40c9854e0322025c55106fa015401683410aa64a0c7e88f5f1e263f5c7ea81a500963e2419c8a8d11321cdc4c389cb1fb1012e21f865922e2012c13992a714fe0c3c17192430b5a0e4c317437d95ae01521a0c055009615b4056c0ad00010b8e2898341149108b63cf822c8587182c2e485cb0ac10ab636285c680cb009c44f806480ab154c02a427f80b62bfa125c6e5219108262298a51156901563f480551b7d032611982f72209008e011854680ab498c13f805506ce0ab42b6803506be02e453280c923de0b4459d8b430a760b0c19a832d212d03265328a2d0ada01541b382ad017209fc01a835f0d4a092c3389173001e00544b586910e5e032410482e30ada00d41be42e396e22cec2de86cb0daa2d9c5b983c516e908261b3835f054a016c2978b711606082481285b912ae2d9c3358b7481930d9c1af8b6d070a0b8c29f85311e2603242d48b94878b0ff431f4385854a14ba1bec53f0b290b8e1e28b42855b) (ReplayFast.packedGroup 6 0x21ac21085490ced021e458870f0562225c54390ef1fca0cd47cf40738d9e1b24878864e8023035c00b80b9226a00fc0d4902f200602cc316824b145a15640df81bb033a0714102820b03fe08940398601010e146428b85c7002200dc36787930229021e01f80d7010a45fc2d5835f010e028c29f8fa2810f00fc51680d7010e224c457822d14ca0d4c8be876f0e8a21a430687d910b6282a116cf3d144a3c8a039c03f01ae02142df85c50c0a45fc42a835f0c960fdc03985871f4a164450542258b12166c2df41bf807e28b406b85cb06a63df440c8f711eda48d47bc87310e9906ee01f81a9200602cc316824b0ab2035c3058815037606fc8be8f7d0e3e3db20dfc03f145a1d1441083531efa0ee440c8f7121363de20ddd003016600fc316824b0ab2035c3988a650e6a0d1c7be40b9807e18b4801824b0ab202042e681bb073e153c27a822c802f12d42aa80d70c4e132c0df80850c42140400b87330171005e338851b0026299429291730b1a080c00b8531145a15b40df862d01ae08948d08afb07960ebc3998525010a084c19a82a5167a0f1c5b3422594ca1494516856d22e6127401d80d7010a186c0f080c30e66084c3768445144204a430c819d047a0892265c621040606a429890a91266226c01d808b15a228ac193861913be149225ac1bf0c3d12560a5871688d3157c26544638ab218a415085e70ef51186431900287f725ac0078a010b42155c8cb83fa887b324467981e919d110d61938af087f72b2429643e387c6301435b8be087c71acc35c8bde855b1cd431a82ac80d7187403543bb81da02d2186c55721c612d4249803706a6167428c87610ede0c2c8bf843b07c502c6058900285d710cc186803f0eb225ec175819d0dd200544d7866b155d0e7e2c48a90862f0e6418b877a87331d843b7843d206e1d842fb434780ae299416880d7010a181c4ba859b06be13d42a780731f4a0cd48f78a42845b00fc0d486372006092c059855901023fdc2e687fb0b36168c32d87df06a60e643a2913710aa08b4009816924ae08448bf85c6845b156428d8519045a0d1a1ccc73b155e132493d435b807e045c1394353806e4b1a13ac43324361252139c6df010615641808803003e163428b423da50a0c5436f8589022e08f451c8ac3151208fc406423d862a1b7c2c6880107f609cc11e827507910cb628c851d0a2d0b2600a851507f61f4208bc3150dbe45dc164811681d70e64075431b86161582176c46108c630b2173cfef0a6109e629d82670a5d07ae24091bf0329062e2b68afb0a4a05e61ad86b4818f19e447e405f8562228402f4033949a19fc01b82c7062608e413c8033018e01341dd4131a5820d4c0d98102823b06944528a9282071b940bc40d7917207ac31b872908e21cb408e82e705da035c372803f02da28b479a8fe31d923dec01d8819020606a456c8fbf1e9a2a1c0bd80c3110e221443588af031608bc4f9871923b9040e31b87290ab605b439681090e5611c47f592c101060b447ee81310c2a16340d9827d020625b42f786990381035e0b68a2d1e6a04247648fa11ef63e3c01d8581103e035c47c42ed9172156c01f80370a32162418d89950d0219b49608161064e020c08e84711c4a1dec3a882ed1fb90c6e45c80370a3216244ca866d0d0204740f586370ab600fc39684710e5205b45168f351fc638947648fa11f1e1dec013832d05da3f740d485cb05463efa176c8b903d611c408e8a2d1e6a05b476480270e5a3e843948fe305560b9c01f900b034e3d3429c857b1f7d0b9e08e84711fa904762aa88b90d3604743b981eb05ce18dc01f81a90e5a11c4394816d0e5628b477482d11d863f4c7cd8fd91eea3ee440c89cf0caa14e448c8cf319ea22344a1854b0ff233ea173c1eb117218dc2ad90cd023a092c01f8037132a1a6c28c86810cda1d3a125c5e7040a48620d9d0f1047e28320bcc2ed0d760c9421a8433139104c631b803f0e5a11c4394872b026205e40a5813d206a0d4a0bcc5190a2e171c2df800f05ce1e4c3e586c507ba0e7c2d341618dca409c968920e823b22e40f5855b0c6e1cb4238872902da1cac08e82d1021205e434180830dca4b0437f81610b12163413e824b05ea0c6c23481b31a1e365c50685d30c8e41ca0d9c1b30fde201a234c2f50ca21bbc1a790f10f461db2125c8b90ab61cac0f5863708e21ca4396811d02da0b4408481790d06020c37292c10dfe05842c6827d007611a428a8a0d232e191c12583270e321de488a8fa488d322e42ad872b03d618dc23887290e5a04740b682d1021205e434180830dca4b0437f81610b1a09f42c4803b21e2040c4b687791f4a0d3c35784688ef31fbc3b6c94d1a36341c34c884119dd058628c8517002a365c17389430ba617540c6816120791bfe45c855b0e5607ac31b872908e21cb408e816d05a204240bc868300763f4c7cd8f75139e445432a832706a616242348515141a465c323824a88d34b048788cc90d760c9421a84330ba50d4e96086e50a32145c00a8d9705ce0bb435d922d0ba50d3e7f386551efd05e67618ec51d6e3b1c76686550fde1854681886f1a0d047645c81eb0c6e156c01f872d08e21ca40b6872b145a021401b89950a321a04336858910da1a6c04192c104721db41c18179023a1eb43d78e1d1c5a11a430a848a823b)) (q (ReplayFast.packedGroup 6 0x26d2031c7e300c502de39a8002815f02bc001408b8006022c057c6170c2a02b639a8f6881170184042808906be299405185e30006022c7028f811c0e3d5c7b68a2d034a3c9c1208ebb087e03b453f8651219e3e5c7cf811f0d123e546bd8c9f0c6a074c235805481170184532800301163d547a98c3311d2444c44c897f13fa3ad40768a7f06563d6a045c5e3000629bc01781a51126225c457911312a617c440a808b18661cd41be408b945a06946ff8f6f1e4637f4116824100aa3ada030ca6500c2000c04580ad1fbe02dc042805708c102b60308f6701123e8c056853f15e23df418c8f90815b022c0568fdf015e02de21f8eca815f01847b38241145a3cda056c6df010601847b380030ff6214c7a780611ece067c00180891f461cd47f681af03ed022e3288f7d01123e8c51686711e6e3f9401582a701163e4417b8afd11a623e42c0408b80c23d9c0018a2d1e6e20bc7148e2701123e8c04280830dbe1dc47ef861704823b2c07691711f8208f40a98fb280c338a471380891f46000c04288b31d9600ec5168a651e6e3df415280610e6a3fb404586711fca0ca429c8fb31f82063c7c8808f847a0cb2045c00301121cd47f68fa311663b2c5328f7d054a28b479b803b1c52021428b8731031e3f947c88329047a3eca030c0891f4622cc765800314ca3df41528a2d10323cdc0068fdf007645b40308a23034e3e4444381ab064e22447a781011f66061439a8fec81131ce40014063945a3ce201cd0cf087d000e3c280030ade00e40d58151011228b42b68a250e1e22bc44b895122b6198c39b808b042500e6001849d0406035c042861b0072018c2aa8621145a233430f814d0ad6196439b80ba80c71e140448003007215bc93b8663102e06948ad8955130e256444d8063129e186c36983eb15f6040430c4063a4ee10d42b740398072011e292804194ca1e1201cc61b01120104193833504261e1401c86190486000c2b7849d0406022406b86df02020c3c39b830714c62bec3868663002a08fc40b8105146215b41e0831707960ebc0ae8c528083186c01c8619093a080c04480d7010a01043c28737042622cc010861f0e422bea020c785000615bc33186150112205c01c8619093a080c06b870b12fe26044c1890d12a624bc8ad819d074e2bec3f9913110962134109830f0e1a010469483430e660e1c1c080fd0a023344154861e80831fcc001856f0112254c8ad81ad102e18542f6885f04861274101863f0c4a113423287d50bc216142ba87830e66011c280861f2152165c4a385170eba194434382350c8100e60478afb031a08cc044833900061e14082856d0072010488b83ab007200ac119833901ae0bd417b80af0426036427f887102ca239c8f84041807204142b6802b0f0a023c57d8233000615bc24e8203011202b42ec85df016e0bdc10987330082140430f87370552198c40b83eb12fe26044c188d10f2e0ac4497825901aa0b7c03140b780722b3a056c039031a0ce406b80af159d00e601c803b015a187a057c56f093a080c17a82f7042613fc39980410af2140430f87370552198c40b8c45070230ba047c08906720bf44748899020a15b408f8651087e444430f408b866a27f456d8a7d0aa200041bd408981ae189a03bc8ed07861dea00bc339157e2b42001c00315ae14c4021800d24ee021c0c080d3153e186c03b871b0b9a2b5c2988043093a035c313820314ca29fc21f8501219e1a2400b805502fe205430c833921d501de04380d70c4e003493b800315ae14c40218a9f0c360604069849d040615543108a6514fe10fc0a68501219e180c3448055002f066c0c54003801a49dc04380d70c4e187c044853115821404001858522e61e12001c0d70c4e003430f808724ee02242988ac10a0200ec09680270302005c0ce911f00ee224c44a88970c46019c15888790cc60394001805d03e6002c1d5829f011e286c30c80af0a4a1bb404540af806e031a047c36f01171cf4109401781ae189c042800d0c3e021c93b80890a622b04280803b153e186c0968027016e0604069849d0406023c072889d21da005c0458ad1064e18641cc873313ae0bac310852515f6066c3d991430fe9023e2e680bf001605bc0b48421033610cc30c833905c22b42044c08701ae189c00692770c3e00ec54f861b0b9a04b40c0855f0b4225ac50080190d0a02240ce819106c611a2044c03b011201dc44c86110d8d021e516856c802f035c313821313fa443c30f8ad70a6100462108155011d003631680d7002e156489a8a2d200600fc05981a9205e02e40068eb11d7e02bc7598ebb018605ec8868a21112622540ce88af121a15548d68ec908421cc4532873502123b1c75b8263031e1a2417a8eb90a524b9c12e400d81ae005c05c9135007e06a48179003016618b41258011010e1cc442b80870e621f4c3988029007e28b41ca86ed054a099c13189fd1e6a3d347c789ad0252224c0618773044a019c0068533048e453a043c243007e28b42ac80d7010a021c7e08f9705c60e547df897515ca09cc11e8516810f090c1dc802901ae021c08a8893112a0ac402e8a8702523ccc7a58fe51f3e089406191ad0aaa099c131800d08423f8c7c682f5045e13d41784115810e090c1dc802921de0c9c09b8a2b22463cdc7d18f4f110a030c8d6853f0546) (q (ReplayFast.packedGroup 6 0x3f4c006829c8023000c0478fb901ae3f5c7cd80851ebe020c0088fd8811f035c0018fd71f36023c7af80830d223f6439d8fd2811f020406b80031fae3e6c4598ec3072a1a447ba8089a2fa3f4a01dc0d700063f5c0478ec300763ee439f8fd321b602ca01dc08f0112000c7618557015e02dc05680031d86009c01d812d041e2a4c44a82b100ba1ac405cc73f1fa502de06b80031fae1c1c40b80b38e823f62057c0031312226c54980ad89e23d7a047c0d700063f5c0b687411ebe3f640d2861d102e023c7dc90d1231e1a142c992aa814727642f9408f8006035c7eb87411fb205b47af88170c3a069439f8fd30d12276a046c8471b8902260018f2e8103000c7ea80890e720202045c3f107be053c2f34081811a02b4044808b02da035c04082430006021470b8fd71c323b0c01489fd1126444c6198f890e623f4c07a8a2d011d02360568089011605b406b80810486000c7eb851f07223b0a045c0031f360224051808d015e1cc404580810486000c19a8fab0a3e3f4c26c829d1d862b5c8068fb8815f000c7af408d80063d7c04680ad80063e6a046c08b000602347d54083810629ba046c0031fa21364040830301460cd40d2808c8147035c0018fd68117035c0018fd700063d7c0018f9b0112000c19a8735011618a47ec86c31fa1022e044808b0e6a155c19a80d70102021486580b5200a144c30486850cde09a4537923f1f25022e19a80890102000c7dc910f1132152c39a8fd909c60ddc15387311fa5022600185f4810302040018766810722644c38335139502060018f7480c71dcc1a94061825a0392021c5cb25b5005e29c8b96801b0bd41864005902e18545a985711a11000e2aa8063001a001406b80031fd2389471180831fba2b5c7df80430d1245c403085890b1a3d3404087fb002e23b47c74083800a035c7f48003001a05b47b28063034a020c7d087411fd6205c8ad8955130e02240768fbe8113035c7f486890e0d020e0028003001a05b47b2861701ae3fa4031833514de126444c8593130e463c8c98fbe80c7000c00280630aaa1cec7f140638112020c0318003001a015c00280d7145a03b439f85550eee3e847df8feb117e3cd2044c0050f15020e006800501ae000c04180b10e89020e0068ad700061564031800501ae1cfc2aa8fe91c4a388c7d08fbf1fd61b8c8b8917d066a138c8bf81b92019018e0028003001a05b43ee402fa4223faa006c00501ae000c0428a2d0aaa3fa47648f35005e00348018f65016a1cfc7f183fb0fc900be03180050aaa3b247118e2501ae3fa40018a2d1fba22ec7b2802f01663e844fe8899130e020c0448feb0e8a0fac01c8f8e8113155c06b8fe91f4227f444c854b066a02047118e250e763f8c8718493053a0aac2ce82f506ee134c0448f7b06a60c343ec84d1031a10dc250408981ae3fa47d0833513fa22642a582ab06ee134c14e82f51c463894121878f057a10cc029874b05e1020e00280d71fd2000c7ee802f01663e844fe889712a622644c38a2d1e6a009c7df923501063f8a017c0030c6e00145168f35004e035c7f490cb1f7e00bc7d089fd246a226444b8fe3130e254c041d17d0e763dec7f58261102e18540a08284805f1cfc3a08fe3005e3faa031c0050aaa3b2401d8a2d1e6a3d3406189ad00c20e247ee4061800a28b479a8a9f001a3d9201cc5571c8a16242c6917f0b9e10ea017c6150a722e52008d1470e820eea002c0d700061cc4002802f000601840448fdb00723b1400880ed1f7500467ce8e1d010a00448878f8b112623445168a65087e45c47988f770ca208f41c54039811200140178f9d00c227f444a890d112622448898e1d1c36000c04290a91f7628b453287351e623ddc07c8fe1030a023c7d6402f800618a42ac800d010a118401f802f01061b7c0a387fb03a214d2017c003010a00342308ad70e620184044802f1f3e3e5c0088f80805f018404480a3010a0d7c001800d08c22b5c39a86290e6200bc7aa8f931f1a3e143118689007235ea017c003010a00342308ad70e6201840448a6505c61d0c7bc80118d12005a002ca6500061cd40178011000618dc04488b3000a178c03080630116205c30a8020811702147168e2b1d9a3dfc7f380c9145628b47c9808f1f85018e3988002805f00440018637011222cc2f18061016e3e9440b86150e62008616881091a12167c11192071a0a341c4228cea800b02240018021005e004404488b30042018405b8fb51d9a27f45168a6511263ce41d988191efe019c46883af054a0c0c1298005001603aa010c06100420cd430a8817002202244598063226226d4485870a80c71c7c75e40218c2a00440ee80890006223c7ca87f30c6e3e545168a651e4e3db41d7873105a2042466f82cb1a0d00460308089015a06940088021102e456c4aa8959129e226c53786d31f2900860448003004200be39a8fa48043018400880ad000600bc39a8fb4802302b404580610112000c04292850e6a00447d28e2d14de00844498f51115e018a008c08b250a0c5405681a50dbe01840448003010a205c8ad811d12a22564457889b14de381c75d80210a263d047cb817702ae05640218010815b02bc04580610112000c0428df91bf63d5c19a80ad00423cec39a84311ed102b604480af00c2000c0568f591eae0cd440b913124a2) (ReplayFast.packedGroup 6 0x486441a8a7703ba178c09e8ce70286052c38282bb0ce613942238a830422086c0f08113024227343e24113983a309460d8c231812184c254811312b622f408240ff8c66159c05491b501fe177477840ff815218cc0e192191a56159c673905a81ef3efc7648f7b06963fa204bc1c30c6648642b38097015200fc82d85dd226e02a40e18d2b19cd025e07f80f714ca15dc0e186332432159c04b82c310421a9a07fc1c30c6648642b38a4d0a56025c1618821084903de0e186332432159c30385cb0b9203dc01f842481ef141403f80f701fe00dc2d940ff8256070c319850501ee487c2b386070b92172c1fc921922fa27dc51c89972452480207bc6330386159c303841d104a0134027800f0b92172c1fc8ff7243204ac53b80f7236a02a407f814d063a1cbc1ce813e829b025c1f98ce7026f1f1c2e240ff838618cc20e88250ace3fdc1fc801b0256486430385cb0b9203dc09b903b236a02a4026804f15f6080c2e18ce7029a1664191914301fe06620a6c1c30c66159c303841d104a013402785c90b963fdc90c85c319ce16649748198826f0b6c17940f7809a013c00d800f01220d7407b82f1146a0e944fb833281ef0c4401f885920b608a407b819882574b3445c41298f22202208fc6eb0c1d042e2ae80a50ae503e677580f5933224dc29e40f18156093205bd0cb027216a428b406180c2211c4208d1a816701fc21382d122724164027823701e102be23880470e6a1cc475981dd145a400c07a80af0aba3ff407c829b032a02cc77e8eff1dea1a2458f40b39d8a3ac40358eca815f02bc08f80b700d602ca07ec54f0602172c4e640f980a2262c823929f02460da207aceb302e63ac2002c471001a29942ae807f0e721cc439a84f71d8a0b447658109000a3b32076d1cb0cd219c44f486a90d3a1d4c4d183e70346075206bd2cd01ad03ae40b8cf081cb31e435c8d130df217ba06cd1bf0992037a019c55d00fe13da000c0cf0e36039410980e501d6000c019856301b2000430f86f10cc614c430c8627076e1cbc28040eb818e0222019c0c70112039400180eb006603b41094033893a080c01940ed8006158c298852501ca000430f803d0de2189c063856f0c4a18fc06c82a50e5e140429c90a90d120d2c4988933130e21d40eb86bd0d7e194432b84090f7628fc4c8856d025629ec1988231051103ae06c866281cb036406dc7370cc501f6334807c81b3031c06786150add033e2ae8002818f159c00140bf899a13aa05dc567054102e68a88447098e027a058c6d105a102b62f781f5038102061ff89be80e301fc001406199e220e4677402b89c6188c675873123dd001e01582a5025a001c030403b8c2e2f72010d2e300e1000e01d80ad14ca00ec058800301ae008407a80b901b228ac06d80ea8007020401d8003019e155439c80ba800700ec056836701ca03ac0408a2d000600ec0b68137030210fc8b8802101ea02c40638a7f01b2433c344826b017e08f407c819b02f1039601d80db8aaa11c405d40d595ca1bec3798a410a9d008601d80210173020439880ac804300ec01080ad8aaa02ea010c08101b6155c056810b0e6a02e406a861508e203ac24988170b2616742f68951115e039439c802081cb02045168003015a031c31b85a9026e145c3f181db01f9036e04080db04be11c407640db8102155c304869301d9015628780db0759011e07280411172187c040802d008e2bec313849d0426080c292878500aa04a440a87110c3104a60228055029a045c18a8429099a025493540e5801a187c24e820301ca15bc040856700fe096c3c240e58c360104292861f010200b4109849d1172189c3fe91710b0a01fc022804715f607740d086170f0a00c42c78a7f0ada065428080c30fc622dc01588b51162164c47488a1208e30cc07285310456186409486891822045c04992be80f3084c17c8618808f011c006861f22e2163c30f844903ba066c040802d02aa060c121856d075e0204016804522e200c403c8c31064a1bec21f41558606084a0a9c6170fc6068419b41418ac601444ee400380063c0209bc0031e09047e0018ed4823b000c0d8411580060cfa082c003036903f60018f0281f3000c78640f580063c3a075c0031e3503660018f1681af000c75740d580063c72067c0031e15031e0018df2817f000c78440bb80063c6205cc0031e2902de0018ed08167000c76740b180063c1a057c0031dad02b60018df0811f084c4138620811349dc30b856e810b06042b6408386061492040c00308a5018e313909b0a01018601380608077000c789400d80063b0c7898e1924ce17d2001c03b06ce003404080d700063f447eb8e171c3217d42ac806315ae3ee43488fd322e21b8c8be917f019d018e001800d1fa2020406b8fd700763b0c96a83950d0a3dd45008fb90d22022201dc0d700063f5c00680d700063e6c7e885f500763ee41fd80030e7e17d201dc00300c63dd401d8ec30bea02043b580b880c7000c01d8ec300c63e2419c917d1fa602140418fb8810b000c0318f89067200ec761800d1fa2280434290d880c7000c2fa800d1fa2386470b80628077000c2fa800d01623f42006ca2d000617d401d800c810714e44dd4011877a34f2006c08101ae000c7cd8fd71c2e023c7dc801111663b0c1ca871f1eea205c7ec873b078a))))) (q (q (q (ReplayFast.packedGroup 6 0x4b041aa86e50aba1cac28b851902622a6c007875b12d904161bf848314d5040e217816681d70f748cc848881bb131c0b181d480ff0d5401f855b0b121634960807f132a19b40b0407fa5820d54372807f0ab6040c098801b21e248ac2678a9a81af2fd45e187ed1806143c2488837180102de72d8493016e284a05dc149088d02be36e86d8801b072c06f8aa100f500165328eb70c3e1cc430f87350c3e02bc121807100063af47668ec3000a007c75a80bb01ba188c39c8ebb05a20424271800d0c52331c6128ceb05ee11dc2488eb90dbe0bbc38092bd0d3e17ba002c61f000a000a05ac7a104c902be001861f0e461ce406b8eb50892090c75d82d102120c0c26c80af1d8a1cd42878cc1020a0032057cecb02120b4406b855d00fe178c39a8ecd09ee143c075400d8e463b2c391800d1d9a3b1440b8eb50c3a01c4001855d09ee02bc2468b250ae2320a057cdb10ae22e42006c00d003e3ad437b91b1015d003600f8eb50df61bdc39880b50ae201fc3fd800d1d9a188c083831d05a23b1c085848d1b4a36ac35b8cea8217309463d86b718d5041e287819718bd041600680dd8006007c75a818101ba3ac207fc7d9223503760b881770ffe3aca06aca8b18a9034e31a8ffc8187060c35282ab077203cc7ca867d085502c615482ab20a1009600189970049018e0b887fd0ffe0212012c53114ca000c4cb8f710006265c3148739004a018c08586a505a201fc05d85670c5200fc352801f145a1cd40458097020e035428b90f10b1a28f451c87fb0db603a40ca86a114da0f6c3e54097807e1b7c1ad82730ee248a428b82c90a35018e15482ab20ed009600186290216265c75f401f8006007c3189128803f00942b3807f008604ac0128505003e1ebc01f882d2356003c55782ce80b3135428c402580b204ac3168a3b0b9600fc0e192190a56007c2828749059e0cf420e85a10b26152406f8a770c3e159c03f82c325d20d6429981e1001e009400a85851472487c36d83270d0a14c430d85250ada00f415280c30a5224b4498893300ce152c43b837280b31414109404b90720e8c80e8612803f00fc0898097038618cc90c8835025629dc2b381dd0bc6168c282811f0b5a16ac00f86a50096018c06987bf1332264c4cd899d126e45bc4af88810c2632b45e6872f0a82016c64992ef016232cc02c8599195203fc2068ca113c6326419284490902037207fc4c507e5016628380590ce5037627484a91949034e2f18567038629dc09586332432025c08985a30a0a047c2d685ab003e012c031883503ba32d45e8861312ba1534481813f0b86166465580d3059a1034651883503ba1cbc0588cb713c6326c192815b0642120465c82d907a6329a069ccaf0d4a04f464a40638d4a20d40ee83f500c6184c4ae91e11206034c5e8813f080a10042e182cd19d9034e2038a951dd61edc2048403179e1dfc5e38bc917960d845e94063979a102465a404b803e070c31992190ace044c08f85ad0b56168c28280ff012e20d409581dd0bc6012c1fa83cd079e041446088c523c2240c4b1861300c613e428185c304922bec539813f063e01e454a8d3080c7018c6d6840917e9018e200840317fd012e031801f0d4a070c31992190ace044c08f85ad0b46141407f8097106a07742f1804b0f7e26444cd899d117a45544af88810c26034c06e8bf51b92112409081550a4903762b3807f0bc60434082811d094e12ec25984ad02a235b46d88d990bf604dc81d40d3a0b6077427c85070a0608541248afb14e601e418f8d3117d630e406e810d0265012e031801f038618cc90c85670226047c2d685ab0b46141407f8097025607742f1804b1afa034c6d684f90a0e140c1248afb00f20c7c6b040d397fe043441a84ad020a23044618a4f12062494099813f1b92034c22482b31b2a112c22f8da124723582025c01f038618cc90c85670226047c2d685ab0b46141404b8835025607742f1861312ba240c09f85c3009504fe35283db07ce09243398a830e5e06e41908d5317de333409ec05b0a81012e089811f0bc620d40ee861312b622f403185670b561414095807f0096041425384bb096612b46b88db51b360d742fd813785d2153a025c113023e16b42f1883503ba184c4b18881003e16ac28280ff012e0f440868bf7088613b4397844900960c945f74063803e1a940e186332432044c2d0811f0b5a16ac2d18505012e20d40958a7703ba178c19384b7243e013c2e18063079e043409b87bf17fe2fdc30989631102110c276844906d623745f74137896e20d44cd899d12be22043098bf51b9213b4224836b024323745f54063896e018c46088c523c2236c4b18613026e048450b828317fe36b46e0836d056904de8f092ef09de0b341fa87bf1b2a0e6c09b89e71ba904de3d48286824334142398bdc80c712dc082401f94ee03fc08f81130b42070c31980970a0a048430f858d2432159c295812b00fe018c05d801f09ea1dec28d800f002a487c914864e823f14ac0e186332432159c03f811f0a66172c0218a3a823f03fc282852b038618cc90c812b0ace01fc3a3801f0a2d044e08981c30c66107441285672432047c09b8672823f070c31985670226107430385cb1b121712031c11f0a4a00a40314113825603fc0e18633083a20942b386070b92172c2828ff7012e) (ReplayFast.packedGroup 6 0xa947bf412f999a30546638cc9199e1e040cd88430f6e11244c88883025d05060018017001e004c0e587890b9a0a641c9412f80e2054427b8fe119a217a47378c8f014e32fa090c00300e21b5c50985ab0b720494081819515ee13dc0978121198e332c6688ccf198a148c2f288392165048602d8120825f353c6978d571aaa352c6a685e5210504865f58bed17e62f9c5f88be90bca4ada081cc15186e016c5de406f802e000c2ae873b0ae2162451692cd00424bbc2de86cb0daa2a0c169864b1426027c091806f0b4e11bc0e585fd032a0e3c2528fb48163000c0388017087e28b496680330ae2022c28b858d132a00fc2ae817101d2038405882d10b7a1b2c39d804504fa0b4c3dc40b18006005c28b8a2d259a03840748171087e00cc2b8808b0b12163428d800f002643c44ca803f000a15740818745253a048404d809f014e24d40dc8321025e217409f82ab01e602c209fcccd19861acc664412f8942128c27e83c88243005c355804510ca049442e87b88207000c03880170a2e28b496680e101d205c401985890b1a146c007801321e2265401f855d0e7609f407786d7008a04943e48321061103be00180170136027c0e480a701a624d419040d3802e12848d184a2814f01c40a48163248a1dea04dc003002e024c14c8102806701c400180170a2e163428d800f21e2265451692cd087e00142ae88a91ffa026480180d3064e18442da8157006606740a5874504fa219c05386d701de0a644f280e901c2026c3248433025e0bc426982f50281029e00180172006157428d800f013222a428b8995259a00fc21f86cb02420a3416683df008a029a077c0030a2e3ff42db85b5087e001436b80ef027d052e00180170a2e3ff40ab85b70b6a157428d800f013222a42c4858d21e2265451692cd007e10fc002873105a227b435586db253a04fc0ca815f015e25d43bd83ef01350506078886706ea23ec43c81f9025a3c8c79c82a508cd04be0738f3901eb06047ec40f1802e03cc7ab40ef8006005c3d885170a36003c51692cd007e15740ca85710e5222a404c929f05320d740af917e81b323d448587091fd901162c6842322fd00c600b8517132a10fc0028c5b006231942dc8bbf00b6307436a82d08063316c6308517132a28b421f80050d6603bc02280d9189200c407a8e8481df005c16881091839036600180170f02316c3598a2d259a00140228c491d0a26644b389370a7a148406c8bbf25c616b42db8c5d1ffa1ca4291802118c63074351824f01b718f432f40d9802e316c3598e85132645bc1fe8781025a04bc15b8251089230d43988324808b316c02285bd01b100c600180710aba4b3429080310e76145c2c68b130ae21cc462f827d18ce210c7b44045a04a103c96291850a2d00c600180db006249fc02285471caa1a32022c00301b6011462d80ef053e1ae43178c650b7245c2077c0db18b6307403a834522e210fc2c18c630a461ab462e85ab18c901d60018031008a02948b88ffd0b6e01d206dcc5b000a3d8c29c8f5a81b32efc02d8c1c8157011c93b406b9636036457f402d800609b451c401780d61cb403587390006005c06d806b0156400c7ee40178006036c03580ab002e00b40788fbf259a03ba078c73900d500b606d806b005a1ce47f4402d805a1cfc035402d81b601ac01687391fc500b6035874100d600b406d87391fd500b6001802d21b6001206dc00301b603c403540ef80060e8482340db800601ac055900300d61cb439f874110fa229c06d88ad10f6000c016800521b6204206dc003007e02ac2ae80ef002e014493c929f014e46bc82340b7800601444b580a70cb901ae2fa806b0e35029e1ee8aa88147000c72d8a1302ae139a035c0030bea01ac00f856f014e00d431387370cc6205c30a80a3028214c2051c00300d6007c2b780350c4e00b400287370e66198c86d850080d7036c01a9277002e186c31380a30ade01ac04340a3800600d44cb80b6802f052c001815b039606740aa80170146000c313856f0cc617d48ad8a1312aa1a1463e415b800649e40aa4159932e000a0aac155002e02da0aac00302aa028c00b802d000a007c0db92cf0ade198c2808531134e436c3134157855e000a07fc07101fd055600b87330f09053600183dd07d2071c339414b802e22e205bc62705ce000a051c7370f0a005e39f80030156028c2ae80ef005a001439680b70d423f4c7eb80171f7104fe58a827f1611028e2aa80a281b307c458940a381461ce439f8fe28147000c055873901b23ff400180ab005a001430886290c6a42fc863872d218a436c40b90af1426411c4c586850b260674051905481b31ce406c8f65000600fc2ae80ab02961ce409f80ef036e18dc712849507e50366001855d01561ce401680050e821cb406c8feb1fd23f74311814c81b3000c31480d8829b000c40b90db13ba01447df414b800601340e38098815f000c2e880ae828711e43ab413f800602ac2ae83490392027209ec3db12dd04de19081b9182904ce058817c8257300c600883b17e9048697782d10e522a0a08fcf5705563d8a08ecf671eae3d541338f528227000c2b3801f237e25842478c54802300446364059837200dc02c8994805f3f540178fa0821b3f0c7f38f7f06963fb2085c31d0cfe293451e8700800b00144368ec8820f)) (q (ReplayFast.packedGroup 6 0x1cc42ae87350b12163428d800f21e2004c00e896b0b96025c3bd82b90db6027c09e86a0803b000c00b92cd00421cd421f80130a1e26540028031062a047400b800300424b34009855d0e6a07f428d800f0066143c01883150572027c92380af12de105437e803f0a2e10fc5168571011628f400e858d0e6207d44ca82d10b1243c401c880b253a01142f7894d03da20e45f24045802e00140618ee88063000c00b92cd00421cd401f8517087e28b40198571011628f4009801d0b1a1cc40fa850f132a0b4487880050e0211e41788045006200e67f38f3901ea29b2018c01705a20424018861d184a33cc68280e5253900c600b8f9d1fb63e2c7ef80c91eed007600b850f091a124438040138006005c01f8517004210fc51692cd006615c40458a3d0db2265439882d10aba1cd42c6851b001e43c40028013032a46c40af91bd013e1b6c4f69047254616b400e8fa51fce47bc7b4843d07c600ae0968f38803b005c0ca815f0e620b4400280f90dfa28cc022801d23de09ea00ec01705a2001400e8487214e40ac21e812d07c5007600b82d10c3a00747cf810901ca3412009c00300e200fc28b8021087e28b496680330ae2022c51e86d90e62157439a85890b1a146c007801321e2265401c802b00620b042d585b9024a4a8c3e583dd07b60f6435086db147246f423181490fb207540ec849f18dd00ae00180170db20b4400280e901c246c48de86db01360404022802b0c3a005c168810901e2138c675402b81e200ac7e84045802e047201cc003004228b4966873500723ce407a8f688073005c00180210e62265421f80050aba1cd47d291ef007e145c51692cd006615c40458a3d0db20b4428d800f006201140498039024a29b47f340458006309439a92cd181207a47b44039802e01c40018c191f4a027c60b836b182a1bf41768fb5022e127c0a481630171008600180170066145c2c4858d0a36003c8788995145a4b3401f843f0aba15c4045806f11da45fc022873b00720084365864b14262a2406b8a39013e051c14680eb059900e60388003002e145c878851b0026003c019843f145a4b342b8808b00de0114039855d0b1a1cec13e8039032a00fc8bf858911da02c44ca800500ee16b406b809f06a201a44058fa501ba178c0a5804b985e30945dd8c2d1812079c02540dd9fc205540c940d78006024c09185fd01ba0bca03bc0710006005c022851721e2146c009800f006610fc51692cd0ae2022c03780730dae15742c6873b04fa1a9401c8195007e45fc2c488ed0162265400290470b8a4b8c351876f0eea178c06b809f00ee0bcc2ff832508ea202c0188fa5029630bc61581df1859035e001809325c901ce0388003007e16342c488ed0aba16ac2dc87c900e628e40a4847d1269011600b807100064b3428b8a2d0072065421f80330ae2022c2ae803f00de45fc05885890b1a146c00790f1132a00141688745008a21942d585b9024a4a8c42a885d0062035c0a4893503b2127c0498c6e81af1dec2e98a890bc61b9c35084a50502036c06b8c2e81b747bc26040d7895e1e9c6118bbb185a3064087840122ae0e6c4d94045802e000c4ca843f05a24b3428b8a2d0072065401985710116157401f806f22fe02c42c4858d0a36003c8788a6d008a25ac3b9877b151227b4350809f25c617f42e2404580e2000c0ca85d302921f8449a80931fb6005c1688005032647bc77480d7205a054c82440398006005c28b843f145a4b3401985710116157401f806f22fe16342c488ed0162146c007801321e2265400280452362174406d829906a2044441985ad0b5600e416887450d42194c06c84fd03360c9453681030312110206cc869083e11fc1654039800601c400b803f11da46c42e8855d01b60d444198111064e1a142b892cd0e7600e4365827d0b4e07f407c8fa51fc2036417a9023146603ba088c003002e01c41a88093064e1a142b892cd007e157482389e713da1cec36485c51b9a198413e80f91fc2303406c82f5146503e624580f9108620f44248db681f303e442088471bbd03e66d988391b69036606c815502b6122a06cc017048a3e9406c837281b7000c800809e80df005c00180b1087e28b496680330ae2022c28b85890a36004c4ca803f0aba06e4190806f05a21d1441a80db182a330c6638cc90336065409981110282048409f8ccd025e03e20a0c017000600cc2b88af7132a10fc1688cc70a2e28b40a088650b72049442a885d198245a45ea8cd1199e07c40258c8e8283005c0019047132a10fc168813f025e42c2088c0031992330c2d685ab17aa04fc66681111332266c49b895f0a7a14842d385e30d2e184c0f88cc08267005c8fd814c825f000c2908cc3259a171466292e30a461a84665412190ca16ac092885510ba45a464b40db802e10fc4ca806f0211035e00b813280df01c400b8003132a0c840dc80b1006615c428b858d0a36003c0098a2d259a10fc002855d0d4a1cec13e806f02421b2406b8195182a30ec61c8c41187e040c3c384070f7a210c97185ad13323e948238967054a036c35140d780e2000c00b843f145a4b3404580330a2e16242c6851b001e265401f80050aba050427b812f02aa11bc26982b9013e072433080d714be355402d8bf082b7185430e8f5e81af005c6a6805b01ad055600b8fa50297) (ReplayFast.packedGroup 6 0x1c40d7812d004e00dc28c858505f63e240c0881b1f2618d43958f9121363e140b6817902b204ec2d6803b1f1501c601b85190b1200fc0038075000a004c32881bb06360c3470682071c51004601f8075000a01bc15580130cfe001c328807105ea00440aa830d03a614e401c92151fd101c606780130cfe0754516803103ba03840cd80370a32162401f8681000e01d4002808102be09c40778c1f185a2c2460c85390ae207441a988ed22fe01c40a381e30fc2306c04880930272064c22b8c6f0236012a040c0070062077403a8b0b182a15c4059808118722ef40f88c3480df004c33f8069800e22aa033c16d02f2169436281390b8e2aac0b14043802605b4321803f02de033c0bc859d01fe001c01881dd00ea00dc34083530a3201c42d581570b5a04e40b1804317762f8c5ec8bdd17c22f5c0cd81950962210c3bf844902a22692021c13b034615ec05b4017825a005a003c0070e763f64003806900ea001408982a5002619c48be80310ca2010c09689cf002d010e003858a802f01cc8e8400780ea001451680130ce200c400380170aaa3cd40a98f4c80533ce40a98f50802f28b401881dd000e065407480130cea033c39d867103b601a403a800502260a9401f917d00523f84716862901fa1b442ea854922fe005a014ca2d00620774003819501d201a403a800502260a9400986710aaa188c7ee86290da23092003c0310052010c31180068087033c39d803f00263f847168629073e037c02189cc80531cec00986710062185c00387c0801300a4464806f1195001e0348075000a044c1528029145a00fc00986710cea19948be80310ca2138c2aa8f35025a06040fd88c91196019c46882b104aa001c004803d0b0a095c7df8519034a04d421d4113822645f409bc5551ee9044e009867122fa3dea00bc017026d018e00b81128023005c0084059802e0162017c017005d000e03180028103005c04040b38006005c059407180e205220f3c6d9000501e600b807883c7005c5ce400d801a000a083c003002e041a082c105000503f603880fc81db03b400140d5802e0354001404380e2010a047c017011d077e00b88b283b701c413e41d983d6000a098c0170261075e00b896e83ab01c41c141d3802e0d020e8c3850005073e14b8002839b005c17241cb8a4e000a0e4c07109ed071e5358002838b09bc00141c38eb6000a0dfc2dd000506f638280028377479c00141b986fe000a0dbc07109d506d621680028363176c00141af802e113a0d6c017043d037e06f80028357092400140f3802e03ca0d4c4290005069e00b9238834b005c0dc41a3802e0ffa0d0c673000501b60368002833f005c33041978576000a084c0170211064600b868e831f005c2a2418ba00e000a0c4c01710fd060e411800282330464001417fa526000a0bec1cd000505ee913800282f3411c001417786ae000a0bac0172322000a0b9c017241905be8e5800282db284c0014169933e000a0b2c45d0005058e4d1800282c3471c001415f802e26aa0aecffd0005056e896800282ab2144001414ba1f2000a0a0d08f000504fe03888d6827b252c00141339496000a097c017076904ae00b8744817b005c05e409f813e000a048c0910005013e0278002809b013400141238ad2000a090c0171f41047e00b82ce823b005c3a44117802e3d02088c34d0005043e1aa80028203005c28740f5802e1442078c0170a1503be00b832281d7005c18f40e5802e0c8206ec3510005036e00b82d481af005c16640a5814a000a069c01705a1030e00b8f6c8143028400140a98152000a04ec09d0005026604c8002817f22a400140bb8396000a05cc1b7000502c60de80028127024c00140af802e3e72053c0171f45026e00b8f26812f005c7cb4095802e084a045c0171f3d01fe2b1800280ef0254001405180a2000a039c02911ee23e4037c8d1230d01a600b80130ce212aa02ac555008b005c7cd403180064b3401840399c8242a2018c3d710ce005c0388075000a28b479080271ece37e46fd801314ca19c433d811d23663d8c018877121363d6c00180130cf61574966803f2396284c823859d14ea11c40764033a3fa000a018c017023d00860958021180e211c5fd4021907221045fc401d802e143c38e8174802701c40018017087e00142ae803f259a28b44ca851b0a2e43c4007858d0b12004c381872b003a09f4010896b0c521ca42b281cf04da022c168819501d21b8451c864f13da1c4c01883250642112423d80db185a309460c8c2f182e309c41c878d0f9e12e44d88965069e1fda018c00300e2005c168800506fe06e405d81370206034c14a902500a900860018071002e145c2ae858d00261cac00e827d0a36003c4ca843f00fe06e4190872905a2008425f857111521c5405f86ab0afe3f9a010c071002e000c4ca843f00264b3451685170a36003c2c685890e56007403f81b906421ca4168855d04fa43c401f800501161b8436c8021032a03a42e98c390206310460a87e10b72297c0aa4021800601c400b86e105a209bc8de81e30c9e27b404f80a702be034c15980e100aa0a5460a401d88e2004e03880030a36003c28b8a2d259a00fc21f855d0066008439a8571011628f436c8013242613da009c0710006005c01f8517004210fc51692cd006615c40458a3d0db2))) (q (q (ReplayFast.packedGroup 6 0x31405d400b8f0a20d401a806d008a010c18e8315001602ca036c0bf00ea02ac0098835010e0334063801f24ee188c271812d16362c4c57f806d0359033600980350c4e20d42b78615102e030c57d80bd22620c4c4da86191216476a061c035063a0c5405940bf80ea02ac00988350e4e00d405f8afb008a136c58980c3003e0402061c553106a3f4440b9207164902fe01a855300260c7418a827880eb17d45168075002620d43c28035017e15bc31386190166185440b831d23b62bec4c1892f226102fe3c28035145a01d418a831315f602f63f9801309b6021c2b786270a4a185440b8185109a246c4de40ab800a02aa05dc1610172150c04c4075803e01d205bc8391b4902d6248810080c3189c28080610a6102ce00986630ade189c30c87630a4902c61468092815f01b407a402580da0092056c6df22ee0bcc18a81ce811f001c04740a78d9a0a4420d8092814b0cbc152829281430dbc5a9409b812a02aa04bc0070129004600f80c715fe00445894069817601a202bc057029d025602b80bc8127015c06d408b80ae035a041c05701a500160ef800481030294002407d81420012025c193009500760ee801c80f74a14164407583b2066a039c2cb016901c605880cc80df4a1c085400d803e0032034c01f00f5019e3b4839880cb28b422a40618052426a02fc3e502990176427833a80b3020c0094055817209d2022ca2d0781010e51681e0807b01fc871403b809a049a019c123006500e605c816a80630444927402f821e4622016c0dd233900ae5168f3480530aac0094025882603d200bc0fb22b20272009c0070129004603681888017031c06a400980c20702003c00b000e11c402a8120800f00c403a8005001628b404d8009012e001c0458ac1014d00260ac8011002605b4321817902de002c01f803100ea0014057804500121e7c2bb813f237a005a004c013001600fc0bc816d0c860044012818b012611c40ce8031015e011430b800700ea00143288519258a00dc04d80c30212365c098812d21e601640044025802605b409c8162802f045c0a98a2d013500460bc8593002605b40058007006201d400289e902c606740ac80af145a026c096804501e62b2a005c03103ba004c067803f002e002c008816f02da056403e86dd01d90046516800b019e1cd4009867b002e00a40038075000a00448f780d3006200ac0168fbd1f72188c01285710df20724056402d806201d40028007002228b400b802f025a002c39a802b103247bc0ee803d00ba222c43c802d1fa64a74908402d806201d40028007002228b400b800b0e6a00ac40c802923de034c84d85390ae23f5c3118cf28017005c0088075000a28b440c800723de00c40098651005a00bc096806901ee002c01c8f7121363df201cc30500e60de2005c03100ea00140038011145a005c016802f025a01a407b80d323de00a440c8013219e00e441a8635115a135c26f84d3025a00f484d85391efa0bfc679843d07aa33dc1828aeb03de024c345800b00ca334c08a88f30bf100e60038017025500be7998f231e5628ac79b402b80560432016c011000e004c6cb8017007e01d401881dd02da05e4321869d09aa4b8c156812a802f00442388017026e3dea00bc471005a1cac516800700ea001400891ef0062004c328802f1f863cac00b8fbe805f0044003801308e2365c3958075000a00fc8f780d300a205b40bc81590d2a1b1426a8799005e0714083839701ca06946688ccf199a20dc43d8fea805f004c01f8011000e11c46cb816d0d2a05e426a8159145a00a403a803103ba15c4033402d8e5628b40038075000a00448f7803100261944238802d1fc63de47998fe7002f0c1400b402d88e21cac0088075000a28b440c8029000e47bc06980310a72448c3d58887111a23442a58875005a3dfc7918f6f09c647440968ce905ea06945ed819f0dca06d2016c011000e00b417a81a5037200540d98518805b001c03a801101a600c4395800523de1eac51688190026194457e91d104ae330c7c98fb5045e071c35e86c10866120434287b51ea248cc6144029800e01d4002801123de034c014802d168900a60188075000a001c00891ef01a62d0c0ae8a2d0b6e055c5808028805b001c03a8005002247bc069803100261614516815d0a322d0c00780bf027205b45a68029160216ec2d88b4f168e1ab42918fbc80533ccc29c8f2a802301d4002806f05560044014831100e100a601780370a321624516803f00ea001403782ab002619fc33686810062077401c81d100761cac01686e103ce46f4074802909c6474447d887900863cbc7e8838d1e8d010e2aa9211025a3cd2014cfd900523f8201dc039145a01d4002806f0556004c33f80310076155479a8fbf025a0604021403b807200dc28c8a2d00ea001403782ab0062004c7978fd71f723e24096816d02f20cbc09d85ad02722f5a01cc02f006e14642c28a2d00ea001403782ab002619fc01886510a7200e401d872b10c100ee0028539007a0aac01d805f150a207202fc88d0a96474443d403b9faa3cd47f58181025a017c4659210805f004401b85190b0a28b403a800500de0aac009867f0062194417a8071035e04b401d8fd50302010c7df85390072017c7f488cb0e5600ba01dc03100ea001451680130cfe01bc155801105ea) (ReplayFast.packedGroup 6 0x94003802f001219c428d80150dea1bf42928075000e004c0178033001e002441a82a519a23444059825108fe338a020c01f013100ce41a8009044600be005801f012d003e004800b106a00cc03e8083001e200401f89430dea1b2c005807d005e002440080830082193c00a8aae8083002c03e802f001220043ed8082805f0f7c1f7808a801f002c01980a901690026004800b001b00cc0548784801329940058033001a086c110807d003e002420988350106022c1f6829102da1b5491b864a801b001c0258041001200bc36886d5003e001c03b8035145a0034005883522e6299428d81c90b7a003c07c82170282127c252828d034d010600f802f000e01dc0068009106a1b440618a44805f001c03b80090016012c03e8a6501050036003800d145a004c57d84db008a0664017400d800e01c4006800b106a004c57d863b09b6085c022802f98ce1fcc2fa400d805e037c41a80690a120032017c02f009600bc0208009001620d40678081036e07241f383d90e52024a020c009001620d407c87ad0836203c36a87650f2a047c0678081014e02c4041809302da017c027828b0b4e08ec82c85be805f00240058835003e02a401783b101f21b5408f402f805e00ee00580a9003e0efa017c00b002602a457d84db008a28b40048c5f1b5e137422d919f028a191200cc0b9003e063401c80188013002c01980a9001220d4033803f023e00bc0228043007200ec110821b0b8e179c2c48a39139a1b5c0c886490e0100ee41a8033003e00bc0b8800b0152010c05c804500720064033800900a611bc0478035009100be0058033015220d408f801f001201ec08e812302d200bc10a8211042e03e42e385c50e3216242d3804d026500be033800b0066004c004802f008217ac01d822106de11ba017c00b006602a441a807b023a047c0338a2d00fa004c00f800907621c4c01786d7011e19e461f8c4102060b5c422821b1051019e00580330152019c3c24019876220ac1cb81670032070a033c03300ce01ee005803300fa004c054807b00820a94042917d0a49021600580330152009203dc00b006602a401a801f001220d48ac80fb106220ac0b183e70ede1a8c08f86710dad019e00580a9003e20d4061804480cb01140e58042808300cc00580090082085c15f8c2a807700cc004800b08a208842f5402d8422085c2e04009801620d4004802d04160232016c00b0012001c019807d040a08340ff80b9008600b401d805b01a2307201dcbc5177e211c5e1402d98e6316c4238c6a8013001c5168835001201c40198077006a20c44159159240e0f84032803b00ce00b40cc4065806a019203bc0070f0900260048071803e00ce003804a8013001c41a800900660474032c835009329940594033800e22e2004c007106a0024010c0330d92047a004c007001602ac024804b0076084410b800900f6008201dc007013a004c516803b15f6051426d8c4918ce11b43f887f3186a019418985948077001c5168835014200ec08e89df062a0ea201dca2d0f5a002c41a807701ba024408892bb037a04942088efb044e0c2c04283110b5e01c401d866714cd02765168171008a010c0bd8055024a4aea025c099015501260038049009602d418a869f1489012e0038543013a105c0098a2d001620d457d810101e204bc0a28221043612f402580b5189a421415280010a5d027602280990362010a024c09d0f5a105c41a804901e202bc088800b012202840d58071016a1b7c18a811f0d3e1b243e18a89236e14dc3bd40b5906a0472057c1a1014315f4942828e813b20d406e84bd013e006c2eb811c81330254005408d882e075a03dc05b00f5021611c831102b501ee03d8da7016e36a203dc07b1b8621046e9407b90760232024c41701e9010632685ee803b046420c8056802f1d7c3b488088017001c3c285f5003a005c0058a65002600d400f800500ea127441a80b30a4a02f438682a515f6334401286d10d9645cc03d851a804b20d408f4017803a007c3c28035106a005c03680410165005e00e801f0f0a00d400b802500ea2c92012c01d003e1e1401a800b106a481c22c804915f5005e00e8785006a002c41a8025010a005c27d841308162bec02c818f04ed005e3c28035106a007400f83d91062001400980171722027405080830da210345d9825116f5021600f8084804b007400f8785006a20d40128099016601d400bc01d003e1e1401a800b106a090c04e80170446063c522409d80922bec00988351722028408f86d50d4a039c5db8497121e2dea04cc01d004a012457d8785006a001400f800b002620d40d4870d010a2e44050811f0daa022c07384852109021601a80758ade205c3134049803a007c3c280350016004c41a84db00f215bc313870d24990096516800b106a009457d819901e205cc02c807908724182012c01d003e20d43c28035240e0864100800b092211dc0128197013a02640e6801b1fe900962fa8785001620d40008a4500921b3c08f401d8bea1e1401a8a2d0016004c41a807524ee188c02384e3010a007431d8b1b171602d49038049082e02bc08f86cf148900760638063032a00745898449015e0094205841716122c3c5908029234901d63c28035001620d4516807500c6010c92d40758c760d945ae406d82e2011402184330172)) (q (ReplayFast.packedGroup 5 0x1e1400a8662801b00240008095001e00343318503008900360008785012a0854006400f8012016457d85030cc5003600991ef010628b460a831515f61d5460c8371010d00060028785006a004c313801d000218640528a650a490006002801d145a1e142808029093a021c08f8035001e18e401f85f500da1b7c53280830a4a008457d8073075e003466e8cdf084213e4283800100620592010c005062a140c660401d800a1e142808029023e003c532808300b22bec2818b4080331274009861900f20bdc57d8525100a01ba007c0050f0a00d42fa92770a02021c2b780890c4e04b40c08ac103f614c446388d50295001600281dd000e011c04a801d001e031c00c400f803a001c03b8035145a001402384d3010e12740138021001e0182010c0770e5e0072007c0a3001d007600480070cc5006e023812d010d00660048005000e011c00984d9145a0774269817d0c56005c021819500d6015c00e840f0f8e2c245878b210052480a00bc18300c5001600380050015003e0078174802b28b40438027006a01842808627093a00640094005945a134c00b8785010e00d4002802700c2005431c85010c4e1274009801f0033003c53286190192149200bc0150e5e1e1200ac0090cc5003e36f805100fe05e4011803d02da169404180ad0ea6139c76e813d01ba16ac2d6876f10660362006c785002628b48f7808300e632f466d8c1919be03ac0cc80010fd1002e00392768013001c0048835001a204c3f5800b002600d457d85f5008a026c00f803b00ea02f489889b710be17842c28a4c801b002c0068a65000e003c00a81230892002441a8041006a005c025801b01ca023c0108151031a00e40bf801901722024094877d0f361e74012802b09f6050c27981a1019605da015c08f001607740158c9d1a9235a46ad8d391092079489d821d17e500ae0478013005a138441f8d59005634d2016c08f1a5a35146a083fd0057038c0c38555005500960058c43004a30fc110883f186900860078035002a010400d808f0016012c0728009106a21cc0218021005e1f5c26183b100ba3ffc725880902c60fa43cd879d0b4e00b424d402f8016003c00a80410096010c01a801b011e0394004802f0442087410b8c35188620fc61f850d020500be005800f002a01040258043006a006c04780e5001200942488211007644ec5f58d610a1a331c02d8d4c804b00846218c0b187217a439240218012002c41a820b041a07fc0608c3518722104621401b8096048c0048835020a043c00d81bf00aa027c0a081330086030401082c4802b0054005400f8016003c00ac0810155003e00380b5000e) (q (ReplayFast.packedGroup 2 0xc002400d8036002e000801f0015001600b8195000a2c4c000817d003e28b40088aff09fa015a000c0090f0a00043978662800302ac3c2800114ca002400280350026198c31385250032029430c40018f0a28b400082c70cfe00dc1048a4c80030034002801323de020c3c28001012a019460e82170012) (ReplayFast.packedGroup 0 0x38009145a000400f800b008e00342fa86630136)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32444 : (runProg 6 (evenMask 217) (s32444,get4 s32444 0) p32444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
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
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h38 h70 h98 h100 h108 h110 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s32444 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3193,Z7113,(R u1 Z3 1)⟩,⟨Z806,Z4114,Z806,Z806⟩,⟨(R u27 Z1400 27),Z5040,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2427,(R (R Z6050 u6 6) u70 70),Z2427,Z2427⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3339,(R Z7540 u110 110),(R u101 (R u65 Z238 65) 101)⟩,⟨Z936,Z4410,Z936,Z936⟩,⟨Z1534,Z5176,Z1534,Z1534⟩,⟨(R u98 Z2587 98),Z6478,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨Z505,Z3563,Z505,Z505⟩,⟨Z1104,(R Z4735 u8 8),Z1104,Z1104⟩,⟨Z1647,Z5388,Z1647,Z1647⟩,⟨(R Z2804 u102 102),(R (R Z6884 u6 6) u70 70),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z684,Z3821,Z684,Z684⟩,⟨(R u120 Z1234 120),(R Z4841 u8 8),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u121 Z2109 121),Z5574,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2948 57),(R (R Z6959 u6 6) u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3240,Z7207,(R u65 Z31 65)⟩,⟨Z823,Z4186,Z823,Z823⟩,⟨Z1447,Z5079,Z1447,Z1447⟩,⟨Z2450,(R (R Z6088 u6 6) u70 70),Z2450,Z2450⟩⟩,⟨⟨Z384,Z3415,Z7659,Z384⟩,⟨Z995,Z4482,Z995,Z995⟩,⟨Z1550,Z5240,Z1550,Z1550⟩,⟨Z2645,Z6688,Z2645,Z2645⟩⟩,⟨⟨(R u91 Z555 91),Z3615,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1144 u70 70),(R Z4765 u8 8),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1765,Z5424,Z1765,Z1765⟩,⟨(R u120 Z2887 120),(R (R Z6902 u6 6) u70 70),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z728,Z3868,Z728,Z728⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4876 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2201 108),Z5690,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2981 121),(R (R Z6979 u6 6) u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3274,Z7331,(R u1 Z100 1)⟩,⟨Z878,Z4254,Z878,Z878⟩,⟨Z1495,Z5100,Z1495,Z1495⟩,⟨(R (R Z2511 u33 33) u53 53),Z6167,(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩⟩,⟨⟨(R u1 Z408 1),Z3463,(R Z7836 u110 110),(R u1 Z408 1)⟩,⟨Z1028,(R Z4558 u100 100),Z1028,Z1028⟩,⟨(R u91 Z1585 91),Z5316,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2673 u56 56),(R (R Z6723 u6 6) u70 70),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z602,Z3696,Z602,Z602⟩,⟨Z1175,(R Z4788 u8 8),Z1175,Z1175⟩,⟨(R (R Z1844 u34 34) u44 44),Z5455,(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R u120 Z2905 120),(R (R Z6920 u6 6) u70 70),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z758,(R Z3978 u8 8),Z758,Z758⟩,⟨Z1352,Z4912,Z1352,Z1352⟩,⟨(R u108 Z2272 108),(R Z5771 u100 100),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3090 108),(R (R Z7007 u6 6) u70 70),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R u120 Z3305 120),Z7433,(R Z164 u8 8)⟩,⟨Z913,Z4322,Z913,Z913⟩,⟨Z1512,Z5142,Z1512,Z1512⟩,⟨(R Z2567 u34 34),Z6390,(R Z2567 u34 34),(R Z2567 u34 34)⟩⟩,⟨⟨Z475,Z3515,Z475,Z475⟩,⟨(R (R Z1068 u5 5) u53 53),Z4650,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1624,Z5350,Z1624,Z1624⟩,⟨(R u101 Z2738 101),(R Z6773 u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z654,Z3763,Z654,Z654⟩,⟨Z1198,(R Z4810 u8 8),Z1198,Z1198⟩,⟨(R u101 Z1996 101),Z5491,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2931 121),(R (R Z6941 u6 6) u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z780,(R Z4046 u8 8),Z780,Z780⟩,⟨(R u91 Z1383 91),Z4949,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2352 u45 45),(R (R Z5954 u6 6) u70 70),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R u121 Z3143 121),(R (R Z7030 u6 6) u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3205 u110 110),Z7144,(R u1 Z10 1)⟩,⟨Z810,Z4130,Z810,Z810⟩,⟨(R u27 Z1404 27),Z5057,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2431,(R (R Z6058 u6 6) u70 70),Z2431,Z2431⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3353,Z7573,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z959,Z4426,Z959,Z959⟩,⟨Z1538,Z5190,Z1538,Z1538⟩,⟨Z2600,Z6570,Z2600,Z2600⟩⟩,⟨⟨Z510,Z3572,Z510,Z510⟩,⟨Z1113,(R Z4752 u8 8),Z1113,Z1113⟩,⟨Z1653,Z5402,Z1653,Z1653⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R Z6888 u6 6) u70 70),(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩⟩,⟨⟨(R Z697 u6 6),Z3825,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u120 Z1240 120),(R (R Z4849 u8 8) u100 100),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u108 (R u98 Z2145 98) 108),Z5587,(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,⟨(R u57 Z2952 57),(R (R (R Z6965 u6 6) u70 70) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3257,(R Z7232 u110 110),(R u1 Z38 1)⟩,⟨Z827,Z4202,Z827,Z827⟩,⟨Z1470,Z5083,Z1470,Z1470⟩,⟨(R u108 Z2466 108),(R (R Z6096 u6 6) u70 70),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z388,Z3436,Z7683,Z388⟩,⟨Z1005,Z4502,Z1005,Z1005⟩,⟨(R u27 Z1554 27),Z5261,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2650,Z6702,Z2650,Z2650⟩⟩,⟨⟨Z565,Z3620,Z565,Z565⟩,⟨Z1149,(R Z4769 u8 8),Z1149,Z1149⟩,⟨(R (R Z1791 u33 33) u39 39),Z5430,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u120 Z2891 120),(R (R Z6906 u6 6) u70 70),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z737,Z3875,Z737,Z737⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4883 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2250 108),(R Z5716 u100 100),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6984 u6 6) u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3283,Z7339,(R u65 Z117 65)⟩,⟨Z894,Z4270,Z894,Z894⟩,⟨Z1500,Z5116,Z1500,Z1500⟩,⟨(R u121 Z2525 121),Z6276,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u65 Z437 65),Z3470,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1032,(R Z4578 u100 100),Z1032,Z1032⟩,⟨(R u91 Z1592 91),Z5321,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u120 Z2678 120),(R (R Z6728 u6 6) u70 70),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u108 Z609 108),Z3719,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1182,(R Z4792 u8 8),Z1182,Z1182⟩,⟨(R u101 Z1901 101),Z5463,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2909 120),(R (R Z6927 u6 6) u70 70),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z764,(R Z3994 u8 8),Z764,Z764⟩,⟨Z1357,Z4924,Z1357,Z1357⟩,⟨(R u101 Z2313 101),(R Z5776 u100 100),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u108 Z3098 108),(R (R Z7012 u6 6) u70 70),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨Z172,Z3313,Z7464,Z172⟩,⟨Z922,Z4346,Z922,Z922⟩,⟨Z1516,Z5147,Z1516,Z1516⟩,⟨(R u98 Z2573 98),Z6406,(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨Z483,Z3524,Z483,Z483⟩,⟨Z1083,Z4670,Z1083,Z1083⟩,⟨Z1629,(R Z5363 u100 100),Z1629,Z1629⟩,⟨(R u101 Z2746 101),(R Z6800 u110 110),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z666,Z3778,Z666,Z666⟩,⟨Z1202,(R Z4814 u8 8),Z1202,Z1202⟩,⟨(R u101 Z2000 101),Z5507,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2935 121),(R (R Z6945 u6 6) u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z787,Z4062,Z787,Z787⟩,⟨(R u91 Z1388 91),Z4958,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2392,Z6014,Z2392,Z2392⟩,⟨Z3155,(R (R Z7034 u6 6) u70 70),Z3155,Z3155⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3209 u110 110),Z7168,(R u65 Z20 65)⟩,⟨Z814,Z4146,Z814,Z814⟩,⟨(R u91 Z1424 91),Z5068,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2435,(R (R Z6070 u6 6) u70 70),Z2435,Z2435⟩⟩,⟨⟨Z332,Z3382,Z7604,Z332⟩,⟨(R u91 Z971 91),Z4442,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1542,(R Z5198 u100 100),Z1542,Z1542⟩,⟨Z2623,Z6598,Z2623,Z2623⟩⟩,⟨⟨(R u27 Z528 27),Z3589,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1126,(R Z4756 u8 8),Z1126,Z1126⟩,⟨Z1657,Z5407,Z1657,Z1657⟩,⟨(R u120 Z2836 120),(R (R Z6893 u6 6) u70 70),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z709,Z3858,Z709,Z709⟩,⟨(R u120 Z1245 120),(R Z4858 u8 8),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u108 Z2159 108),Z5606,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2973 121),(R (R Z6969 u6 6) u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3262,(R Z7242 u110 110),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u1 Z833 1),Z4218,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1477,Z5089,Z1477,Z1477⟩,⟨Z2470,Z6114,Z2470,Z2470⟩⟩,⟨⟨Z398,Z3445,Z7787,Z398⟩,⟨Z1012,Z4518,Z1012,Z1012⟩,⟨(R u27 Z1564 27),(R Z5276 u100 100),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2657,(R (R Z6714 u6 6) u70 70),Z2657,Z2657⟩⟩,⟨⟨(R Z587 u44 44),Z3649,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1155,(R Z4777 u8 8),Z1155,Z1155⟩,⟨(R (R Z1815 u97 97) u100 100),Z5436,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u120 Z2897 120),(R (R Z6912 u6 6) u70 70),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z746,Z3882,Z746,Z746⟩,⟨Z1328,(R Z4888 u8 8),Z1328,Z1328⟩,⟨(R u108 Z2256 108),Z5737,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6989 u6 6) u70 70),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u120 Z3292 120),Z7399,(R u65 Z127 65)⟩,⟨Z901,Z4286,Z901,Z901⟩,⟨Z1504,Z5125,Z1504,Z1504⟩,⟨Z2541,Z6314,Z2541,Z2541⟩⟩,⟨⟨Z455,Z3489,Z455,Z455⟩,⟨Z1038,Z4610,Z1038,Z1038⟩,⟨Z1603,Z5326,Z1603,Z1603⟩,⟨(R u120 Z2686 120),Z6743,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z618,Z3752,Z618,Z618⟩,⟨Z1188,(R Z4797 u8 8),Z1188,Z1188⟩,⟨(R u38 (R u37 Z1907 37) 38),(R Z5468 u100 100),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u57 Z2916 57),(R (R Z6931 u6 6) u70 70),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z771,(R (R Z4010 u8 8) u100 100),Z771,Z771⟩,⟨(R u27 Z1372 27),Z4934,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2322 101),(R Z5787 u100 100),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3112 57),(R (R (R Z7022 u6 6) u70 70) u110 110),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨Z184,Z3321,Z7482,Z184⟩,⟨Z927,Z4366,Z927,Z927⟩,⟨Z1526,(R Z5154 u100 100),Z1526,Z1526⟩,⟨(R u98 Z2579 98),Z6434,(R u98 Z2579 98),(R u98 Z2579 98)⟩⟩,⟨⟨Z489,Z3539,Z489,Z489⟩,⟨Z1093,Z4690,Z1093,Z1093⟩,⟨Z1634,Z5372,Z1634,Z1634⟩,⟨(R (R Z2775 u53 53) u56 56),Z6835,(R (R Z2775 u53 53) u56 56),(R (R Z2775 u53 53) u56 56)⟩⟩,⟨⟨Z671,Z3793,Z671,Z671⟩,⟨(R Z1223 u56 56),(R Z4820 u8 8),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u120 Z2057 120),Z5539,(R u120 Z2057 120),(R u120 Z2057 120)⟩,⟨(R u121 Z2940 121),(R (R Z6950 u6 6) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z796,Z4078,Z796,Z796⟩,⟨(R u91 Z1392 91),Z4964,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z6030 u6 6) u70 70),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3173,Z7049,Z3173,Z3173⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3221,Z7175,(R u65 Z25 65)⟩,⟨Z819,Z4166,Z819,Z819⟩,⟨(R u91 Z1428 91),Z5075,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2443,(R (R (R Z6080 u6 6) u70 70) u110 110),Z2443,Z2443⟩⟩,⟨⟨Z348,Z3388,Z7632,Z348⟩,⟨(R u91 Z980 91),Z4462,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1546,Z5215,Z1546,Z1546⟩,⟨Z2639,Z6618,Z2639,Z2639⟩⟩,⟨⟨(R u91 Z546 91),Z3599,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1134,(R Z4760 u8 8),Z1134,Z1134⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z5416,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R u120 Z2841 120),(R (R Z6898 u6 6) u70 70),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z3862,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1254,(R (R Z4865 u8 8) u100 100),Z1254,Z1254⟩,⟨(R Z2195 u44 44),Z5656,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2977 121),(R (R Z6974 u6 6) u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨Z88,Z3267,Z7295,Z88⟩,⟨(R u65 Z862 65),Z4234,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1487,Z5095,Z1487,Z1487⟩,⟨(R u108 Z2480 108),(R Z6146 u110 110),(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R Z402 u70 70),Z3452,(R Z7806 u110 110),(R Z402 u70 70)⟩,⟨Z1018,Z4534,Z1018,Z1018⟩,⟨(R u27 Z1571 27),Z5310,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2667,(R (R Z6718 u6 6) u70 70),Z2667,Z2667⟩⟩,⟨⟨(R Z591 u44 44),Z3658,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1164,(R Z4784 u8 8),Z1164,Z1164⟩,⟨Z1828,Z5442,Z1828,Z1828⟩,⟨(R u120 Z2901 120),(R (R Z6916 u6 6) u70 70),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z753,Z3890,Z753,Z753⟩,⟨Z1344,(R Z4903 u8 8),Z1344,Z1344⟩,⟨(R u108 Z2265 108),(R Z5760 u100 100),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3074,(R (R (R Z7003 u6 6) u70 70) u110 110),Z3074,Z3074⟩⟩⟩,⟨⟨⟨Z149,(R u120 Z3299 120),Z7421,Z149⟩,⟨Z907,Z4306,Z907,Z907⟩,⟨Z1508,Z5136,Z1508,Z1508⟩,⟨(R Z2562 u34 34),Z6340,(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨Z465,Z3509,Z465,Z465⟩,⟨Z1042,Z4630,Z1042,Z1042⟩,⟨Z1620,Z5338,Z1620,Z1620⟩,⟨(R u101 Z2729 101),Z6748,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3757,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1194,(R Z4801 u8 8),Z1194,Z1194⟩,⟨(R u101 Z1986 101),Z5478,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2926 57),(R (R Z6935 u6 6) u70 70),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z775,(R Z4026 u8 8),Z775,Z775⟩,⟨(R u91 Z1379 91),Z4940,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u38 Z2344 38),Z5851,(R u38 Z2344 38),(R u38 Z2344 38)⟩,⟨(R u121 Z3136 121),(R (R (R Z7026 u6 6) u70 70) u110 110),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3331,Z7504,(R Z191 u100 100)⟩,⟨Z932,(R Z4382 u100 100),Z932,Z932⟩,⟨Z1530,Z5171,Z1530,Z1530⟩,⟨(R u98 Z2583 98),Z6446,(R u98 Z2583 98),(R u98 Z2583 98)⟩⟩,⟨⟨Z499,Z3547,Z499,Z499⟩,⟨Z1097,Z4722,Z1097,Z1097⟩,⟨Z1642,(R Z5379 u100 100),Z1642,Z1642⟩,⟨(R u120 Z2790 120),(R Z6870 u110 110),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z677,Z3810,Z677,Z677⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4827 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u121 Z2096 121),(R Z5550 u100 100),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2944 121),(R (R Z6955 u6 6) u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4094,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1396 27),Z5010,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2418,(R (R Z6042 u6 6) u70 70),Z2418,Z2418⟩,⟨Z3181,Z7083,Z3181,Z3181⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3197,Z7114,(R u1 Z5 1)⟩,⟨Z807,Z4118,Z807,Z807⟩,⟨(R u27 Z1401 27),Z5041,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2428,(R (R Z6052 u6 6) u70 70),Z2428,Z2428⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3341,Z7560,(R u101 (R u65 Z239 65) 101)⟩,⟨(R u27 Z941 27),Z4414,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1535,Z5177,Z1535,Z1535⟩,⟨Z2589,Z6486,Z2589,Z2589⟩⟩,⟨⟨Z506,Z3564,Z506,Z506⟩,⟨Z1106,(R Z4737 u8 8),Z1106,Z1106⟩,⟨Z1648,Z5397,Z1648,Z1648⟩,⟨Z2806,(R (R Z6885 u6 6) u70 70),Z2806,Z2806⟩⟩,⟨⟨Z687,Z3822,Z687,Z687⟩,⟨Z1235,(R Z4842 u8 8),Z1235,Z1235⟩,⟨(R Z2112 u97 97),Z5578,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2949 57),(R (R Z6960 u6 6) u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3245,(R Z7209 u110 110),(R (R u65 Z34 65) u97 97)⟩,⟨Z824,Z4190,Z824,Z824⟩,⟨Z1455,Z5080,Z1455,Z1455⟩,⟨Z2451,(R (R Z6090 u6 6) u70 70),Z2451,Z2451⟩⟩,⟨⟨Z385,Z3432,Z7663,Z385⟩,⟨Z999,Z4486,Z999,Z999⟩,⟨Z1551,Z5244,Z1551,Z1551⟩,⟨Z2646,Z6690,Z2646,Z2646⟩⟩,⟨⟨(R u91 Z557 91),Z3616,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1145 u70 70),(R Z4766 u8 8),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1773,Z5426,Z1773,Z1773⟩,⟨(R u120 Z2888 120),(R (R Z6903 u6 6) u70 70),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z731,Z3870,Z731,Z731⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4880 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2203 108),Z5691,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2982 121),(R (R Z6980 u6 6) u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3276,Z7332,(R u1 Z101 1)⟩,⟨Z883,Z4258,Z883,Z883⟩,⟨Z1496,Z5101,Z1496,Z1496⟩,⟨(R u121 Z2516 121),Z6182,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u1 Z411 1),Z3465,(R Z7839 u110 110),(R u1 Z411 1)⟩,⟨Z1029,(R Z4562 u100 100),Z1029,Z1029⟩,⟨(R u91 Z1586 91),(R Z5317 u100 100),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u120 Z2674 120),(R (R (R Z6725 u6 6) u70 70) u110 110),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u108 Z604 108),Z3708,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1176,(R (R Z4789 u8 8) u100 100),Z1176,Z1176⟩,⟨(R u101 Z1895 101),Z5457,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2906 120),(R (R Z6921 u6 6) u70 70),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z759,(R Z3982 u8 8),Z759,Z759⟩,⟨Z1354,Z4914,Z1354,Z1354⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z5772 u100 100),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u108 Z3092 108),(R (R Z7008 u6 6) u70 70),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨Z165,Z3306,Z7453,Z165⟩,⟨Z918,Z4326,Z918,Z918⟩,⟨Z1513,Z5143,Z1513,Z1513⟩,⟨Z2568,Z6394,Z2568,Z2568⟩⟩,⟨⟨Z478,Z3517,Z478,Z478⟩,⟨Z1070,Z4654,Z1070,Z1070⟩,⟨Z1626,Z5351,Z1626,Z1626⟩,⟨(R u101 Z2740 101),Z6775,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z660,Z3764,Z660,Z660⟩,⟨Z1199,(R Z4811 u8 8),Z1199,Z1199⟩,⟨(R u101 Z1997 101),Z5492,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2932 121),(R (R Z6942 u6 6) u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z781,Z4050,Z781,Z781⟩,⟨(R u91 Z1384 91),Z4950,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,Z5974,Z2382,Z2382⟩,⟨(R u121 Z3144 121),(R (R Z7031 u6 6) u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3206,Z7151,(R u1 Z15 1)⟩,⟨Z811,Z4134,Z811,Z811⟩,⟨(R u91 Z1421 91),Z5058,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2432,(R (R Z6066 u6 6) u70 70),Z2432,Z2432⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3355,Z7574,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z964 91),(R Z4430 u100 100),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1539,Z5191,Z1539,Z1539⟩,⟨Z2604,Z6586,Z2604,Z2604⟩⟩,⟨⟨Z512,Z3574,Z512,Z512⟩,⟨Z1122,(R Z4753 u8 8),Z1122,Z1122⟩,⟨Z1654,Z5403,Z1654,Z1654⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R Z6889 u6 6) u70 70),(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z698,Z3830,Z698,Z698⟩,⟨Z1241,(R Z4852 u8 8),Z1241,Z1241⟩,⟨(R u108 Z2147 108),Z5591,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2953 57),(R (R Z6966 u6 6) u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3258,Z7233,(R u1 Z43 1)⟩,⟨Z828,Z4206,Z828,Z828⟩,⟨Z1473,Z5085,Z1473,Z1473⟩,⟨(R u108 Z2467 108),(R (R Z6098 u6 6) u70 70),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z389,Z3437,(R Z7770 u110 110),Z389⟩,⟨Z1008,Z4506,Z1008,Z1008⟩,⟨(R u27 Z1558 27),Z5265,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2651,Z6704,Z2651,Z2651⟩⟩,⟨⟨Z567,Z3642,Z567,Z567⟩,⟨Z1150,(R Z4772 u8 8),Z1150,Z1150⟩,⟨(R (R Z1812 u97 97) u100 100),Z5431,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u120 Z2893 120),(R (R Z6908 u6 6) u70 70),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z739,Z3879,Z739,Z739⟩,⟨Z1307,(R Z4884 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2252 108),Z5732,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z6986 u6 6) u70 70) u110 110),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3285 u56 56),Z7348,(R u65 Z118 65)⟩,⟨Z896,(R Z4274 u100 100),Z896,Z896⟩,⟨Z1501,Z5118,Z1501,Z1501⟩,⟨(R u121 Z2529 121),Z6297,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u65 Z443 65),Z3471,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1034,(R Z4582 u100 100),Z1034,Z1034⟩,⟨(R u91 Z1596 91),Z5322,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u120 Z2680 120),(R (R Z6729 u6 6) u70 70),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u108 Z610 108),Z3722,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1184,(R Z4793 u8 8),Z1184,Z1184⟩,⟨(R u101 Z1902 101),(R Z5465 u100 100),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2910 120),(R (R Z6928 u6 6) u70 70),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z765,(R Z3998 u8 8),Z765,Z765⟩,⟨Z1358,Z4926,Z1358,Z1358⟩,⟨(R u101 Z2316 101),(R Z5778 u100 100),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3100,(R (R Z7013 u6 6) u70 70),Z3100,Z3100⟩⟩⟩,⟨⟨⟨Z173,Z3317,Z7467,Z173⟩,⟨Z923,Z4350,Z923,Z923⟩,⟨Z1517,(R Z5150 u100 100),Z1517,Z1517⟩,⟨Z2574,Z6414,Z2574,Z2574⟩⟩,⟨⟨Z484,Z3525,Z484,Z484⟩,⟨Z1089,Z4674,Z1089,Z1089⟩,⟨Z1630,Z5366,Z1630,Z1630⟩,⟨Z2748,Z6802,Z2748,Z2748⟩⟩,⟨⟨Z668,Z3780,Z668,Z668⟩,⟨Z1203,(R Z4815 u8 8),Z1203,Z1203⟩,⟨Z2009,Z5508,Z2009,Z2009⟩,⟨(R u121 Z2936 121),(R (R Z6946 u6 6) u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z789,Z4066,Z789,Z789⟩,⟨(R u91 Z1389 91),Z4959,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2401,Z6016,Z2401,Z2401⟩,⟨Z3158,(R (R Z7035 u6 6) u70 70),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3210 u110 110),Z7169,(R u65 Z21 65)⟩,⟨Z815,(R Z4150 u100 100),Z815,Z815⟩,⟨(R u91 Z1425 91),Z5072,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2437,(R (R Z6071 u6 6) u70 70),Z2437,Z2437⟩⟩,⟨⟨Z334,Z3384,(R Z7606 u110 110),Z334⟩,⟨(R u91 Z973 91),Z4446,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1543,Z5201,Z1543,Z1543⟩,⟨Z2626,(R Z6606 u110 110),Z2626,Z2626⟩⟩,⟨⟨(R u27 Z531 27),Z3591,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1128,(R Z4757 u8 8),Z1128,Z1128⟩,⟨Z1658,Z5409,Z1658,Z1658⟩,⟨(R u120 Z2837 120),(R (R (R Z6895 u6 6) u70 70) u110 110),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R Z718 u70 70),Z3859,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u120 Z1246 120),(R (R Z4860 u8 8) u100 100),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2170,(R Z5616 u100 100),Z2170,Z2170⟩,⟨(R u121 Z2974 121),(R (R Z6970 u6 6) u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3263,(R Z7266 u110 110),(R u65 Z69 65)⟩,⟨(R u1 Z836 1),Z4222,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1481,Z5090,Z1481,Z1481⟩,⟨Z2471,Z6118,Z2471,Z2471⟩⟩,⟨⟨Z399,Z3446,Z7790,Z399⟩,⟨Z1013,Z4522,Z1013,Z1013⟩,⟨(R u27 Z1565 27),Z5292,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2661,(R (R Z6715 u6 6) u70 70),Z2661,Z2661⟩⟩,⟨⟨(R Z588 u44 44),Z3651,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1157,(R Z4781 u8 8),Z1157,Z1157⟩,⟨(R Z1817 u97 97),Z5438,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u120 Z2898 120),(R (R Z6913 u6 6) u70 70),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z747,Z3883,Z747,Z747⟩,⟨Z1329,(R Z4893 u8 8),Z1329,Z1329⟩,⟨(R u108 Z2259 108),Z5750,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6990 u6 6) u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3294,Z7411,(R u65 Z129 65)⟩,⟨Z904,Z4290,Z904,Z904⟩,⟨Z1505,Z5126,Z1505,Z1505⟩,⟨Z2545,Z6334,Z2545,Z2545⟩⟩,⟨⟨Z459,Z3491,Z459,Z459⟩,⟨Z1039,Z4614,Z1039,Z1039⟩,⟨Z1606,(R Z5330 u100 100),Z1606,Z1606⟩,⟨Z2688,Z6744,Z2688,Z2688⟩⟩,⟨⟨Z621,Z3754,Z621,Z621⟩,⟨Z1189,(R Z4798 u8 8),Z1189,Z1189⟩,⟨(R u38 (R u37 Z1908 37) 38),(R Z5470 u100 100),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R u57 Z2917 57),(R (R Z6932 u6 6) u70 70),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z772,(R Z4014 u8 8),Z772,Z772⟩,⟨(R u27 Z1374 27),Z4935,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2325 u110 110),(R Z5788 u100 100),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u57 Z3118 57),(R (R (R Z7023 u6 6) u70 70) u110 110),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨Z188,Z3325,Z7490,Z188⟩,⟨Z929,Z4370,Z929,Z929⟩,⟨Z1527,(R Z5155 u100 100),Z1527,Z1527⟩,⟨Z2580,Z6438,Z2580,Z2580⟩⟩,⟨⟨Z495,Z3540,Z495,Z495⟩,⟨Z1094,Z4698,Z1094,Z1094⟩,⟨Z1635,(R Z5375 u100 100),Z1635,Z1635⟩,⟨(R u120 Z2780 120),Z6852,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z672,Z3794,Z672,Z672⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4821 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R Z2059 u100 100) u102 102),(R Z5545 u100 100),(R (R Z2059 u100 100) u102 102),(R (R Z2059 u100 100) u102 102)⟩,⟨(R u121 Z2941 121),(R (R Z6951 u6 6) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4082 u100 100),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1393 91),Z4965,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2407 u39 39),(R (R Z6032 u6 6) u70 70),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3174,Z7056,Z3174,Z3174⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3231,(R Z7182 u110 110),(R u65 Z26 65)⟩,⟨Z820,Z4170,Z820,Z820⟩,⟨(R u91 Z1429 91),Z5076,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2444,(R (R Z6082 u6 6) u70 70),Z2444,Z2444⟩⟩,⟨⟨Z349,Z3390,(R Z7637 u110 110),Z349⟩,⟨(R u91 Z982 91),Z4466,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1547,Z5219,Z1547,Z1547⟩,⟨Z2641,Z6626,Z2641,Z2641⟩⟩,⟨⟨(R u91 Z548 91),Z3604,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1136,(R Z4761 u8 8),Z1136,Z1136⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z5417,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨Z2845,(R (R Z6899 u6 6) u70 70),Z2845,Z2845⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z3863,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4867 u8 8) u100 100),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2197 108),Z5660,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2978 121),(R (R (R Z6976 u6 6) u70 70) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3268,Z7308,(R u1 Z89 1)⟩,⟨(R u65 Z866 65),Z4242,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1488,Z5096,Z1488,Z1488⟩,⟨(R Z2485 u110 110),Z6154,(R Z2485 u110 110),(R Z2485 u110 110)⟩⟩,⟨⟨(R Z403 u70 70),Z3456,(R Z7807 u110 110),(R Z403 u70 70)⟩,⟨Z1019,Z4542,Z1019,Z1019⟩,⟨(R u27 Z1572 27),Z5313,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2668 u56 56),(R (R Z6719 u6 6) u70 70),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z596,Z3689,Z596,Z596⟩,⟨Z1167,(R Z4785 u8 8),Z1167,Z1167⟩,⟨Z1837,Z5443,Z1837,Z1837⟩,⟨(R u120 Z2902 120),(R (R Z6917 u6 6) u70 70),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z754,Z3891,Z754,Z754⟩,⟨Z1347,Z4905,Z1347,Z1347⟩,⟨(R u108 Z2268 108),(R Z5767 u100 100),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R Z3075 u44 44),(R (R Z7004 u6 6) u70 70),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨Z161,Z3300,Z7422,Z161⟩,⟨Z908,Z4310,Z908,Z908⟩,⟨Z1509,(R Z5138 u100 100),Z1509,Z1509⟩,⟨Z2563,Z6341,Z2563,Z2563⟩⟩,⟨⟨Z469,Z3510,Z469,Z469⟩,⟨Z1044,Z4638,Z1044,Z1044⟩,⟨Z1621,Z5340,Z1621,Z1621⟩,⟨(R u101 Z2732 101),Z6759,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3758,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1195,(R (R Z4803 u8 8) u100 100),Z1195,Z1195⟩,⟨(R u101 Z1987 101),Z5480,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z2927 57),(R (R Z6937 u6 6) u70 70),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z776,(R Z4030 u8 8),Z776,Z776⟩,⟨(R u91 Z1380 91),(R Z4942 u100 100),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2345,Z5852,Z2345,Z2345⟩,⟨(R u121 Z3137 121),(R (R Z7027 u6 6) u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3333,(R Z7506 u110 110),(R Z192 u100 100)⟩,⟨Z933,Z4390,Z933,Z933⟩,⟨Z1531,Z5172,Z1531,Z1531⟩,⟨(R u98 Z2584 98),Z6458,(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z500,Z3548,Z500,Z500⟩,⟨Z1099,Z4726,Z1099,Z1099⟩,⟨Z1644,(R Z5380 u100 100),Z1644,Z1644⟩,⟨(R u120 Z2792 120),Z6874,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z678,Z3811,Z678,Z678⟩,⟨Z1230,(R Z4837 u8 8),Z1230,Z1230⟩,⟨(R u121 Z2100 121),Z5567,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2945 121),(R (R Z6956 u6 6) u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4098,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1397 27),Z5011,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2420,(R (R Z6044 u6 6) u70 70),Z2420,Z2420⟩,⟨Z3182,Z7103,Z3182,Z3182⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3199,Z7117,(R u1 Z6 1)⟩,⟨Z808,Z4122,Z808,Z808⟩,⟨(R u27 Z1402 27),Z5044,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2429,(R (R Z6054 u6 6) u70 70),Z2429,Z2429⟩⟩,⟨⟨Z300,Z3351,Z7570,Z300⟩,⟨(R u27 Z945 27),Z4418,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1536,Z5180,Z1536,Z1536⟩,⟨Z2594,Z6516,Z2594,Z2594⟩⟩,⟨⟨Z507,Z3566,Z507,Z507⟩,⟨Z1108,(R Z4748 u8 8),Z1108,Z1108⟩,⟨Z1649,Z5400,Z1649,Z1649⟩,⟨Z2824,(R (R Z6886 u6 6) u70 70),Z2824,Z2824⟩⟩,⟨⟨Z690,Z3823,Z690,Z690⟩,⟨(R u120 Z1236 120),(R Z4846 u8 8),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2117,Z5580,Z2117,Z2117⟩,⟨(R u57 Z2950 57),(R (R Z6962 u6 6) u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨Z35,Z3247,Z7211,Z35⟩,⟨Z825,Z4194,Z825,Z825⟩,⟨Z1468,Z5081,Z1468,Z1468⟩,⟨Z2455,(R (R Z6092 u6 6) u70 70),Z2455,Z2455⟩⟩,⟨⟨Z386,Z3433,(R Z7674 u110 110),Z386⟩,⟨Z1001,Z4490,Z1001,Z1001⟩,⟨Z1552,Z5251,Z1552,Z1552⟩,⟨Z2647,Z6694,Z2647,Z2647⟩⟩,⟨⟨(R u91 Z558 91),Z3618,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1147 u70 70),(R Z4767 u8 8),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5428,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u120 Z2889 120),(R (R Z6904 u6 6) u70 70),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z733,Z3873,Z733,Z733⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4881 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2205 108),(R Z5710 u100 100),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6981 u6 6) u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3277,(R Z7337 u110 110),(R u65 Z115 65)⟩,⟨Z885,Z4262,Z885,Z885⟩,⟨Z1498,Z5114,Z1498,Z1498⟩,⟨(R u121 Z2519 121),Z6246,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u1 Z415 1),Z3467,(R Z7840 u110 110),(R u1 Z415 1)⟩,⟨Z1030,(R Z4566 u100 100),Z1030,Z1030⟩,⟨(R u91 Z1590 91),Z5319,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2675,(R (R Z6726 u6 6) u70 70),Z2675,Z2675⟩⟩,⟨⟨(R u108 Z606 108),Z3716,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1177,(R Z4790 u8 8),Z1177,Z1177⟩,⟨(R u101 Z1896 101),Z5461,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2907 120),(R (R Z6924 u6 6) u70 70),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z760,(R Z3986 u8 8),Z760,Z760⟩,⟨Z1355,Z4919,Z1355,Z1355⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z5773 u100 100),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u108 Z3095 108),(R (R (R Z7010 u6 6) u70 70) u110 110),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R u120 Z3308 120),(R Z7462 u110 110),(R Z166 u8 8)⟩,⟨Z920,Z4334,Z920,Z920⟩,⟨Z1514,Z5145,Z1514,Z1514⟩,⟨(R u98 Z2570 98),Z6398,(R u98 Z2570 98),(R u98 Z2570 98)⟩⟩,⟨⟨Z481,Z3519,Z481,Z481⟩,⟨Z1072,Z4662,Z1072,Z1072⟩,⟨Z1627,Z5352,Z1627,Z1627⟩,⟨(R u101 Z2742 101),Z6795,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z663,Z3767,Z663,Z663⟩,⟨Z1200,(R Z4812 u8 8),Z1200,Z1200⟩,⟨(R u101 Z1998 101),Z5493,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2933 121),(R (R Z6943 u6 6) u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z783,Z4054,Z783,Z783⟩,⟨(R u91 Z1385 91),Z4951,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2388,Z5998,Z2388,Z2388⟩,⟨(R u121 Z3149 121),(R (R Z7032 u6 6) u70 70),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z3207 u110 110),(R Z7162 u110 110),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z812,Z4138,Z812,Z812⟩,⟨(R u91 Z1422 91),Z5065,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2433,(R (R Z6068 u6 6) u70 70),Z2433,Z2433⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3357,Z7577,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z967 91),Z4434,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1540,Z5192,Z1540,Z1540⟩,⟨Z2616,Z6590,Z2616,Z2616⟩⟩,⟨⟨(R u27 Z518 27),Z3575,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1123,(R Z4754 u8 8),Z1123,Z1123⟩,⟨Z1655,Z5405,Z1655,Z1655⟩,⟨(R (R Z2831 u39 39) u56 56),(R (R Z6890 u6 6) u70 70),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨Z700,Z3835,Z700,Z700⟩,⟨(R u120 Z1242 120),(R Z4856 u8 8),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u108 (R u98 Z2157 98) 108),Z5596,(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,⟨(R u57 Z2955 57),(R (R Z6967 u6 6) u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3259,Z7234,(R u65 Z63 65)⟩,⟨Z829,Z4210,Z829,Z829⟩,⟨Z1475,Z5086,Z1475,Z1475⟩,⟨(R u108 Z2468 108),(R (R Z6100 u6 6) u70 70),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z396,Z3441,Z7773,Z396⟩,⟨Z1010,Z4510,Z1010,Z1010⟩,⟨(R u27 Z1559 27),(R Z5270 u100 100),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2655,Z6706,Z2655,Z2655⟩⟩,⟨⟨Z576,Z3644,Z576,Z576⟩,⟨Z1151,(R (R Z4774 u8 8) u100 100),Z1151,Z1151⟩,⟨(R (R Z1813 u97 97) u100 100),Z5432,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u120 Z2895 120),(R (R Z6909 u6 6) u70 70),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z742,Z3880,Z742,Z742⟩,⟨Z1321,(R Z4886 u8 8),Z1321,Z1321⟩,⟨(R u108 Z2253 108),Z5735,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6987 u6 6) u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3288 u56 56),(R Z7384 u110 110),(R u65 Z125 65)⟩,⟨Z897,Z4278,Z897,Z897⟩,⟨Z1502,Z5120,Z1502,Z1502⟩,⟨(R u121 Z2532 121),Z6301,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u65 Z447 65),Z3472,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1036,(R Z4586 u100 100),Z1036,Z1036⟩,⟨(R u91 Z1597 91),Z5324,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2682,(R (R Z6730 u6 6) u70 70),Z2682,Z2682⟩⟩,⟨⟨(R u108 Z611 108),Z3743,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1186,(R Z4794 u8 8),Z1186,Z1186⟩,⟨(R u101 Z1903 101),(R Z5466 u100 100),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2911 120),(R (R Z6929 u6 6) u70 70),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z768,(R Z4002 u8 8),Z768,Z768⟩,⟨(R u27 Z1363 27),Z4930,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2317 101),(R Z5780 u100 100),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3105,(R (R Z7014 u6 6) u70 70),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z178,Z3319,(R Z7474 u110 110),Z178⟩,⟨Z924,Z4358,Z924,Z924⟩,⟨Z1518,(R Z5151 u100 100),Z1518,Z1518⟩,⟨(R u98 Z2577 98),Z6418,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨Z485,Z3536,Z485,Z485⟩,⟨Z1091,Z4682,Z1091,Z1091⟩,⟨Z1631,Z5370,Z1631,Z1631⟩,⟨Z2753,Z6821,Z2753,Z2753⟩⟩,⟨⟨Z669,Z3784,Z669,Z669⟩,⟨Z1206,(R (R Z4816 u8 8) u100 100),Z1206,Z1206⟩,⟨Z2011,Z5535,Z2011,Z2011⟩,⟨(R u121 Z2938 121),(R (R Z6947 u6 6) u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z790,Z4070,Z790,Z790⟩,⟨(R u91 Z1390 91),Z4960,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2403 u39 39) u45 45),Z6018,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3161,(R (R Z7036 u6 6) u70 70),Z3161,Z3161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,Z7172,(R u65 Z22 65)⟩,⟨Z817,Z4154,Z817,Z817⟩,⟨(R u91 Z1426 91),Z5073,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2438,(R (R Z6072 u6 6) u70 70),Z2438,Z2438⟩⟩,⟨⟨Z336,Z3385,(R Z7622 u110 110),Z336⟩,⟨(R u91 Z977 91),Z4450,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1544,Z5205,Z1544,Z1544⟩,⟨Z2632,Z6610,Z2632,Z2632⟩⟩,⟨⟨(R u91 Z541 91),Z3593,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1130,(R (R Z4758 u8 8) u100 100),Z1130,Z1130⟩,⟨(R u98 Z1758 98),Z5410,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u120 Z2839 120),(R (R Z6896 u6 6) u70 70),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z3860,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u120 Z1247 120),(R (R Z4861 u8 8) u100 100),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R Z2193 u44 44),Z5635,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2975 121),(R (R Z6971 u6 6) u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3264,(R Z7278 u110 110),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u1 Z840 1),Z4226,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1482,Z5091,Z1482,Z1482⟩,⟨(R u108 Z2478 108),Z6122,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R Z400 u70 70),Z3447,(R Z7803 u110 110),(R Z400 u70 70)⟩,⟨Z1014,Z4526,Z1014,Z1014⟩,⟨(R u27 Z1566 27),Z5295,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2662,(R (R Z6716 u6 6) u70 70),Z2662,Z2662⟩⟩,⟨⟨(R Z589 u44 44),Z3654,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1158,(R Z4782 u8 8),Z1158,Z1158⟩,⟨Z1824,Z5440,Z1824,Z1824⟩,⟨(R u120 Z2899 120),(R (R Z6914 u6 6) u70 70),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z749,Z3887,Z749,Z749⟩,⟨Z1330,(R Z4901 u8 8),Z1330,Z1330⟩,⟨(R u108 Z2261 108),Z5751,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3052,(R (R Z6991 u6 6) u70 70),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u120 Z3295 120),(R Z7417 u110 110),(R u65 Z130 65)⟩,⟨Z905,Z4294,Z905,Z905⟩,⟨Z1506,Z5127,Z1506,Z1506⟩,⟨Z2554,Z6336,Z2554,Z2554⟩⟩,⟨⟨Z460,Z3506,Z460,Z460⟩,⟨Z1040,Z4618,Z1040,Z1040⟩,⟨Z1608,Z5333,Z1608,Z1608⟩,⟨(R u120 Z2691 120),Z6746,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z630,Z3755,Z630,Z630⟩,⟨Z1190,(R Z4799 u8 8),Z1190,Z1190⟩,⟨(R u38 (R u37 Z1913 37) 38),(R Z5471 u100 100),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u57 Z2918 57),(R (R Z6933 u6 6) u70 70),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z773,(R Z4018 u8 8),Z773,Z773⟩,⟨(R u27 Z1377 27),Z4937,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2341,Z5844,Z2341,Z2341⟩,⟨(R (R Z3129 u45 45) u53 53),(R (R (R Z7024 u6 6) u70 70) u110 110),(R (R Z3129 u45 45) u53 53),(R (R Z3129 u45 45) u53 53)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3326,Z7493,(R Z189 u100 100)⟩,⟨Z930,Z4374,Z930,Z930⟩,⟨Z1528,(R Z5156 u100 100),Z1528,Z1528⟩,⟨(R u98 Z2581 98),Z6442,(R u98 Z2581 98),(R u98 Z2581 98)⟩⟩,⟨⟨Z497,Z3545,Z497,Z497⟩,⟨Z1095,Z4702,Z1095,Z1095⟩,⟨Z1636,(R Z5376 u100 100),Z1636,Z1636⟩,⟨(R u120 Z2781 120),Z6855,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z674,Z3799,Z674,Z674⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4823 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u57 Z2067 57),(R Z5546 u100 100),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2942 121),(R (R (R Z6953 u6 6) u70 70) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4086,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1394,Z5005,Z1394,Z1394⟩,⟨Z2414,(R (R Z6036 u6 6) u70 70),Z2414,Z2414⟩,⟨Z3178,Z7067,Z3178,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3233,Z7183,(R u65 Z28 65)⟩,⟨Z821,Z4178,Z821,Z821⟩,⟨(R u91 Z1430 91),Z5077,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2445,(R (R Z6084 u6 6) u70 70),Z2445,Z2445⟩⟩,⟨⟨Z350,Z3412,Z7638,Z350⟩,⟨Z985,Z4470,Z985,Z985⟩,⟨Z1548,Z5221,Z1548,Z1548⟩,⟨Z2642,Z6676,Z2642,Z2642⟩⟩,⟨⟨(R u91 Z550 91),Z3613,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1139,(R Z4762 u8 8),Z1139,Z1139⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z5420,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨Z2858,(R (R Z6900 u6 6) u70 70),Z2858,Z2858⟩⟩,⟨⟨Z724,Z3864,Z724,Z724⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4869 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2198 108),Z5661,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2979 121),(R (R Z6977 u6 6) u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3270,Z7320,(R u1 Z92 1)⟩,⟨(R u65 Z868 65),Z4246,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1493,Z5097,Z1493,Z1493⟩,⟨Z2488,Z6158,Z2488,Z2488⟩⟩,⟨⟨(R Z405 u70 70),Z3460,Z7811,(R Z405 u70 70)⟩,⟨Z1021,Z4546,Z1021,Z1021⟩,⟨(R u91 Z1580 91),Z5314,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2670 u56 56),(R (R Z6720 u6 6) u70 70),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u108 Z598 108),Z3691,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1170,(R Z4786 u8 8),Z1170,Z1170⟩,⟨(R (R Z1839 u34 34) u44 44),Z5452,(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u120 Z2903 120),(R (R Z6918 u6 6) u70 70),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z755,Z3892,Z755,Z755⟩,⟨Z1350,Z4906,Z1350,Z1350⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z5768 u100 100),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R Z3076 u44 44),(R (R Z7005 u6 6) u70 70),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R u120 Z3301 120),Z7426,(R Z162 u8 8)⟩,⟨Z909,Z4314,Z909,Z909⟩,⟨Z1510,Z5140,Z1510,Z1510⟩,⟨(R Z2564 u34 34),Z6366,(R Z2564 u34 34),(R Z2564 u34 34)⟩⟩,⟨⟨Z471,Z3512,Z471,Z471⟩,⟨(R Z1063 u5 5),Z4642,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1622,Z5341,Z1622,Z1622⟩,⟨(R u101 Z2734 101),Z6764,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z647,Z3760,Z647,Z647⟩,⟨Z1196,(R Z4806 u8 8),Z1196,Z1196⟩,⟨(R u101 Z1988 101),Z5481,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2929 57),(R (R Z6938 u6 6) u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z777,(R Z4038 u8 8),Z777,Z777⟩,⟨(R u91 Z1381 91),Z4945,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2348,Z5854,Z2348,Z2348⟩,⟨(R u121 Z3138 121),(R (R Z7028 u6 6) u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3335,Z7507,(R Z193 u100 100)⟩,⟨Z934,Z4394,Z934,Z934⟩,⟨Z1532,Z5173,Z1532,Z1532⟩,⟨Z2585,Z6462,Z2585,Z2585⟩⟩,⟨⟨Z501,Z3550,Z501,Z501⟩,⟨Z1100,Z4730,Z1100,Z1100⟩,⟨Z1645,(R Z5381 u100 100),Z1645,Z1645⟩,⟨(R u120 Z2794 120),Z6880,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z681,Z3818,Z681,Z681⟩,⟨(R u120 Z1231 120),(R Z4838 u8 8),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u121 Z2102 121),Z5569,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2946,(R (R Z6957 u6 6) u70 70),Z2946,Z2946⟩⟩,⟨⟨Z804,Z4102,Z804,Z804⟩,⟨(R u27 Z1398 27),(R Z5020 u100 100),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2421,(R (R Z6046 u6 6) u70 70),Z2421,Z2421⟩,⟨Z3184,Z7106,Z3184,Z3184⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3202,Z7127,(R u1 Z9 1)⟩,⟨Z809,Z4126,Z809,Z809⟩,⟨(R u27 Z1403 27),Z5056,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2430,(R (R Z6056 u6 6) u70 70),Z2430,Z2430⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3352,(R Z7572 u110 110),(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z954 27),Z4422,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1537,Z5184,Z1537,Z1537⟩,⟨Z2595,Z6518,Z2595,Z2595⟩⟩,⟨⟨Z509,Z3569,Z509,Z509⟩,⟨Z1110,(R Z4751 u8 8),Z1110,Z1110⟩,⟨Z1651,Z5401,Z1651,Z1651⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R Z6887 u6 6) u70 70),(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z694,Z3824,Z694,Z694⟩,⟨(R u120 Z1237 120),(R Z4847 u8 8),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R (R Z2138 u34 34) u44 44),Z5584,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨(R u57 Z2951 57),(R (R Z6963 u6 6) u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3251,Z7223,(R u1 Z37 1)⟩,⟨Z826,Z4198,Z826,Z826⟩,⟨Z1469,Z5082,Z1469,Z1469⟩,⟨(R Z2460 u44 44),(R (R Z6094 u6 6) u70 70),(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨Z387,Z3434,Z7678,Z387⟩,⟨Z1002,Z4494,Z1002,Z1002⟩,⟨Z1553,Z5255,Z1553,Z1553⟩,⟨Z2649,Z6698,Z2649,Z2649⟩⟩,⟨⟨Z560,Z3619,Z560,Z560⟩,⟨Z1148,(R Z4768 u8 8),Z1148,Z1148⟩,⟨(R (R Z1788 u33 33) u39 39),Z5429,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u120 Z2890 120),(R (R Z6905 u6 6) u70 70),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z735,Z3874,Z735,Z735⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4882 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2222,(R Z5715 u100 100),Z2222,Z2222⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6983 u6 6) u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3280,Z7338,(R u65 Z116 65)⟩,⟨Z888,Z4266,Z888,Z888⟩,⟨Z1499,Z5115,Z1499,Z1499⟩,⟨(R u121 Z2523 121),Z6258,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u65 Z434 65),Z3469,(R Z7841 u110 110),(R u65 Z434 65)⟩,⟨Z1031,(R Z4570 u100 100),Z1031,Z1031⟩,⟨(R u91 Z1591 91),Z5320,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2677,(R (R Z6727 u6 6) u70 70),Z2677,Z2677⟩⟩,⟨⟨Z608,Z3718,Z608,Z608⟩,⟨Z1180,(R Z4791 u8 8),Z1180,Z1180⟩,⟨(R u101 Z1897 101),Z5462,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 Z2908 120),(R (R (R Z6926 u6 6) u70 70) u110 110),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z761,(R Z3990 u8 8),Z761,Z761⟩,⟨Z1356,Z4921,Z1356,Z1356⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z5774 u100 100),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u108 Z3097 108),(R (R Z7011 u6 6) u70 70),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R u120 Z3310 120),Z7463,(R Z167 u8 8)⟩,⟨Z921,Z4342,Z921,Z921⟩,⟨Z1515,Z5146,Z1515,Z1515⟩,⟨Z2571,Z6402,Z2571,Z2571⟩⟩,⟨⟨Z482,Z3521,Z482,Z482⟩,⟨Z1077,Z4666,Z1077,Z1077⟩,⟨Z1628,Z5361,Z1628,Z1628⟩,⟨(R u101 Z2745 101),Z6798,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z665,Z3776,Z665,Z665⟩,⟨Z1201,(R Z4813 u8 8),Z1201,Z1201⟩,⟨(R u101 Z1999 101),Z5506,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2934 121),(R (R Z6944 u6 6) u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z784,Z4058,Z784,Z784⟩,⟨(R u91 Z1387 91),Z4953,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2389,Z6000,Z2389,Z2389⟩,⟨(R u121 Z3150 121),(R (R Z7033 u6 6) u70 70),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3208 u110 110),Z7166,(R u65 Z19 65)⟩,⟨Z813,Z4142,Z813,Z813⟩,⟨(R u91 Z1423 91),Z5066,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2434,(R (R Z6069 u6 6) u70 70),Z2434,Z2434⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3359,Z7601,(R (R Z326 u5 5) u39 39)⟩,⟨(R u91 Z970 91),Z4438,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1541,Z5193,Z1541,Z1541⟩,⟨Z2621,Z6594,Z2621,Z2621⟩⟩,⟨⟨(R u27 Z522 27),Z3578,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1125,(R Z4755 u8 8),Z1125,Z1125⟩,⟨Z1656,Z5406,Z1656,Z1656⟩,⟨(R u120 Z2834 120),(R (R Z6892 u6 6) u70 70),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z703,Z3854,Z703,Z703⟩,⟨(R u120 Z1243 120),(R Z4857 u8 8),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u108 (R u98 Z2158 98) 108),Z5601,(R u108 (R u98 Z2158 98) 108),(R u108 (R u98 Z2158 98) 108)⟩,⟨(R u57 Z2956 57),(R (R Z6968 u6 6) u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3260,Z7235,(R u65 Z64 65)⟩,⟨Z830,(R Z4214 u100 100),Z830,Z830⟩,⟨Z1476,Z5087,Z1476,Z1476⟩,⟨Z2469,Z6109,Z2469,Z2469⟩⟩,⟨⟨Z397,Z3443,(R Z7784 u110 110),Z397⟩,⟨Z1011,(R Z4514 u100 100),Z1011,Z1011⟩,⟨(R u27 Z1560 27),(R Z5274 u100 100),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2656,(R (R Z6713 u6 6) u70 70),Z2656,Z2656⟩⟩,⟨⟨Z582,Z3645,Z582,Z582⟩,⟨Z1152,(R Z4776 u8 8),Z1152,Z1152⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z5433 u100 100),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u120 Z2896 120),(R (R (R Z6911 u6 6) u70 70) u110 110),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z745,Z3881,Z745,Z745⟩,⟨Z1324,(R Z4887 u8 8),Z1324,Z1324⟩,⟨(R u108 Z2255 108),Z5736,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6988 u6 6) u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3291,(R Z7387 u110 110),(R u65 Z126 65)⟩,⟨Z898,Z4282,Z898,Z898⟩,⟨Z1503,Z5122,Z1503,Z1503⟩,⟨(R Z2537 u97 97),Z6308,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R u65 Z450 65),Z3488,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1037,Z4594,Z1037,Z1037⟩,⟨(R u91 Z1598 91),Z5325,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u120 Z2684 120),Z6731,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z612,Z3750,Z612,Z612⟩,⟨Z1187,(R Z4796 u8 8),Z1187,Z1187⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R Z5467 u100 100),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R u57 Z2915 57),(R (R Z6930 u6 6) u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z770,(R Z4006 u8 8),Z770,Z770⟩,⟨(R u27 Z1365 27),Z4931,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2320 101),(R Z5782 u100 100),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3106 57),(R (R Z7015 u6 6) u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨Z181,Z3320,(R Z7478 u110 110),Z181⟩,⟨Z925,Z4362,Z925,Z925⟩,⟨Z1519,(R Z5152 u100 100),Z1519,Z1519⟩,⟨Z2578,Z6432,Z2578,Z2578⟩⟩,⟨⟨Z488,Z3538,Z488,Z488⟩,⟨Z1092,Z4686,Z1092,Z1092⟩,⟨Z1632,Z5371,Z1632,Z1632⟩,⟨Z2771,(R Z6823 u110 110),Z2771,Z2771⟩⟩,⟨⟨Z670,Z3787,Z670,Z670⟩,⟨Z1212,(R Z4818 u8 8),Z1212,Z1212⟩,⟨(R (R (R Z2036 u8 8) u39 39) u56 56),Z5537,(R (R (R Z2036 u8 8) u39 39) u56 56),(R (R (R Z2036 u8 8) u39 39) u56 56)⟩,⟨(R u121 Z2939 121),(R (R Z6948 u6 6) u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z793,Z4074,Z793,Z793⟩,⟨(R u91 Z1391 91),Z4963,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2404 u39 39) u45 45),Z6022,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3172,(R Z7047 u110 110),Z3172,Z3172⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3219,Z7173,(R u65 Z24 65)⟩,⟨Z818,Z4162,Z818,Z818⟩,⟨(R u91 Z1427 91),Z5074,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2439,(R (R (R Z6078 u6 6) u70 70) u110 110),Z2439,Z2439⟩⟩,⟨⟨Z347,Z3386,Z7628,Z347⟩,⟨(R u91 Z979 91),Z4458,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1545,Z5214,Z1545,Z1545⟩,⟨Z2633,Z6614,Z2633,Z2633⟩⟩,⟨⟨(R u91 Z544 91),Z3595,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1132,(R Z4759 u8 8),Z1132,Z1132⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z5415,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R u120 Z2840 120),(R (R Z6897 u6 6) u70 70),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z3861,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1248,(R (R Z4863 u8 8) u100 100),Z1248,Z1248⟩,⟨(R Z2194 u44 44),Z5636,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2976 121),(R (R Z6973 u6 6) u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3265,Z7294,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u65 Z859 65),Z4230,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1483,(R Z5092 u100 100),Z1483,Z1483⟩,⟨(R u108 Z2479 108),Z6134,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R Z401 u70 70),Z3449,(R Z7805 u110 110),(R Z401 u70 70)⟩,⟨Z1015,Z4530,Z1015,Z1015⟩,⟨(R u27 Z1570 27),Z5300,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2663,(R (R Z6717 u6 6) u70 70),Z2663,Z2663⟩⟩,⟨⟨(R Z590 u44 44),Z3656,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1160,(R Z4783 u8 8),Z1160,Z1160⟩,⟨Z1825,Z5441,Z1825,Z1825⟩,⟨(R u120 Z2900 120),(R (R Z6915 u6 6) u70 70),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z752,Z3888,Z752,Z752⟩,⟨Z1331,(R Z4902 u8 8),Z1331,Z1331⟩,⟨(R u108 Z2262 108),Z5752,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R Z3073 u44 44),(R (R Z7001 u6 6) u70 70),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩⟩,⟨⟨⟨Z141,(R u120 Z3298 120),Z7418,Z141⟩,⟨Z906,Z4302,Z906,Z906⟩,⟨Z1507,Z5131,Z1507,Z1507⟩,⟨Z2556,Z6338,Z2556,Z2556⟩⟩,⟨⟨Z462,Z3508,Z462,Z462⟩,⟨Z1041,Z4622,Z1041,Z1041⟩,⟨Z1614,Z5335,Z1614,Z1614⟩,⟨(R Z2697 u100 100),Z6747,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3756,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1193,(R Z4800 u8 8),Z1193,Z1193⟩,⟨(R u101 Z1985 101),(R Z5472 u100 100),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2924 57),(R (R Z6934 u6 6) u70 70),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z774,(R Z4022 u8 8),Z774,Z774⟩,⟨(R u91 Z1378 91),Z4938,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2342,Z5850,Z2342,Z2342⟩,⟨(R u121 Z3132 121),(R (R (R Z7025 u6 6) u70 70) u110 110),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3327,Z7503,(R Z190 u100 100)⟩,⟨Z931,Z4378,Z931,Z931⟩,⟨Z1529,Z5165,Z1529,Z1529⟩,⟨Z2582,Z6445,Z2582,Z2582⟩⟩,⟨⟨Z498,Z3546,Z498,Z498⟩,⟨Z1096,Z4706,Z1096,Z1096⟩,⟨Z1640,(R Z5377 u100 100),Z1640,Z1640⟩,⟨(R u120 Z2783 120),Z6859,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z675,Z3800,Z675,Z675⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4825 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u121 Z2093 121),(R Z5548 u100 100),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2943 121),(R (R Z6954 u6 6) u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4090,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1395 27),Z5009,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2415,(R (R Z6038 u6 6) u70 70),Z2415,Z2415⟩,⟨Z3180,Z7081,Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3234,Z7204,(R u65 Z29 65)⟩,⟨Z822,Z4182,Z822,Z822⟩,⟨Z1446,(R Z5078 u100 100),Z1446,Z1446⟩,⟨Z2449,(R (R Z6086 u6 6) u70 70),Z2449,Z2449⟩⟩,⟨⟨Z352,Z3413,Z7656,Z352⟩,⟨Z989,(R Z4474 u100 100),Z989,Z989⟩,⟨Z1549,Z5230,Z1549,Z1549⟩,⟨Z2644,Z6678,Z2644,Z2644⟩⟩,⟨⟨(R u91 Z554 91),Z3614,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1142 u70 70),(R Z4763 u8 8),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z5421 u100 100),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u120 Z2886 120),(R (R Z6901 u6 6) u70 70),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z726,Z3866,Z726,Z726⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4874 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2200 108),(R Z5671 u100 100),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2980 121),(R (R Z6978 u6 6) u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3271,Z7321,(R u1 Z99 1)⟩,⟨(R u65 Z875 65),Z4250,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1494,Z5099,Z1494,Z1494⟩,⟨(R u57 Z2490 57),Z6162,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z406,Z3462,(R Z7834 u110 110),Z406⟩,⟨Z1027,Z4550,Z1027,Z1027⟩,⟨(R u91 Z1584 91),Z5315,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2672 u56 56),(R (R Z6722 u6 6) u70 70),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u108 Z600 108),Z3692,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1174,(R Z4787 u8 8),Z1174,Z1174⟩,⟨(R Z1843 u44 44),(R Z5454 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u120 Z2904 120),(R (R Z6919 u6 6) u70 70),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z757,(R Z3974 u8 8),Z757,Z757⟩,⟨Z1351,Z4910,Z1351,Z1351⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z5769 u100 100),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R Z3077 u44 44),(R (R Z7006 u6 6) u70 70),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3302,Z7430,(R Z163 u8 8)⟩,⟨Z910,Z4318,Z910,Z910⟩,⟨Z1511,Z5141,Z1511,Z1511⟩,⟨(R Z2565 u34 34),Z6370,(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨Z472,Z3514,Z472,Z472⟩,⟨(R (R Z1065 u5 5) u53 53),Z4646,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1623,Z5345,Z1623,Z1623⟩,⟨(R u101 Z2736 101),Z6771,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z648,Z3762,Z648,Z648⟩,⟨Z1197,(R Z4807 u8 8),Z1197,Z1197⟩,⟨(R u101 Z1995 101),Z5487,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2930 121),(R (R (R Z6940 u6 6) u70 70) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z778,(R Z4042 u8 8),Z778,Z778⟩,⟨(R u91 Z1382 91),Z4946,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u38 Z2349 38),Z5872,(R u38 Z2349 38),(R u38 Z2349 38)⟩,⟨(R u121 Z3142 121),(R (R Z7029 u6 6) u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3337,Z7517,(R u101 (R u65 Z233 65) 101)⟩,⟨Z935,Z4402,Z935,Z935⟩,⟨Z1533,Z5175,Z1533,Z1533⟩,⟨(R u98 Z2586 98),Z6476,(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨Z504,Z3551,Z504,Z504⟩,⟨Z1102,(R Z4733 u8 8),Z1102,Z1102⟩,⟨Z1646,Z5383,Z1646,Z1646⟩,⟨Z2797,Z6883,Z2797,Z2797⟩⟩,⟨⟨Z683,Z3820,Z683,Z683⟩,⟨Z1232,(R (R Z4839 u8 8) u100 100),Z1232,Z1232⟩,⟨(R u121 Z2106 121),Z5572,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2947 57),(R (R Z6958 u6 6) u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z805,Z4110,Z805,Z805⟩,⟨(R u27 Z1399 27),Z5039,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2424,(R (R Z6048 u6 6) u70 70),Z2424,Z2424⟩,⟨Z3188,(R Z7112 u110 110),Z3188,Z3188⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32444 ok32444)
