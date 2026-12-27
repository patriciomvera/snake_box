import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s29230 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277083) (lf 57349) (lf 57349)) (node (lf 88253503491431971867082756) (lf 1008905279020531764) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862567473) (lf 8191147079233580695564) (lf 70922862567473) (lf 70922862567473)) (node (lf 13208400242012121219142) (lf 8707854103567829532742) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 3288457229) (lf 3244381) (lf 3288457229) (lf 3288457229)) (node (lf 11879686309) (lf 9372026971011221946454) (lf 11879686309) (lf 11879686309)) (node (lf 5436448781) (lf 8707601871202370748430) (lf 5436448781) (lf 5436448781)) (lf 110621361578709332567834702)) (node (node (lf 85232590957989897477251082) (lf 139646433034251) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1482805) (lf 1062947927880466446) (lf 1482805) (lf 1482805)) (node (lf 6510272597) (lf 720660608143589402) (lf 6510272597) (lf 6510272597)) (lf 16980549861)) (node (node (lf 52228882915343) (lf 7084360459103108497438) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548349) (lf 1112510067527876678) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 8191147092427720228900) (lf 1826911) (lf 1826911)) (lf 9445881521099733975230))) (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 6912532487) (lf 1008911876090298432) (lf 6912532487) (lf 6912532487)) (node (lf 141300197728417) (lf 9445624755439914237964) (lf 141300197728417) (lf 141300197728417)) (node (lf 16175112361) (lf 1153052355081388112) (lf 16175112361) (lf 16175112361))) (node (node (lf 14161191059) (lf 3195245) (lf 14161191059) (lf 14161191059)) (node (lf 34637904994319) (lf 1112470481216372748) (lf 34637904994319) (lf 34637904994319)) (node (lf 7449731143) (lf 9445579720543152078862) (lf 7449731143) (lf 7449731143)) (lf 9372022478413690945710)) (node (node (lf 33537051025429) (lf 8855392002071987912728) (lf 33537051025429) (lf 33537051025429)) (node (lf 516153) (lf 1112477079225761818) (lf 516153) (lf 516153)) (node (lf 8120967193) (lf 9445579727140221845530) (lf 8120967193) (lf 8120967193)) (lf 17249018041)) (node (node (lf 122606218043535) (lf 6862999537914772619308) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311901) (lf 1071986461069115443) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161194654) (lf 8117414165925346115632) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926621089889))) (node (node (node (lf 13355901063) (lf 3350935) (lf 13355901063) (lf 13355901063)) (node (lf 1384615) (lf 9372026958916594040896) (lf 1384615) (lf 1384615)) (node (lf 56630687899719) (lf 6936642382528994508814) (lf 56630687899719) (lf 56630687899719)) (lf 16846282987)) (node (node (lf 117110136348821) (lf 3252619) (lf 117110136348821) (lf 117110136348821)) (node (lf 131403384938639) (lf 135799081926668) (lf 131403384938639) (lf 131403384938639)) (node (lf 7584096337) (lf 8707863079980758712334) (lf 7584096337) (lf 7584096337)) (lf 16175194289)) (node (node (lf 85837127663781805736230924) (lf 9297933718055750565916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515577) (lf 135800692539428) (lf 1515577) (lf 1515577)) (node (lf 14967070931) (lf 8191147090228696973344) (lf 14967070931) (lf 14967070931)) (lf 70926889492573)) (node (node (lf 87046201075363972919820312) (lf 1080958476085690412) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115557073053) (lf 6493920523659648335884) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010313297) (lf 8707854091473201627184) (lf 70925010313297) (lf 70925010313297)) (lf 9482770506747171700928))) (node (node (node (lf 13691486349) (lf 3260747) (lf 13691486349) (lf 13691486349)) (node (lf 128654538801314) (lf 1144040757645852744) (lf 128654538801314) (lf 128654538801314)) (node (lf 745551) (lf 6051252710184853962766) (lf 745551) (lf 745551)) (lf 110016382146554406048989228)) (node (node (lf 7895918115861830975622) (lf 3211649) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849705) (lf 806232303759261710) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443482325) (lf 9445525680646158417940) (lf 16443482325) (lf 16443482325)) (lf 2056371)) (node (node (lf 121508719763613) (lf 1134992876326420508) (lf 121508719763613) (lf 121508719763613)) (node (lf 16711622809) (lf 1153019922709741616) (lf 16711622809) (lf 16711622809)) (node (lf 105181121531399715726917660) (lf 9445624766435030515744) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 9445872513900345131196)) (node (node (lf 1335331) (lf 7896071250339426730030) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 8117288045344570212364) (lf 4228341791) (lf 4228341791)) (node (lf 1053968771944571042) (lf 999902477678149692) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3293453)))) (node (node (node (node (lf 548869) (lf 3490079) (lf 548869) (lf 548869)) (node (lf 88255274414894044227608580) (lf 8265105214304626065460) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 96718788228421268288241696) (lf 7305757406889440149516) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 8781650087062056714310) (lf 16040911047) (lf 16040911047))) (node (node (lf 5436219407) (lf 3162463) (lf 5436219407) (lf 5436219407)) (node (lf 12684992677) (lf 9372026976508780085344) (lf 12684992677) (lf 12684992677)) (node (lf 1810637) (lf 792711605111881742) (lf 1810637) (lf 1810637)) (lf 132507192090855)) (node (node (lf 120409073901723) (lf 6641530511643681980440) (lf 120409073901723) (lf 120409073901723)) (node (lf 64324987297813) (lf 1112519959374577678) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510272537) (lf 6493992588950267789338) (lf 6510272537) (lf 6510272537)) (lf 16443547829)) (node (node (lf 88521357615247) (lf 963857187447832606) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311931) (lf 120958292295760) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332689936415) (lf 7305757420083579682852) (lf 53332689936415) (lf 53332689936415)) (lf 70927023841393))) (node (node (node (lf 2483200005) (lf 3359031) (lf 2483200005) (lf 2483200005)) (node (lf 15503532199) (lf 8855392024062220468288) (lf 15503532199) (lf 15503532199)) (node (lf 7121298999747529801888) (lf 1071933684510752780) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1117024664420122792)) (node (node (lf 1220629) (lf 3342701) (lf 1220629) (lf 1220629)) (node (lf 11879702671) (lf 1112477078286237708) (lf 11879702671) (lf 11879702671)) (node (lf 7449731087) (lf 8707754993589701623822) (lf 7449731087) (lf 7449731087)) (lf 62129856946225)) (node (node (lf 51131384569883) (lf 8855446045267516456984) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564857) (lf 135800021450778) (lf 1564857) (lf 1564857)) (node (lf 12691900407449651839000) (lf 999883785980477466) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 8389615675)) (node (node (lf 8191210140627843104918) (lf 8264952087519248678956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95509714830349899919622172) (lf 6051171644292049518604) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1843297) (lf 9445579739234849751088) (lf 1843297) (lf 1843297)) (lf 116061638510497148122693696))) (node (node (node (lf 1245318) (lf 3473729) (lf 1245318) (lf 1245318)) (node (lf 12416524453) (lf 1080980466318344264) (lf 12416524453) (lf 12416524453)) (node (lf 98531217785703672605851654) (lf 8707529813608332689422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1941613)) (node (node (lf 954862087519248530) (lf 3473785) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35737416622125) (lf 1112511163147206668) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 6493974571253223391252) (lf 14698586323) (lf 14698586323)) (lf 1153054011731837104)) (node (node (lf 121506840682651) (lf 810733699665920028) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362543145) (lf 1112492473865175088) (lf 4362543145) (lf 4362543145)) (node (lf 16846119067) (lf 7305757417884556427296) (lf 16846119067) (lf 16846119067)) (lf 68727329366077)) (node (node (lf 106113677910169) (lf 8265105209906579554348) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905971869) (lf 8707529812508821061644) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510223393) (lf 8781650074967428808752) (lf 6510223393) (lf 6510223393)) (lf 9482761497348356702400))) (node (node (node (lf 1171471) (lf 3211601) (lf 1171471) (lf 1171471)) (node (lf 1417261) (lf 1144050653250650184) (lf 1417261) (lf 1417261)) (node (lf 876635) (lf 720654011073822734) (lf 876635) (lf 876635)) (lf 139104396091565)) (node (node (lf 88520954929301) (lf 1026906483658874908) (lf 88520954929301) (lf 88520954929301)) (node (lf 864788446912544936) (lf 806241099852414990) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1098999269653364884) (lf 9445579723841686962196) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9224480056518695862450)) (node (node (lf 121508719730829) (lf 9371909845535072895004) (lf 121508719730829) (lf 121508719730829)) (node (lf 94905178124558541550665754) (lf 103359462211635) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 1071944679627030560) (lf 123709890977949) (lf 123709890977949)) (lf 2089087)) (node (node (lf 1351843) (lf 1144009971320029230) (lf 1351843) (lf 1351843)) (node (lf 12953575611) (lf 9445453618654073847820) (lf 12953575611) (lf 12953575611)) (node (lf 1603345246266892386) (lf 8191345264005464424508) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3260687)))) (node (node (node (node (lf 548871) (lf 3195173) (lf 548871) (lf 548871)) (node (lf 1026915284316102818) (lf 9298239976024551850036) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691421873) (lf 8707709956493916209164) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143297191) (lf 1062970465587003472) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436219425) (lf 3318163) (lf 5436219425) (lf 5436219425)) (node (lf 15906218125) (lf 9298276037806919712880) (lf 15906218125) (lf 15906218125)) (node (lf 14832738445) (lf 8781442890692871716878) (lf 14832738445) (lf 14832738445)) (lf 140203773485231)) (node (node (lf 981886983818403986) (lf 8855211858086892765208) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916265447573) (lf 806241100255068180) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510256201) (lf 8117360110635189665818) (lf 6510256201) (lf 6510256201)) (lf 974951)) (node (node (lf 122606352326807) (lf 8855401012569777553438) (lf 122606352326807) (lf 122606352326807)) (node (lf 33539064438813) (lf 129754385449040) (lf 33539064438813) (lf 33539064438813)) (node (lf 105785658228184424664121374) (lf 8707755005684329529380) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023808577))) (node (node (node (lf 4765048839) (lf 3359035) (lf 4765048839) (lf 4765048839)) (node (lf 26940786663461) (lf 9298122889031309770816) (lf 26940786663461) (lf 26940786663461)) (node (lf 581699) (lf 9445723834631716569100) (lf 581699) (lf 581699)) (lf 136355549839528)) (node (node (lf 83417800140907063963435012) (lf 3309935) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015240155279) (lf 1112485874379390988) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040845519) (lf 999877188910710798) (lf 16040845519) (lf 16040845519)) (lf 70926084186193)) (node (node (lf 33537319477261) (lf 8264852999531353325596) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564851) (lf 87966299349024) (lf 1564851) (lf 1564851)) (node (lf 8255152219) (lf 6493992592248802672672) (lf 8255152219) (lf 8255152219)) (lf 16980599003)) (node (node (lf 1318945) (lf 7084387488397454164012) (lf 1318945) (lf 1318945)) (node (lf 106115557187741) (lf 639588118269378572) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690051105) (lf 8707755012281399296048) (lf 53332690051105) (lf 53332690051105)) (lf 141304224751841))) (node (node (node (lf 106507) (lf 3162439) (lf 106507) (lf 106507)) (node (lf 12416589993) (lf 1117010363385823304) (lf 12416589993) (lf 12416589993)) (node (lf 126457663250566) (lf 6493947546356924235790) (lf 126457663250566) (lf 126457663250566)) (lf 68726792478821)) (node (node (lf 10671562903) (lf 3391869) (lf 10671562903) (lf 10671562903)) (node (lf 4362477613) (lf 1071955127001006092) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 8707583860102396117012) (lf 1744981) (lf 1744981)) (lf 2056437)) (node (node (lf 103914386186381) (lf 7896071240443822080028) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416622761) (lf 990890336124108848) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057749) (lf 8707709967489032486944) (lf 68725987057749) (lf 68725987057749)) (lf 114852675792886373586534460)) (node (node (lf 123708011454621) (lf 9298167914032467279916) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401697948) (lf 6936669403027247153164) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345474209) (lf 9445804919216218685488) (lf 141302345474209) (lf 141302345474209)) (lf 3260675))) (node (node (node (lf 96217938911367) (lf 3342673) (lf 96217938911367) (lf 96217938911367)) (node (lf 33538393350157) (lf 9150666041026793046100) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925325) (lf 8781370833098833657870) (lf 1925325) (lf 1925325)) (lf 9298226494919463764140)) (node (node (lf 101715631349909) (lf 1080958476085649452) (lf 101715631349909) (lf 101715631349909)) (node (lf 434227) (lf 891811142040076302) (lf 434227) (lf 434227)) (node (lf 5839052823) (lf 8781541973183208931348) (lf 5839052823) (lf 5839052823)) (lf 8389566565)) (node (node (lf 8117414155484147122316) (lf 9150666010240467468316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 138001528627387) (lf 999902483382517820) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103322218653) (lf 8781641058972081029152) (lf 139103322218653) (lf 139103322218653)) (lf 141304358985967)) (node (node (lf 1859747) (lf 8855446057362144362542) (lf 1859747) (lf 1859747)) (node (lf 12819325087) (lf 738667310071709708) (lf 12819325087) (lf 12819325087)) (node (lf 15369789605) (lf 8781650081564498575420) (lf 15369789605) (lf 15369789605)) (lf 3195157)))) (node (node (node (node (lf 548899) (lf 3424553) (lf 548899) (lf 548899)) (node (lf 3154452519) (lf 8855401027962940342330) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171377) (lf 8117459182130410602508) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023721) (lf 1071978764487606352) (lf 15504023721) (lf 15504023721))) (node (node (lf 1812111379) (lf 3457381) (lf 1812111379) (lf 1812111379)) (node (lf 130304812884133) (lf 639588116323221516) (lf 130304812884133) (lf 130304812884133)) (node (lf 6376005711) (lf 8117414147233648443406) (lf 6376005711) (lf 6376005711)) (lf 9372026984762366017710)) (node (node (lf 18143888236557) (lf 1008889885857742872) (lf 18143888236557) (lf 18143888236557)) (node (lf 9002857885867424759972) (lf 990890334245060628) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704851481) (lf 9445525683944693301274) (lf 5704851481) (lf 5704851481)) (lf 2023655)) (node (node (lf 87421577519247) (lf 7896071247040891846696) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221977629) (lf 135805658841168) (lf 35738221977629) (lf 35738221977629)) (node (lf 122610245099679) (lf 1071946878650286116) (lf 122610245099679) (lf 122610245099679)) (lf 70926889590897))) (node (node (node (lf 1630343) (lf 3522875) (lf 1630343) (lf 1630343)) (node (lf 11342766245) (lf 9371954901322555981888) (lf 11342766245) (lf 11342766245)) (node (lf 1867980) (lf 9445795892225754628108) (lf 1867980) (lf 1867980)) (lf 8255283307)) (node (node (lf 83418980840616371656237060) (lf 3359091) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16040452263) (lf 1112497969007476748) (lf 16040452263) (lf 16040452263)) (node (lf 6510223439) (lf 8191345238716696985614) (lf 6510223439) (lf 6510223439)) (lf 13577380161132323012656)) (node (node (lf 51129237020685) (lf 6641602571436743295004) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564823) (lf 1071944679626792992) (lf 1564823) (lf 1564823)) (node (lf 14967087323) (lf 6936768493214165762080) (lf 14967087323) (lf 14967087323)) (lf 16846119099)) (node (node (lf 6509830175) (lf 9298023798844391161900) (lf 6509830175) (lf 6509830175)) (node (lf 103916399599773) (lf 8781289767206029213708) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332689952801) (lf 1062946276331094064) (lf 53332689952801) (lf 53332689952801)) (lf 141303956250817))) (node (node (node (lf 3020136461) (lf 3342663) (lf 3020136461) (lf 3020136461)) (node (lf 12550791341) (lf 1117015860944044104) (lf 12550791341) (lf 12550791341)) (node (lf 647245) (lf 8117261024846317568014) (lf 647245) (lf 647245)) (lf 68727060930605)) (node (node (lf 14429642899) (lf 3383707) (lf 14429642899) (lf 14429642899)) (node (lf 7583834161) (lf 806225706689396750) (lf 7583834161) (lf 7583834161)) (node (lf 6241820693) (lf 792714903646765076) (lf 6241820693) (lf 6241820693)) (lf 2056439)) (node (node (lf 103914654638229) (lf 9298023790048298139676) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526425) (lf 1112518862144634928) (lf 12953526425) (lf 12953526425)) (node (lf 68725718556701) (lf 8117459193125526880288) (lf 68725718556701) (lf 68725718556701)) (lf 141304224522429)) (node (node (lf 8265006124671624773784) (lf 9372062976718496792620) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592315) (lf 6493974566855176880140) (lf 4362592315) (lf 4362592315)) (node (lf 140752589652128) (lf 8707755018878469062716) (lf 140752589652128) (lf 140752589652128)) (lf 3178765))) (node (node (node (lf 113261375774854) (lf 3227993) (lf 113261375774854) (lf 113261375774854)) (node (lf 59927477723173) (lf 9298167937122211463254) (lf 59927477723173) (lf 59927477723173)) (node (lf 128657491869900) (lf 7305649321597894688782) (lf 128657491869900) (lf 128657491869900)) (lf 69826572574827)) (node (node (lf 1269787) (lf 1080969471201927232) (lf 1269787) (lf 1269787)) (node (lf 1482931) (lf 78073312182286) (lf 1482931) (lf 1482931)) (node (lf 1108007568553951430) (lf 1071938082557263892) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980582645)) (node (node (lf 52229017165851) (lf 9372062967922403770396) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819325083) (lf 1153057306910392380) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976811344028) (lf 6936768495413189017636) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304358887615)) (node (node (lf 29140078370853) (lf 8855274923874838855732) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325151) (lf 6936768482219049484300) (lf 17114325151) (lf 17114325151)) (node (lf 15906676901) (lf 1062958370958999622) (lf 15906676901) (lf 15906676901)) (lf 3326229))))) (node (node (node (node (node (lf 90117) (lf 3293467) (lf 90117) (lf 90117)) (node (lf 88255274414894044227608610) (lf 1080962874132201524) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 70922862567457) (lf 8707655913298387664908) (lf 70922862567457) (lf 70922862567457)) (node (lf 13208400242012121219110) (lf 8781641079862801956934) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5435940877) (lf 3277149) (lf 5435940877) (lf 5435940877)) (node (lf 12685025453) (lf 8855473106447699329120) (lf 12685025453) (lf 12685025453)) (node (lf 7315628109) (lf 8781388847497343172622) (lf 7315628109) (lf 7315628109)) (lf 110620845065368920025317422)) (node (node (lf 85232590957988797898440714) (lf 139646433034307) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 31339638464533) (lf 1112518859862933518) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120885333) (lf 8191075029336124031002) (lf 8120885333) (lf 8120885333)) (lf 16980549845)) (node (node (lf 52231030431759) (lf 7896017198347805163550) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738222026805) (lf 1062958375723958342) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690034775) (lf 8707655926492527198244) (lf 53332690034775) (lf 53332690034775)) (lf 9445881518900173848766))) (node (node (node (lf 10872832134) (lf 3391797) (lf 10872832134) (lf 10872832134)) (node (lf 11342766243) (lf 1080969471201968192) (lf 11342766243) (lf 11342766243)) (node (lf 106115288670369) (lf 990868890010124300) (lf 106115288670369) (lf 106115288670369)) (node (lf 16711983273) (lf 9445732885811436437596) (lf 16711983273) (lf 16711983273))) (node (node (lf 10403111059) (lf 3244397) (lf 10403111059) (lf 10403111059)) (node (lf 61026184060943) (lf 806229005090111500) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302181903) (lf 891790796914212878) (lf 5302181903) (lf 5302181903)) (lf 1974385)) (node (node (lf 51129237069845) (lf 8265105198911463276568) (lf 51129237069845) (lf 51129237069845)) (node (lf 466983) (lf 806241100657721370) (lf 466983) (lf 466983)) (node (lf 8120770585) (lf 891797393983979546) (lf 8120770585) (lf 8120770585)) (lf 1153058410315284664)) (node (node (lf 122608365592719) (lf 7084360466799689891884) (lf 122608365592719) (lf 122608365592719)) (node (lf 33538661785629) (lf 5460875833932270125068) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161129118) (lf 8191201142220318539824) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926621089857))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13356032135) (lf 13356032135)) (node (lf 101716705222821) (lf 9298276011418640646208) (lf 101716705222821) (lf 101716705222821)) (node (lf 56630687948871) (lf 7305577264003856629774) (lf 56630687948871) (lf 56630687948871)) (lf 1958123)) (node (node (lf 810733705035423890) (lf 3408249) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 131404458745999) (lf 990890333708189708) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553901350691461298487368) (lf 8781713106670514438158) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 141303419363505)) (node (node (lf 88521223397525) (lf 8855220867485170778140) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362543157) (lf 1062947929356861476) (lf 4362543157) (lf 4362543157)) (node (lf 16846151899) (lf 8707655924293503942688) (lf 16846151899) (lf 16846151899)) (lf 70926889492541)) (node (node (lf 88521357631641) (lf 1135001672419442732) (lf 88521357631641) (lf 88521357631641)) (node (lf 139101174472877) (lf 6936642381429482881036) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332555735073) (lf 8781641067768174051376) (lf 53332555735073) (lf 53332555735073)) (lf 9482770506747171569856))) (node (node (node (lf 13691617421) (lf 3293515) (lf 13691617421) (lf 13691617421)) (node (lf 128655344124076) (lf 1117024657037197384) (lf 128655344124076) (lf 128655344124076)) (node (lf 876623) (lf 6493974567954688507918) (lf 876623) (lf 876623)) (lf 110016824881924623630434348)) (node (node (lf 1253401) (lf 711654507528044572) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 1112477078420455438) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832803989) (lf 846758099175309332) (lf 14832803989) (lf 14832803989)) (lf 1859795)) (node (node (lf 103914386137229) (lf 1144000075715379228) (lf 103914386137229) (lf 103914386137229)) (node (lf 1531963) (lf 1153018270221000752) (lf 1531963) (lf 1531963)) (node (lf 105181121517887267174711324) (lf 990879885126402080) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 9445872513899808129212)) (node (node (lf 2617548835) (lf 8855301942174068244526) (lf 2617548835) (lf 2617548835)) (node (lf 8523341883) (lf 8191075021639542636556) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 1062952873400860732) (lf 1876069) (lf 1876069)) (lf 3326221)))) (node (node (node (node (lf 90119) (lf 3178785) (lf 90119) (lf 90119)) (node (lf 99517413531813) (lf 8855401024664405458996) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268288176160) (lf 846753701128798220) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911015) (lf 8781713137456840015942) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288604685) (lf 3211615) (lf 3288604685) (lf 3288604685)) (node (lf 11611185293) (lf 9298276029010826690656) (lf 11611185293) (lf 11611185293)) (node (lf 1941709) (lf 8117360104038119899150) (lf 1941709) (lf 1941709)) (lf 140203907735787)) (node (node (lf 837756402579759250) (lf 7895909108658213191704) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 93091568025198314593337380) (lf 1153019920428040206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120885321) (lf 6936768489915630878746) (lf 8120885321) (lf 8120885321)) (lf 16443416757)) (node (node (lf 105014166282395) (lf 1008893184392626206) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504365) (lf 135804450734160) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418591) (lf 846766895268331556) (lf 69825364418591) (lf 69825364418591)) (lf 70927023841345))) (node (node (node (lf 1105927) (lf 3408183) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 8265105220901695832128) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545776) (lf 1152998479011381260) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 131956832239784)) (node (node (lf 29139004497941) (lf 3162479) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 806234502648332300) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 8781541969884674048014) (lf 14966972615) (lf 14966972615)) (lf 70926084202577)) (node (node (lf 18143888187405) (lf 9150593950447406153752) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515687) (lf 1071941381091909658) (lf 1515687) (lf 1515687)) (node (lf 1794139) (lf 1062934181703188506) (lf 1794139) (lf 1794139)) (lf 8523833403)) (node (node (lf 8191210140627843104910) (lf 8855247897879028072492) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 95509714816837451367415836) (lf 6493893502061884063756) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6510338141) (lf 891809488611885104) (lf 6510338141) (lf 6510338141)) (lf 141304359002305))) (node (node (node (lf 1376390) (lf 3506497) (lf 1376390) (lf 1376390)) (node (lf 12416524453) (lf 1144030862041055304) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821735768159698950) (lf 8781316789903305113614) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129722712165)) (node (node (lf 954862087519273109) (lf 3539321) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 35737416622121) (lf 1062947927746248716) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916691) (lf 7305631310497920057364) (lf 14295916691) (lf 14295916691)) (lf 1007733)) (node (node (lf 86322065875085) (lf 9297969746852769595420) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362543129) (lf 891811144321777712) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 846764696245076000) (lf 1810525) (lf 1810525)) (lf 68726792364093)) (node (node (lf 123705863954585) (lf 8855401020266358947884) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905906333) (lf 8781316788803793485836) (lf 139100905906333) (lf 139100905906333)) (node (lf 141302345490653) (lf 9445732861622180626480) (lf 141302345490653) (lf 141302345490653)) (lf 3162371))) (node (node (node (lf 5301854223) (lf 3244369) (lf 5301854223) (lf 5301854223)) (node (lf 33538393350181) (lf 1144052852273938504) (lf 33538393350181) (lf 33538393350181)) (node (lf 99740291233317385855844362) (lf 8117288046444081840142) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 139104127590573)) (node (node (lf 10268893333) (lf 1134992876326060043) (lf 10268893333) (lf 10268893333)) (node (lf 1080969475564880044) (lf 1112485874513608718) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1761367) (lf 891794095449096212) (lf 1761367) (lf 1761367)) (lf 8389599349)) (node (node (lf 8117288054694580748428) (lf 9150593952646429409308) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11585104751532957909018) (lf 103366106153020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053766869) (lf 1153009474127659040) (lf 139103053766869) (lf 139103053766869)) (lf 70927023726687)) (node (node (lf 15235063971) (lf 8855392014166615818286) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 6493992581253686394892) (lf 12953575599) (lf 12953575599)) (node (lf 13134604257418382426148) (lf 8707854098070271393852) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457297)))) (node (node (node (node (lf 155659) (lf 3227941) (lf 155659) (lf 155659)) (node (lf 1026919682362613922) (lf 8265006138411358617658) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 106115691421857) (lf 8781496932788888633356) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870067985174806694) (lf 1071977664975962192) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1225005489071439884) (lf 3342687) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 103915728511141) (lf 9372063014101892137072) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906480269) (lf 9445525677347623534606) (lf 15906480269) (lf 15906480269)) (lf 140203773452463)) (node (node (lf 981886983952621714) (lf 9297933715856727310360) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101716973625493) (lf 846775146168942612) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120967253) (lf 8191147086930162090010) (lf 8120967253) (lf 8120967253)) (lf 974935)) (node (node (lf 105014166282383) (lf 8855446048566051340318) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860077) (lf 135805524607056) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862871) (lf 990882084149657636) (lf 140202833862871) (lf 140202833862871)) (lf 70927023743073))) (node (node (node (lf 1171591) (lf 3391803) (lf 1171591) (lf 1171591)) (node (lf 31339370061861) (lf 8855446067257749012544) (lf 31339370061861) (lf 31339370061861)) (node (lf 680003) (lf 8707863078881247084556) (lf 680003) (lf 680003)) (lf 1925227)) (node (node (lf 83418980732527781374738436) (lf 3441009) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131404458762415) (lf 846775145632071692) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966972559) (lf 1062927584633421838) (lf 14966972559) (lf 14966972559)) (lf 70926084186161)) (node (node (lf 51129505521677) (lf 8855148809891132719132) (lf 51129505521677) (lf 51129505521677)) (node (lf 1466535) (lf 98417028759584) (lf 1466535) (lf 1466535)) (node (lf 6241869851) (lf 738678305187987488) (lf 6241869851) (lf 6241869851)) (lf 16980598971)) (node (node (lf 35736342749213) (lf 9297996777246626889772) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399665325) (lf 8117206980551277395980) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510338129) (lf 9445624775231123537968) (lf 6510338129) (lf 6510338129)) (lf 141304224751809))) (node (node (node (lf 122891) (lf 3211591) (lf 122891) (lf 122891)) (node (lf 1450153) (lf 1144031961552699464) (lf 1450153) (lf 1450153)) (node (lf 126458200121478) (lf 6936669404126758780942) (lf 126458200121478) (lf 126458200121478)) (lf 68727060930661)) (node (node (lf 10268893319) (lf 3416479) (lf 10268893319) (lf 10268893319)) (node (lf 62126769446957) (lf 1112519959240359948) (lf 62126769446957) (lf 62126769446957)) (node (lf 6241820755) (lf 738671708118220820) (lf 6241820755) (lf 6241820755)) (lf 2007267)) (node (node (lf 121506572230797) (lf 8486367050803601473564) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416622745) (lf 999897535378866224) (lf 12416622745) (lf 12416622745)) (node (lf 53332555767837) (lf 8781496943784004911136) (lf 53332555767837) (lf 53332555767837)) (lf 141304224768221)) (node (node (lf 123708011454617) (lf 9150666019036560490540) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808194401632412) (lf 7305604284502109274124) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140752589668572) (lf 891816085681651772) (lf 140752589668572) (lf 140752589668572)) (lf 3326211))) (node (node (node (lf 113811198828687) (lf 3162451) (lf 113811198828687) (lf 113811198828687)) (node (lf 59927477755949) (lf 8412724221582542372950) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794255) (lf 9445453619753585475598) (lf 1794255) (lf 1794255)) (lf 9298240007367613317292)) (node (node (lf 12416393365) (lf 1135001672419401772) (lf 12416393365) (lf 12416393365)) (node (lf 483379) (lf 1112497969141694478) (lf 483379) (lf 483379)) (node (lf 52232641470535) (lf 990873288056635412) (lf 52232641470535) (lf 52232641470535)) (lf 8389566549)) (node (node (lf 8117414157133615890572) (lf 9298239962830412316700) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107355) (lf 1062952878165819452) (lf 12685107355) (lf 12685107355)) (node (lf 139103053717661) (lf 8707863089876363362336) (lf 139103053717661) (lf 139103053717661)) (lf 141304358985951)) (node (node (lf 1351717) (lf 9150666020136072118318) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 8117306059743079727116) (lf 17114325179) (lf 17114325179)) (node (lf 1941733) (lf 8781713131959281877052) (lf 1941733) (lf 1941733)) (lf 3227925)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912548903) (lf 9298167921729048674362) (lf 6912548903) (lf 6912548903)) (node (lf 106115557171361) (lf 8191246158425383026700) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175128745) (lf 1153043558988234832) (lf 16175128745) (lf 16175128745))) (node (node (lf 5570256915) (lf 3359079) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488437388) (lf 806222408020246540) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449747535) (lf 8191201123528620867598) (lf 7449747535) (lf 7449747535)) (lf 8855513644349823500462)) (node (node (lf 33537319477275) (lf 1080947480969412632) (lf 33537319477275) (lf 33537319477275)) (node (lf 9002857885867424759956) (lf 1071938082557026324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120868889) (lf 846761397710192666) (lf 8120868889) (lf 8120868889)) (lf 2023639)) (node (node (lf 105014032031887) (lf 1008898681950765096) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311925) (lf 140749501890640) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699612319) (lf 1153011673150914596) (lf 140202699612319) (lf 140202699612319)) (lf 70926889590849))) (node (node (node (lf 10134610055) (lf 3277117) (lf 10134610055) (lf 10134610055)) (node (lf 11342766245) (lf 9298194946625347829824) (lf 11342766245) (lf 11342766245)) (node (lf 1867988) (lf 5903624714399380570126) (lf 1867988) (lf 1867988)) (lf 15906726115)) (node (node (lf 99516339658901) (lf 3391859) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226767) (lf 76971183071244) (lf 12819226767) (lf 12819226767)) (node (lf 7583965263) (lf 8707854072781503954958) (lf 7583965263) (lf 7583965263)) (lf 13577380161132188794928)) (node (node (lf 51131384569877) (lf 6862963500321660567580) (lf 51131384569877) (lf 51131384569877)) (node (lf 1368215) (lf 806241101328810020) (lf 1368215) (lf 1368215)) (node (lf 14832853203) (lf 7305703374689027883040) (lf 14832853203) (lf 14832853203)) (lf 9372081034554964132026)) (node (node (lf 53330676293663) (lf 9371810775139363586092) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021037) (lf 9445372553860781031436) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321745) (lf 1071953475720052784) (lf 6510321745) (lf 6510321745)) (lf 141303956119745))) (node (node (node (lf 81000834017453136196747268) (lf 3162443) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15772016813) (lf 1135030259721961544) (lf 15772016813) (lf 15772016813)) (node (lf 630851) (lf 8191048001141289992206) (lf 630851) (lf 630851)) (lf 68726792429613)) (node (node (lf 10671546503) (lf 3408255) (lf 10671546503) (lf 10671546503)) (node (lf 91882494649641645491191848) (lf 1112470481350590478) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14832804051) (lf 8191147083631627206676) (lf 14832804051) (lf 14832804051)) (lf 2023651)) (node (node (lf 121506840682645) (lf 963856087936204828) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711688377) (lf 1071953475719815216) (lf 16711688377) (lf 16711688377)) (node (lf 105181121531399715726983244) (lf 8191246169420499304480) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 139104664527037)) (node (node (lf 1008911880453079196) (lf 9372080991117006307372) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592303) (lf 6936696424625011425292) (lf 4362592303) (lf 4362592303)) (node (lf 6913040483) (lf 8781541995173441486908) (lf 6913040483) (lf 6913040483)) (lf 3195149))) (node (node (node (lf 113261375897743) (lf 3277145) (lf 113261375897743) (lf 113261375897743)) (node (lf 59926403915789) (lf 8855464093750886432854) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 738668409583337486) (lf 1679437) (lf 1679437)) (lf 69826572574823)) (node (node (lf 32437673631771) (lf 117653516124171) (lf 32437673631771) (lf 32437673631771)) (node (lf 1532083) (lf 135799216144398) (lf 1532083) (lf 1532083)) (node (lf 1108007568553951382) (lf 1153002877057892372) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16712114405)) (node (node (lf 52229017165839) (lf 9372080982320913285148) (lf 52229017165839) (lf 52229017165839)) (node (lf 16845889723) (lf 108863664291910) (lf 16845889723) (lf 16845889723)) (node (lf 9298167940976811278492) (lf 7305703376888051138596) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304358756543)) (node (node (lf 55528894308389) (lf 7896071253637961613364) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581121) (lf 7305703363693911605260) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 1071965570347958342) (lf 16443547813) (lf 16443547813)) (lf 3162395))))) (node (node (node (node (node (lf 155653) (lf 3326235) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 1135006070465953844) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96716463925156082222497824) (lf 8781442889593360089100) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13208400238163494748198) (lf 9445723866517553774662) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 3288604687) (lf 3293533) (lf 3288604687) (lf 3288604687)) (node (lf 11879686285) (lf 9150666047623862812768) (lf 11879686285) (lf 11879686285)) (node (lf 6241755149) (lf 6936768483318561112078) (lf 6241755149) (lf 6241755149)) (lf 110621361578709332567638062)) (node (node (lf 102815008792731) (lf 1008923970718318603) (lf 102815008792731) (lf 102815008792731)) (node (lf 64325255864357) (lf 1071934784022142990) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510272585) (lf 8707583863400931000346) (lf 6510272585) (lf 6510272585)) (lf 16980549813)) (node (node (lf 86441664369572614550765582) (lf 7084387480700872769566) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738222026797) (lf 1112518863621029958) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690034719) (lf 8781442902787499622436) (lf 53332690034719) (lf 53332690034719)) (lf 2105473))) (node (node (node (lf 1409392645) (lf 3424565) (lf 1409392645) (lf 1409392645)) (node (lf 11745435815) (lf 1116998268757803072) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695649) (lf 999876089399083020) (lf 141300197695649) (lf 141300197695649)) (lf 16712081577)) (node (node (lf 14161240211) (lf 3260781) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 1112473779751305228) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 8117459183229922230286) (lf 7449862223) (lf 7449862223)) (lf 70926084202605)) (node (node (lf 33537051025421) (lf 8855401009271242670104) (lf 33537051025421) (lf 33537051025421)) (node (lf 93696104730989123072213014) (lf 1112485875318915098) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12691900407449786155080) (lf 8191246166121964421146) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 2056315)) (node (node (lf 7010483411371519295630) (lf 810742495758942252) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570810909) (lf 5682236762817187397644) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918370892693662) (lf 8707709976285125509168) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926620958785))) (node (node (node (lf 11342651527) (lf 3408193) (lf 11342651527) (lf 11342651527)) (node (lf 11879653541) (lf 9372062987713613070400) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821735768226848834) (lf 666610815545278478) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1925347)) (node (node (lf 954848893111279762) (lf 3424633) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8781505959783715618958) (lf 1112510063635562508) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102157552558725185994768402) (lf 9445795893325266255886) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16175177905)) (node (node (lf 88521223397517) (lf 6862999529118679597084) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825639449) (lf 1071946878650048548) (lf 3825639449) (lf 3825639449)) (node (lf 14967070875) (lf 8781442900588476366880) (lf 14967070875) (lf 14967070875)) (lf 70926889361469)) (node (node (lf 106113677910173) (lf 1144008871808401452) (lf 106113677910173) (lf 106113677910173)) (node (lf 103915996946589) (lf 7305577262904345001996) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010313249) (lf 9445723854422925869104) (lf 70925010313249) (lf 70925010313249)) (lf 9482770506746634698944))) (node (node (node (lf 112161730035853) (lf 3342667) (lf 112161730035853) (lf 112161730035853)) (node (lf 128655344107682) (lf 1135039055815114824) (lf 128655344107682) (lf 128655344107682)) (node (lf 647179) (lf 6936696425724523053070) (lf 647179) (lf 647179)) (lf 110016824868412175078228012)) (node (node (lf 1677910037) (lf 864776894858919964) (lf 1677910037) (lf 1677910037)) (node (lf 106114751766697) (lf 806234502782550030) (lf 106114751766697) (lf 106114751766697)) (node (lf 134705007206549) (lf 8191201126827155750932) (lf 134705007206549) (lf 134705007206549)) (lf 1859763)) (node (node (lf 121506572181645) (lf 8265105201110486532124) (lf 121506572181645) (lf 121506572181645)) (node (lf 11584834534455804051482) (lf 1153057306105086000) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 105181121531399715324264476) (lf 999887084515360800) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 9335178535360133824700)) (node (node (lf 6644080675) (lf 9298023799943902789678) (lf 6644080675) (lf 6644080675)) (node (lf 4228243487) (lf 8707583855704349605900) (lf 4228243487) (lf 4228243487)) (node (lf 59930162520101) (lf 1071960072789819452) (lf 59930162520101) (lf 59930162520101)) (lf 3162383)))) (node (node (node (node (lf 155655) (lf 3211553) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 9298122882434240004148) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268019740704) (lf 8117414146134136815628) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15503777959) (lf 9445795924111591833670) (lf 15503777959) (lf 15503777959))) (node (node (lf 5436088333) (lf 3244383) (lf 5436088333) (lf 5436088333)) (node (lf 15906218149) (lf 9372063005305799114848) (lf 15906218149) (lf 15906218149)) (node (lf 1679501) (lf 8191147080333092323342) (lf 1679501) (lf 1679501)) (lf 132507192090799)) (node (node (lf 981871590655615122) (lf 8855139800492854706200) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93091568025198314593337364) (lf 1153057303823384590) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839069209) (lf 7305703371390492999706) (lf 5839069209) (lf 5839069209)) (lf 991351)) (node (node (lf 122606352326811) (lf 1144001175227007006) (lf 122606352326811) (lf 122606352326811)) (node (lf 33539064504349) (lf 122057803939920) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424664186958) (lf 8707709969688055742500) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023808625))) (node (node (node (lf 4764852231) (lf 3424567) (lf 4764852231) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 8855401031261475225664) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595480224) (lf 8707854071681992327180) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 136354878750888)) (node (node (lf 46732801155093) (lf 3211631) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524477583) (lf 1112479277309526028) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714439) (lf 9445624756539425865742) (lf 16040714439) (lf 16040714439)) (lf 70926084202545)) (node (node (lf 33537319477269) (lf 9150666008041444212760) (lf 33537319477269) (lf 33537319477269)) (node (lf 1515671) (lf 806241101060374560) (lf 1515671) (lf 1515671)) (node (lf 6376104027) (lf 1071941381092147226) (lf 6376104027) (lf 6376104027)) (lf 17114833147)) (node (node (lf 8191210140627843072142) (lf 9150395803058917769260) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95509714830349899516968988) (lf 6936615359831718608908) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690051153) (lf 8117459201921619902512) (lf 53332690051153) (lf 53332690051153)) (lf 141304358969569))) (node (node (node (lf 11275534470) (lf 3522881) (lf 11275534470) (lf 11275534470)) (node (lf 1384613) (lf 1008923970718318664) (lf 1384613) (lf 1384613)) (node (lf 126458200178887) (lf 9445399576558056931342) (lf 126458200178887) (lf 126458200178887)) (lf 68727060930667)) (node (node (lf 2080579607) (lf 3187075) (lf 2080579607) (lf 2080579607)) (node (lf 4362477615) (lf 1112518859728715788) (lf 4362477615) (lf 4362477615)) (node (lf 14698602707) (lf 720657309608706068) (lf 14698602707) (lf 14698602707)) (lf 111830139851395718072385586)) (node (node (lf 103914386186389) (lf 7084387479601361141788) (lf 103914386186389) (lf 103914386186389)) (node (lf 8120705081) (lf 98418102501424) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057755) (lf 8117414157129253093408) (lf 68725987057755) (lf 68725987057755)) (lf 114852675792889672658419772)) (node (node (lf 106113677893785) (lf 8412724198492798189612) (lf 106113677893785) (lf 106113677893785)) (node (lf 7084401006900703232156) (lf 5903651734897633214476) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123710025212065) (lf 8781713125362212110384) (lf 123710025212065) (lf 123710025212065)) (lf 3195139))) (node (node (node (lf 5301985295) (lf 3260753) (lf 5301985295) (lf 5301985295)) (node (lf 26941055082509) (lf 8855401042256591503444) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695949) (lf 8191075022739054264334) (lf 1695949) (lf 1695949)) (lf 9298240007368016167084)) (node (node (lf 10805780631) (lf 1134992876326379548) (lf 10805780631) (lf 10805780631)) (node (lf 1080969475564880040) (lf 846775145766289422) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 5839151175) (lf 8191246162823429537812) (lf 5839151175) (lf 5839151175)) (lf 8121131109)) (node (node (lf 8117414157133615939732) (lf 9298167905236374257692) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819341499) (lf 103362079621180) (lf 12819341499) (lf 12819341499)) (node (lf 139103322218709) (lf 8191345248612301635616) (lf 139103322218709) (lf 139103322218709)) (lf 115457138711704186634747966)) (node (node (lf 1368227) (lf 8855401021365870575662) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 6936714439023520940044) (lf 12953575583) (lf 12953575583)) (node (lf 1603345245797105700) (lf 9445723861019995635772) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3490065)))) (node (node (node (node (lf 286739) (lf 3260709) (lf 286739) (lf 286739)) (node (lf 1026919682631049378) (lf 9298023806540972556346) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115691323553) (lf 9445579719443640451084) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175128805) (lf 1153042459476590672) (lf 16175128805) (lf 16175128805))) (node (node (lf 1225023081257484300) (lf 3514795) (lf 1225023081257484300) (lf 1225023081257484300)) (node (lf 103915728511117) (lf 9372081028500401651824) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 7305757407988951777294) (lf 1695823) (lf 1695823)) (lf 131407143362735)) (node (node (lf 1286173) (lf 7084360455804573614104) (lf 1286173) (lf 1286173)) (node (lf 103915996881045) (lf 98416223453204) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510256153) (lf 8707655920994969059354) (lf 6510256153) (lf 6510256153)) (lf 2040055)) (node (node (lf 122606352326799) (lf 9298167906335885885470) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570860061) (lf 130849266335795) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025162911) (lf 999889283538616356) (lf 123710025162911) (lf 123710025162911)) (lf 70927023743041))) (node (node (node (lf 1237127) (lf 3440955) (lf 1237127) (lf 1237127)) (node (lf 10920724719606218145828) (lf 9150593972437638709312) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 811075) (lf 9445732841830971326476) (lf 811075) (lf 811075)) (lf 7449976939)) (node (node (lf 83418980840616371656237074) (lf 3457393) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 131403519221903) (lf 1112492471449255948) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714383) (lf 1071934784022380558) (lf 16040714383) (lf 16040714383)) (lf 62129722499121)) (node (node (lf 51131384602653) (lf 7084306414808068325404) (lf 51131384602653) (lf 51131384602653)) (node (lf 1466519) (lf 87968916832288) (lf 1466519) (lf 1466519)) (node (lf 6376087579) (lf 8117306070738196004896) (lf 6376087579) (lf 6376087579)) (lf 17114816699)) (node (node (lf 2214846489) (lf 8855301941074556616748) (lf 2214846489) (lf 2214846489)) (node (lf 103916399665309) (lf 8190993956846249820172) (lf 103916399665309) (lf 103916399665309)) (node (lf 8657838175) (lf 990888681219424304) (lf 8657838175) (lf 8657838175)) (lf 141304224686305))) (node (node (node (lf 221195) (lf 3227975) (lf 221195) (lf 221195)) (node (lf 1515689) (lf 1035951066443415624) (lf 1515689) (lf 1515689)) (node (lf 1035945575865442438) (lf 7305604285601620901902) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 62129722662989)) (node (node (lf 14429659287) (lf 3539325) (lf 14429659287) (lf 14429659287)) (node (lf 4362477609) (lf 1153019920293822476) (lf 4362477609) (lf 4362477609)) (node (lf 51132995624981) (lf 6936768486617095995412) (lf 51132995624981) (lf 51132995624981)) (lf 2007251)) (node (node (lf 121508719730843) (lf 8855301932278463594524) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622837) (lf 1112511165563125808) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057741) (lf 9445579730438756728864) (lf 68725987057741) (lf 68725987057741)) (lf 139105067049149)) (node (node (lf 864779649745649816) (lf 9298239971626505338924) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808193998979228) (lf 693631313797922828) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123709958095008) (lf 8117459208518689669180) (lf 123709958095008) (lf 123709958095008)) (lf 3547567))) (node (node (node (lf 95668115988614) (lf 3227987) (lf 95668115988614) (lf 95668115988614)) (node (lf 59926672416781) (lf 8855446079352376918102) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925327) (lf 6493992582353198022670) (lf 1925327) (lf 1925327)) (lf 1957999)) (node (node (lf 12416458905) (lf 1080959575597277230) (lf 12416458905) (lf 12416458905)) (node (lf 417827) (lf 78070694699022) (lf 417827) (lf 417827)) (node (lf 122609976631495) (lf 999880487445594132) (lf 122609976631495) (lf 122609976631495)) (lf 8389566517)) (node (node (lf 1302559) (lf 9372026939125384740892) (lf 1302559) (lf 1302559)) (node (lf 16845873339) (lf 1071960072789655603) (lf 16845873339) (lf 16845873339)) (node (lf 9298167940976811344076) (lf 8781650066171335786528) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304358985919)) (node (node (lf 29139809902627) (lf 7084387492795500675124) (lf 29139809902627) (lf 29139809902627)) (node (lf 12819226783) (lf 8707601870102859120652) (lf 12819226783) (lf 12819226783)) (node (lf 2007269) (lf 990900775847329862) (lf 2007269) (lf 2007269)) (lf 3277077)))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 6912532515) (lf 9298239979323086733370) (lf 6912532515) (lf 6912532515)) (node (lf 106115557105825) (lf 8707754992490189996044) (lf 106115557105825) (lf 106115557105825)) (node (lf 16711999657) (lf 1071986461069115472) (lf 16711999657) (lf 16711999657))) (node (node (lf 10134659219) (lf 3424615) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 1112467182681440268) (lf 1433647) (lf 1433647)) (node (lf 5436465167) (lf 8707709957593427836942) (lf 5436465167) (lf 5436465167)) (lf 9372026984762365821102)) (node (node (lf 51129505521691) (lf 1116976278525247512) (lf 51129505521691) (lf 51129505521691)) (node (lf 9002839869819446395028) (lf 1071955127537877012) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120967241) (lf 8191201130125690634266) (lf 8120967241) (lf 8120967241)) (lf 2039929)) (node (node (lf 122606218076303) (lf 1080956277062434856) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221912093) (lf 140754065293392) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161194702) (lf 7305757426680649449520) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889525313))) (node (node (node (lf 11208351879) (lf 3309885) (lf 11208351879) (lf 11208351879)) (node (lf 11879653543) (lf 9150666030031676768320) (lf 11879653543) (lf 11879653543)) (node (lf 15302557900) (lf 6051198666989325418510) (lf 15302557900) (lf 15302557900)) (lf 1941739)) (node (node (lf 117108525703317) (lf 3424627) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040583343) (lf 98415686582284) (lf 16040583343) (lf 16040583343)) (node (lf 6510223433) (lf 8781641049076476379150) (lf 6510223433) (lf 6510223433)) (lf 16175194349)) (node (node (lf 51131384569869) (lf 7084324429206577840156) (lf 51131384569869) (lf 51131384569869)) (node (lf 2023575) (lf 846775147242684452) (lf 2023575) (lf 2023575)) (node (lf 16846135515) (lf 792721500716531744) (lf 16846135515) (lf 16846135515)) (lf 2072701)) (node (node (lf 6509830169) (lf 963864884029227052) (lf 6509830169) (lf 6509830169)) (node (lf 139100906021021) (lf 5903624713299868942348) (lf 139100906021021) (lf 139100906021021)) (node (lf 8657838173) (lf 1153018270220681264) (lf 8657838173) (lf 8657838173)) (lf 141303419248833))) (node (node (node (lf 112711552966797) (lf 3195211) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550774947) (lf 1144037459110920264) (lf 12550774947) (lf 12550774947)) (node (lf 745549) (lf 8707556835206096961550) (lf 745549) (lf 745549)) (lf 110016824881924623630630988)) (node (node (lf 14429708439) (lf 3441023) (lf 14429708439) (lf 14429708439)) (node (lf 97318524526761) (lf 806229005224329230) (lf 97318524526761) (lf 97318524526761)) (node (lf 121510330785941) (lf 8707655917696434176020) (lf 121510330785941) (lf 121510330785941)) (lf 2023635)) (node (node (lf 103914654638221) (lf 1008892084880998428) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416524441) (lf 1071955129416925232) (lf 12416524441) (lf 12416524441)) (node (lf 105180088500219139439820828) (lf 8707755003485306273824) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 139104664395965)) (node (node (lf 1008911880453079192) (lf 810743595270570030) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362592287) (lf 7305631306099873546252) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 9445624781828193304636) (lf 15504023779) (lf 15504023779)) (lf 3244301))) (node (node (node (lf 927837191354310790) (lf 3178845) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 59927477723149) (lf 9150666042126304673878) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241787981) (lf 8117306060842591354894) (lf 6241787981) (lf 6241787981)) (lf 62129856897071)) (node (node (lf 85231410240267290920763402) (lf 123151745351691) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466531) (lf 990890333842407438) (lf 1466531) (lf 1466531)) (node (lf 1108003719927611542) (lf 6493974574551758274586) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16712114389)) (node (node (lf 17044242358287) (lf 8855211861385427648542) (lf 17044242358287) (lf 17044242358287)) (node (lf 16845856923) (lf 135802974240838) (lf 16845856923) (lf 16845856923)) (node (lf 9298154428528259072156) (lf 792723699739787300) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 140204578824415)) (node (node (lf 55528894341157) (lf 8265006135112823734324) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862583857) (lf 792710505600253964) (lf 70922862583857) (lf 70922862583857)) (node (lf 1892455) (lf 1153030364848586822) (lf 1892455) (lf 1892455)) (lf 3195163))))) (node (node (node (node (node (lf 286725) (lf 3391773) (lf 286725) (lf 286725)) (node (lf 88255274414894044026257412) (lf 1144013269854912564) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268288241712) (lf 9445525676248111906828) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040911075) (lf 8707863110767084290118) (lf 16040911075) (lf 16040911075))) (node (node (lf 5436088335) (lf 3342685) (lf 5436088335) (lf 5436088335)) (node (lf 15906250925) (lf 9298240000213807661152) (lf 15906250925) (lf 15906250925)) (node (lf 7315496973) (lf 7305703364793423233038) (lf 7315496973) (lf 7315496973)) (lf 110621361574202983892762670)) (node (node (lf 102815008776339) (lf 1080987063388209163) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661720085) (lf 1071955127135223822) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120967255) (lf 8781370839695903424538) (lf 8120967255) (lf 8120967255)) (lf 16443547861)) (node (node (lf 88521357615255) (lf 9298023791147809767454) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026781) (lf 1071965574978715718) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690001951) (lf 9445525689442251440164) (lf 53332690001951) (lf 53332690001951)) (lf 70927023841401))) (node (node (node (lf 2483134469) (lf 3473717) (lf 2483134469) (lf 2483134469)) (node (lf 11342766215) (lf 1144019866924679232) (lf 11342766215) (lf 11342766215)) (node (lf 141300197630113) (lf 1062926485121794060) (lf 141300197630113) (lf 141300197630113)) (lf 136355549855972)) (node (node (lf 7748434236364146507923) (lf 3309933) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 806232303625043980) (lf 12819243183) (lf 12819243183)) (node (lf 6375989263) (lf 8191246159524894654478) (lf 6375989263) (lf 6375989263)) (lf 62129856946257)) (node (node (lf 51129237069837) (lf 9150548914451132366872) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515699) (lf 98416626106394) (lf 1515699) (lf 1515699)) (node (lf 12691792315561036808216) (lf 990876586591518746) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 8523849851)) (node (node (lf 8191075032088930599054) (lf 7896017206044386557996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95507501207548606221221916) (lf 5903597691702104670220) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371950412022486253726) (lf 8781496952580097933360) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926084087873))) (node (node (node (lf 11275534470) (lf 3440961) (lf 11275534470) (lf 11275534470)) (node (lf 11879653541) (lf 9372081002112122585152) (lf 11879653541) (lf 11879653541)) (node (lf 98530627489893313900199942) (lf 8117234003248553295886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2056427)) (node (node (lf 954862087250813074) (lf 3449251) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1450033) (lf 999897532962947084) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 693635711844433940) (lf 14430150867) (lf 14430150867)) (lf 17248952497)) (node (node (lf 103914654638235) (lf 7084360458003596869660) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639541) (lf 846775148047990832) (lf 8120639541) (lf 8120639541)) (node (lf 14698569883) (lf 9445525687243228184608) (lf 14698569883) (lf 14698569883)) (lf 68727329366109)) (node (node (lf 123705863954589) (lf 8855392013067104190508) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971885) (lf 666609716033650700) (lf 139100905971885) (lf 139100905971885)) (node (lf 8657838161) (lf 8707863098672456384560) (lf 8657838161) (lf 8657838161)) (lf 9482770504547611443392))) (node (node (node (lf 112161730035853) (lf 3178833) (lf 112161730035853) (lf 112161730035853)) (node (lf 128655344124066) (lf 1144046255204073544) (lf 128655344124066) (lf 128655344124066)) (node (lf 876611) (lf 7305631307199385174030) (lf 876611) (lf 876611)) (lf 110016824881924623227781164)) (node (node (lf 2214797333) (lf 1008892084880957468) (lf 2214797333) (lf 2214797333)) (node (lf 132503030833321) (lf 1112479277443743758) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443416725) (lf 8707709960891962720276) (lf 16443416725) (lf 16443416725)) (lf 1728691)) (node (node (lf 121508719730837) (lf 8855401011470265925660) (lf 121508719730837) (lf 121508719730837)) (node (lf 11585104751533025091634) (lf 1112497972228702268) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123709890978005) (lf 1062937480238071840) (lf 123709890978005) (lf 123709890978005)) (lf 9445872510601273245884)) (node (node (lf 11208532131) (lf 1080959575597318190) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 8781370831999322030092) (lf 8523341855) (lf 8523341855)) (node (lf 64328745918501) (lf 1153024867290447932) (lf 64328745918501) (lf 64328745918501)) (lf 3211535)))) (node (node (node (node (lf 286727) (lf 3178789) (lf 286727) (lf 286727)) (node (lf 810742502202319010) (lf 9298167918430513791028) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 96718788228420168508112928) (lf 8191201122429109239820) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 131407143526599) (lf 999920069864292432) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5436219405) (lf 3277151) (lf 5436219405) (lf 5436219405)) (node (lf 12684992653) (lf 9372081019704308629600) (lf 12684992653) (lf 12684992653)) (node (lf 15906611405) (lf 8707655914397899292686) (lf 15906611405) (lf 15906611405)) (lf 140203907735759)) (node (node (lf 981886983952629915) (lf 6641602569237720039448) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447589) (lf 806229005626982420) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120885273) (lf 792718202181648410) (lf 8120885273) (lf 8120885273)) (lf 1040503)) (node (node (lf 88521357582479) (lf 8265105202209998159902) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860085) (lf 135804584968272) (lf 68723570860085) (lf 68723570860085)) (node (lf 105784551419033653416149022) (lf 891802891542118436) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023808609))) (node (node (node (lf 4764917767) (lf 3522871) (lf 4764917767) (lf 4764917767)) (node (lf 1384489) (lf 9150548936441364922432) (lf 1384489) (lf 1384489)) (node (lf 9445602263833815416992) (lf 8781641047976964751372) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 136355549855912)) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (node (lf 131403519221927) (lf 806241099718197260) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893165199) (lf 990869989521752078) (lf 13893165199) (lf 13893165199)) (lf 62129856716849)) (node (node (lf 51129505521685) (lf 9298239960631389061144) (lf 51129505521685) (lf 51129505521685)) (node (lf 2023609) (lf 1112485875721568288) (lf 2023609) (lf 2023609)) (node (lf 6241869907) (lf 1153006175592775706) (lf 6241869907) (lf 6241869907)) (lf 16980599019)) (node (node (lf 8191210140077751713934) (lf 9297969755648862617644) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187757) (lf 7305550241306580729868) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010329693) (lf 8191246178216592326704) (lf 70925010329693) (lf 70925010329693)) (lf 141304358969537))) (node (node (node (lf 1376408) (lf 3547567) (lf 1376408) (lf 1376408)) (node (lf 12416589993) (lf 1080981565829988424) (lf 12416589993) (lf 12416589993)) (node (lf 117661570228358) (lf 5903651735997144842254) (lf 117661570228358) (lf 117661570228358)) (lf 62129722712109)) (node (node (lf 10268893331) (lf 3219847) (lf 10268893331) (lf 10268893331)) (node (lf 7583703087) (lf 1071933684510515212) (lf 7583703087) (lf 7583703087)) (node (lf 14430134419) (lf 8117288049742616723476) (lf 14430134419) (lf 14430134419)) (lf 2023669)) (node (node (lf 121506572230805) (lf 7822284264148849655836) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526453) (lf 135801497845808) (lf 12953526453) (lf 12953526453)) (node (lf 68725718605853) (lf 8191201133424225517600) (lf 68725718605853) (lf 68725718605853)) (lf 114852675792889672121417788)) (node (node (lf 123705863938201) (lf 8855446056262632734764) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401697964) (lf 6493947545257412608012) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 141302345490593) (lf 9445795912016963928112) (lf 141302345490593) (lf 141302345490593)) (lf 3227907))) (node (node (node (lf 81605370723245044522893318) (lf 3293521) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 59926672416805) (lf 8855473099850629562452) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794253) (lf 8707583856803861233678) (lf 1794253) (lf 1794253)) (lf 8855504637150434525356)) (node (node (lf 10805780629) (lf 1080950779504255006) (lf 10805780629) (lf 10805780629)) (node (lf 1080969475564863656) (lf 1112492471583473678) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6376054855) (lf 8707754996888236507156) (lf 6376054855) (lf 6376054855)) (lf 8121131061)) (node (node (lf 8117414157133615939724) (lf 9371954881531346681884) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105016045559963) (lf 135802303152188) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890928797) (lf 8707854082677108604960) (lf 123709890928797) (lf 123709890928797)) (lf 115457138711704186634616894)) (node (node (lf 15235080355) (lf 9298122879135705120814) (lf 15235080355) (lf 15235080355)) (node (lf 12819325103) (lf 7305649320498383061004) (lf 12819325103) (lf 12819325103)) (node (lf 1876195) (lf 8707863105269526151228) (lf 1876195) (lf 1876195)) (lf 3178773)))) (node (node (node (node (lf 548883) (lf 3309861) (lf 548883) (lf 548883)) (node (lf 1026919682631073957) (lf 1144016568389795898) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 141300197744801) (lf 891789697402585100) (lf 141300197744801) (lf 141300197744801)) (node (lf 16711999717) (lf 1062971565098647632) (lf 16711999717) (lf 16711999717))) (node (node (lf 1204243) (lf 3424613) (lf 1204243) (lf 1204243)) (node (lf 130304812916909) (lf 9372081032898448162936) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465223) (lf 846754800640425998) (lf 5436465223) (lf 5436465223)) (lf 9372026984762366017742)) (node (node (lf 18143888236565) (lf 963853888912949272) (lf 18143888236565) (lf 18143888236565)) (node (lf 6936804533563976614036) (lf 135799618797588) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120868937) (lf 8781442897289941483546) (lf 8120868937) (lf 8120868937)) (lf 2089207)) (node (node (lf 122608365609119) (lf 8264916056523206393896) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221977645) (lf 130853897093200) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699612375) (lf 1062939679261327396) (lf 140202699612375) (lf 140202699612375)) (lf 70927023611969))) (node (node (node (lf 1368199) (lf 3506491) (lf 1368199) (lf 1368199)) (node (lf 97318121824421) (lf 9298167925027583557696) (lf 97318121824421) (lf 97318121824421)) (node (lf 1736908) (lf 8781713105571002810380) (lf 1736908) (lf 1736908)) (lf 7315742819)) (node (node (lf 83418980840616371454885892) (lf 3482023) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11745419407) (lf 891811141905858572) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998018190) (lf 1152999578523009038) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 70926083956785)) (node (node (lf 33537050976269) (lf 8855193845887406506012) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564839) (lf 135800424103968) (lf 1564839) (lf 1564839)) (node (lf 6107586587) (lf 8707601881097975398432) (lf 6107586587) (lf 6107586587)) (lf 16846250171)) (node (node (lf 4362346527) (lf 9150449846254446313516) (lf 4362346527) (lf 4362346527)) (node (lf 139100906021045) (lf 8707502790911056789516) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338081) (lf 999895880608383024) (lf 6510338081) (lf 6510338081)) (lf 141303956250849))) (node (node (node (lf 1155085) (lf 3260743) (lf 1155085) (lf 1155085)) (node (lf 11745468579) (lf 1080987063388209224) (lf 11745468579) (lf 11745468579)) (node (lf 5436416071) (lf 693632413309550606) (lf 5436416071) (lf 5436416071)) (lf 62129722662957)) (node (node (lf 10671546515) (lf 3359103) (lf 10671546515) (lf 10671546515)) (node (lf 7583703081) (lf 1153057303689166860) (lf 7583703081) (lf 7583703081)) (node (lf 7852499029) (lf 7305703368091958116372) (lf 7852499029) (lf 7852499029)) (lf 2007219)) (node (node (lf 88521223348365) (lf 9150449837458353291292) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526441) (lf 1062947930162167856) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057693) (lf 891800692518862880) (lf 68725987057693) (lf 68725987057693)) (lf 141304224719069)) (node (node (lf 1008894837821505688) (lf 9298276000423524368428) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1564735) (lf 6051252709085342334988) (lf 1564735) (lf 1564735)) (node (lf 140752589668512) (lf 8191246184813662093372) (lf 140752589668512) (lf 140752589668512)) (lf 3383707))) (node (node (node (lf 113260302033030) (lf 3342675) (lf 113260302033030) (lf 113260302033030)) (node (lf 33538124849165) (lf 9150593984532266614870) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925339) (lf 6936714440123032567822) (lf 1925339) (lf 1925339)) (lf 62129856929895)) (node (node (lf 828750302635278484) (lf 1135006070465912884) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 417811) (lf 98415820800014) (lf 417811) (lf 417811)) (node (lf 122609976533143) (lf 1062930883168305172) (lf 122609976533143) (lf 122609976533143)) (lf 7852564533)) (node (node (lf 18144022454287) (lf 9298275991627431346204) (lf 18144022454287) (lf 18144022454287)) (node (lf 138001394393243) (lf 1153024870713393212) (lf 138001394393243) (lf 138001394393243)) (node (lf 8265136760400524181660) (lf 8781713116566119088160) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358887647)) (node (node (lf 55528894275619) (lf 8264979113515059462196) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325167) (lf 8781388846397831544844) (lf 17114325167) (lf 17114325167)) (node (lf 1876133) (lf 999907975236288582) (lf 1876133) (lf 1876133)) (lf 3293461)))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 1335431) (lf 1335431)) (node (lf 6912598055) (lf 963875879145504832) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728433) (lf 8781541968785162420236) (lf 141300197728433) (lf 141300197728433)) (node (lf 16712081637) (lf 1153051255569743952) (lf 16712081637) (lf 16712081637))) (node (node (lf 10403094675) (lf 3178861) (lf 10403094675) (lf 10403094675)) (node (lf 26941189316623) (lf 806225706555179020) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375989319) (lf 8781496933888400261134) (lf 6375989319) (lf 6375989319)) (lf 9372026984762097385646)) (node (node (lf 15944730714125) (lf 1143997876692123672) (lf 15944730714125) (lf 15944730714125)) (node (lf 9002857884217955877012) (lf 806232304564568090) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510157849) (lf 8707709964190497603610) (lf 6510157849) (lf 6510157849)) (lf 13872528070710259515448)) (node (node (lf 122608365592731) (lf 1144006672785145896) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723839311917) (lf 1071977664975962163) (lf 68723839311917) (lf 68723839311917)) (node (lf 8265145767599913156766) (lf 846773492338098224) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889394241))) (node (node (node (lf 13355835527) (lf 3326269) (lf 13355835527) (lf 13355835527)) (node (lf 11879653543) (lf 9298239982621621616704) (lf 11879653543) (lf 11879653543)) (node (lf 1630279) (lf 6493920524759159963662) (lf 1630279) (lf 1630279)) (lf 16040943843)) (node (node (lf 117110136316053) (lf 3539315) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452239) (lf 76973800554508) (lf 16040452239) (lf 16040452239)) (node (lf 7583965257) (lf 9445723835731228196878) (lf 7583965257) (lf 7583965257)) (lf 17248952559)) (node (node (lf 85835946946058649289785356) (lf 8855211860285916020764) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9076653869361316282518) (lf 98417297195044) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853147) (lf 8117360113933724549152) (lf 14832853147) (lf 14832853147)) (lf 68727732019293)) (node (node (lf 6510092321) (lf 1008900880974020652) (lf 6510092321) (lf 6510092321)) (node (lf 139101174472885) (lf 6051198665889813790732) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510321697) (lf 8191345257408394657840) (lf 6510321697) (lf 6510321697)) (lf 9482770506747171700960))) (node (node (node (lf 11544002701) (lf 3244363) (lf 11544002701) (lf 11544002701)) (node (lf 102266259734690) (lf 1144039658134208584) (lf 102266259734690) (lf 102266259734690)) (node (lf 876621) (lf 9445426598155821203470) (lf 876621) (lf 876621)) (lf 110016824881924623630630956)) (node (node (lf 14429642887) (lf 3539327) (lf 14429642887) (lf 14429642887)) (node (lf 106114751783081) (lf 1112473779885522958) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916693) (lf 8781442893991406600212) (lf 14295916693) (lf 14295916693)) (lf 2056403)) (node (node (lf 121506840682637) (lf 1080949679992668188) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622825) (lf 1153018270220443696) (lf 16711622825) (lf 16711622825)) (node (lf 105181121531399715726983196) (lf 8781541979780278698016) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 9445872513900345131228)) (node (node (lf 1008911880453062808) (lf 9297969756748374245422) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523358271) (lf 720652911562194956) (lf 8523358271) (lf 8523358271)) (node (lf 15369789603) (lf 990895278289190972) (lf 15369789603) (lf 15369789603)) (lf 3260685))) (node (node (node (lf 2214715405) (lf 3195229) (lf 2214715405) (lf 2214715405)) (node (lf 11068316686594672459788) (lf 9298239994716249522262) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7315529805) (lf 8191093037137563779086) (lf 7315529805) (lf 7315529805)) (lf 69826438324327)) (node (node (lf 85232590831888008332066826) (lf 131948912115723) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466515) (lf 1112510063769780238) (lf 1466515) (lf 1466515)) (node (lf 1108007568553853078) (lf 7305631313796454940698) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16712114357)) (node (node (lf 34636696870927) (lf 9297942726354516951070) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224227824150620029082) (lf 990900781685899334) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976408625308) (lf 8117360116132747804708) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 140203773386943)) (node (node (lf 55528894275589) (lf 9298023803242437673012) (lf 55528894275589) (lf 55528894275589)) (node (lf 35738221944865) (lf 8117360102938608271372) (lf 35738221944865) (lf 35738221944865)) (node (lf 61029808365639) (lf 8191345269503022563398) (lf 61029808365639) (lf 61029808365639)) (lf 3244315))))))
set_option maxRecDepth 524288 in
private def p29230 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c7a76ac495006601dc6768edf114e22443f088a1119e207c44f88cd0ff63c8c76a8c1b094a125401980791e4e0afc60f4f2781163c7a60dcd5b0116306a792cf2519fd3b560ce8ed51e4b022c5e94f23892a00cc03b807907ea0a740ba846508c2116474b80ff000a016c5ee8ab715720afc5e283ff183e0adc16d84a5045e306c02381a11e4303cc19f4f1f857e357a76fc46308b2198c76f808b18393c766ab808b182d3c6678c81891a4604a40908f1b9bea398c6754f19822a3b8403b8df5003a04a40308d231e2f11bc0864e9788ca118474b4f15892a1194231846108b237e46fb8d230cc6129444f8dfb119a1fec788cf1102013c3e07780489e0f13442b14eed84e637e276ec19d1ddd332e665819d1e0e33fc0928bdc999704546658bdd1e0e04b42a28e6f1789332e08a8131027a049409b8d5919fe3bbc6654d89915e20ea676c27304e230723f1c8410fc512e62318459093a126c24c8d891dda05d46768ca9194e3254331889f114a233445787fb110612e40478091175e319c0c68c551dba045409480610922329276ec46508c2116407f8561013232947318c429a4b03bc0624ced9dda05d424c849b1e1e06540c48e091bae3b74692889f119a1fec6768f13811e306a676c49508ca11847888101025204846ff8e6319d93c461b182bf0c86099c00f80789e1f126c24a80911abe3c360198f0b857e01e2782c7770a7212440b285cb0aee3c142ce4f098d7e1dc434e4f078262046c5e9487f919e21fa782c4dd09f93c0632184789ddb127424d8d8909321254231846108b23bb477c8cab1952329c6568c951dfa1ddc3318ca5114a22bc4418f0118ce173c2d1854518aa04a425c85609e03118422c8f009e0700ec27e4f018b863bca77fc8a51cb2158277ec5390eee172c2d14d899b1232a41398c949b1309a477e8dd91bb609bc77d8d889dfb09a413582731b22382c77dc2bf0c8639fa776c7850932126c24e849508c6118422c8eed0cc6229445788830972023c0488ef71df232ac6538baf192a3bd46528561027604540948c4300c231542378e6e9df312547744ef79dd2319a77ac5cd0922057c29c85a30aee15ec3be87030ec13bce09a85609de312342fb84389ddf027c3b34eed893a12547748ca89dd7190c1334ee9806601da773c09f1dcb15140864ee39bba1ddc6ed4edd88c611647038edd1bad3b862488e6c9dbf118c22c8d5d1a923b7613986629db71c6c38b85a69db31c6c38b859c9daf0ad403c4ed5832a067467f4801915e2002769c1e905353b46361869c9d9f07a41334ecd8eee168a765c47108da1afc30486969d930a24763c1e904213b163318ec38d1e2212760c417084a0cfa75fc2ff05fa008a718ce310cc535b62dd85c91ad93af607a80489d7716ec65c4eb98c12114275bc1950b3d388e75b8eb90b6616ec7114eb99d6e38542d58e1a9d6f16d42e385bd1c1d38b6716833f08a2114c11184ab0046133c27d4eb584aa03cc0264e558912138c21b448f891e3952759c04b00920d7407b4eb1831e064c19f4eaf890e009402d8e310cc11a3e44888a68b4b123403345a18b4a11cc2d0468b8d1e1a2c23c4ead81b213ea39ac71707e61cd23c0c7170f013aae1dd87330ec13aa617c80bb06a60c6a0d7c32d065206ba753c5cd0af52196432846a9d4b1f8c42088709d47020c6cf47238e2a1c8a750c8cf1141392e38a8e4a9d3f0d84725436985e603ec1b448d985e60da246bc8d911ad3a765d5808d19113a6e29a818101fd3a660e8842c9d2f026407f4e9581fe38d43ec4e9381ba0cee26384fc834b0cec0d24e91810636f246ac889119a219a426c84d109e2352412c8c7104902b6056830c906323644184e8f987e33640418bc09d1b06ac18646ad8d6e1acc3568e1c9d170fdc34d430d85e20c32462c8471187231c462431f85f20c7a45cc2f9069e0c6a0d5c8231185069e0d3833903551f563ea884c8faf1f5c45c86cc9047234c41147358e6a1e0240cc8c71031226e46c889a916b22dc45a4e898e120c72743c0e1067d3a1617d87170e6a1ba218cc2f906310c7617c831c86cf0bcc1b34e838c7a39fa740c15b03bd39fe0f482608feb22bc3fa47678a7e043218bc2f9062d1d8e3b386d10ec539f638d80d5098e13ea73dc7030ec939e61ed8e77881a20a61928829108510be36886df09d110b62178329085939d651c8a890f462a32739ca3d15221e2c5494e7182b6138c2bb4e6f813e0432736c15f00c139ae0ab80609cd302f40304e67832e0cfa732c3370855398e248816500c1398624680629cbf01dc03c804b009203741fa835d1c5939762b08e5b8fbe396645788829caf13243744e558c7a11e2729c0ef0185205e44888169ca315043744e4f86de062c0854e4d8a8a11e2725c6f90e45392615480789c8f007c722c2530095390e46988ba9c8323344284e3f803e012a71ec6a90cc120a646c88289c7709140254e39849a012a3f2c8cd0fc938de076833e9c6b23343fd4e338ffa233c3f34e31914e22443f04e2f8fba204e46088129c5b1c64114833e9c570fcc39a837e9c5312d403e4e27891a10e2712c0d509fa094425589f3807211420ddc3dd037610322f5c5db0bd5180e1a182f103fa0e5c185425181aa13ea11fc251047e0cfa203c3430706101a169c5db0c050b2616982c913e5) (q (ReplayFast.packedGroup 6 0x1fec7748175033a3bdc789ce631e053bde24884951cc63c0425084971a5a3a5c67c4ee38942125c24a87431e1a3882753c2731baa128424b849508c611646b58d690e86198c44f88cd0ff63b8c0ba819d1a02398c7534ee38a7212442d1807b0d2211e26eac4a3092e37546ee481d80da128424f8497092a207470b8e1d1ace14e40458c271c031244780481d80da1284251849f092e1254231845904e62074331889f114a233445787fb107638042488ee315f62bdc6588cb518d214e43bb8efd07fe16740ba80dd1e0a31140968e970752315c1b18153022215ec05287571e593b8e248845908c609cc331889f119a1fec24f8497092a3b8c5c68b8f1aca3c4c3ab87531dee045408d812d1a5233d429f857709ba2dfe5bf86e89def124424a8ef69e27125c24f8d65092212546ff8ef79cc633d4774817500c23a5c0a98d289dc7124422c846304e6198c44f88cd0ff6128424b84950a723b8c7808ef69e07046c0968cc69def12547318cf91dd204b40ba819d1d2e34b2771c4a1092e125459b8d691dfa05d40ce81a11a023c14753cccd02423a5a700c06d0946125c6ee806d1bab37546fbc4951e19375625084971bed207603684a10946127c24b84950e7a37542488e011baa1cf403684a1093e125c24a881d1e1a38626ffc115023615ec29f8d28903b124413984a1092e125423184590a7237fc2bd85751ad204540b2815309a20ffc67c8d2d013200cc774880d02ea018c14e8e970ff6233444f881d0fde198416d822f008e0a2c0718d9903f602d26eac73d00da1284251849f092e12542448dd51c032bec6588cb50a723cc26eac06d09121cf4250849f092e375424a8dff1bef2d9c6144ddd9762022c6344dd5984a022c6b24b67811635a2161c0d11d6501b61618dd900da374c24c8dd71bee37543a08ddd16ce173c7004e938aba376e43f886896cf0b0c6e9849b0932375c6ec806d1bee37543a08ee31bba127464a8ddb16ce125470081951e5201dc2d085411e0538160ce8ee69c07228446788689bef0b0c6e98df71dc238060488d489bff3bf40d08f2a9bef0b0c6e9808f1811363e07181dc9abf0ce42144ced89c2136c31f4b838e363a4a3f9c8c10fe52e060f4821296ff191423c497f8c8e191437442c380da1cf424a897f058637e478982730e862dfc6fb84b8901723344054b7f9bfa124424a85390b9615d42bd84d1022a057c0b281531aae33ac69183ff01322dfc0198ee9101a05d4031829d1d2e1fec466881d0fde0b6c11780470516038c6c7830701692dfe2e5853916fa125465184a91bf63bf43bb8f2e858701b424a849d093612646af8ced1bfe0b0c0488ea68587380439e819500f601dc01e803b16fe1d2c5c28b831c160b0c7064b7f832a2dfc5c08e031c0a0b0e76082c30b9e1ddc3e181dd06c20cfa6ffcdff0e96381a753cd5d0e9635626afc97f1dc2357a6b0c5391d4d357e4bf84910932126c24e806d0e7a12540488d5d18ce357c6ad8ef70e8606847958d609e6700cc0254f319dfa1ddc2ba8f2f9d261672272c1650afa139426e8f2d8c7e11e2795c5390b961ddc2ba859d18431c6c19d463f8c8218fc374497f80da25fc610808f1e253ca60ca8ecc9c031d0c3a28e009e2737e43a58df499db32a43a58ca4984330743a58c1892ff01b424a897f184233b47894e0984ce007c03e4ced99da1cf4232846108b214e42e6857b0aea04540ad814909a2382460b8ceb1a46009404c8f2900b5382624e8f1d1c113ca63ec87dd119a23043fd87f302060e3c05b4c21892a3084789c4b91e2637de6fb84a71e1a328a789c4991e2530864bf8c211e4e3c7624a8eed832a3ba2610cc211dbf023c60e4c21893a3084704c08f175d30860368743093611bc24a8195011e30847668c1e92ff3c74047809117b912e60388dfb094a37da038c49b09323822036c4b91ba63ca425c8edf1dda01c423184591bf2328c331806b095201b4253889f114a37ec6fb88cd115e1fec4418ee11bea3cac691814500be15140a2818d092a3b34087876304b225fa795c46508c211640948e9701fe158c6758d25812e13440ab8d249e5312e40388f27982e02046514f238a8a043a790c1f104cd3b362e78ecc9e371dfc2d14f1981ea09240274f158eee1a7237cc6f90ec939c62448e709837190c60d4edf80e212e479180851945306e1458e7e80e312e46e98c1b097212540388f191aae04b409a8f1a80e312e460d8eed00e23c5476f849500ee00746918f17828a3c5c0304f1580e212e477680f91df205d40ca8f1480e31254038880d806601e2038cef91e423c8c1ff84b91dda01c414e817508c611646fc8d230cc606744508df7119e203440f82db045e011c07185b703813c8677c84b91dda3c8c1ff8f209e4b0d642144f21892a00cc03c83f5053a03e40ba846308b22df46fc8b7b1e2a198c0d0889f1142233446787fb103e3a5c16d8ceb045e0adc7904f238972355a78fc5af0ac1306e25c8dd30972306c78f8ef90312305c0928d229e3f306c67684b91df23b7e0ba819503123c5276ac01f1dd5332e232846108b2227c45388cd11221fec3f080ff000a016a60dcced092a3b7c45088cf103e00cc03b8079053a0fd476a8ccb183612947918f2503323c7c1ff808b025a0b6c55b8ab9183e2f1411782c11e433c840234f238236) (ReplayFast.packedGroup 6 0x12844a8880b121a0ffc163842d092a38043b189b912b20b3c04589e5129e1a4c348805d147611e422185971461380648685391d4e12447004dff80da06846ff88e09c03022c4a74dff9dc63ca20d0c49500da1a8c6ea81a089773b0c33241a18976068477c48a784aa0cfa0d0c1a1034601b445384a1172e2e643518495101a0adc19f82550e42254a6fdc029060e02da417c325109e20ba6eac7770d1912ee25d806c8df31f1437c87c69a4b38443598e148ffb233c3fe468d857e1a32665cccb025204d46804ccb9ac6046c69349578c8a3c824a9c6310c5e177430949518d5a38824a7cc270d6630aa486cd670d6635aa470c8e11bf21adc70648e18d661ad46fe48a7914e37e424d8e0a914f1aa435a8dfa8ad715140ce856a9107233c3ed483b85f638aa2b5c56b021920763a586629013096c23c47bb85760cfa3b0c033008d0dfe17d83f106fd159e15f8e2889fb118c23084590e961eea272c5c50ac1119617d837e85b71d0c3a58cbe82cb191c374406d80da125c16d849502ca128c64b849f1bc2065425084e51bc90cee2de856085b7059403684a10946127c24b849510122bec6588cb519660b6c0c6819118ae0cec08a8125024204a45d88c45195e3c1424885cd0a7215dc2bd870309ba1d8427e877d0b390cee24b84a3093e32c40c68c5702ea09cc2508cb508ca118c23084590676159c657874b0cc6227c45288cd115e1fec4418e9701fe158c6928c448acf125c251849f1962128465a833b031a315c0ba827308c61164248815f1ac21cf4331889f119a1fec74b85668677063462b819102ea09cc57d849508c611645d88ccb0cc61cf43a1874b196e32bc2e787770a721674244833b0ae90b6e03684a10946125c4048cb5093e32c40b2849505b6045441d8bb1103a32bc094813b18ae3b9c622483b822a049409b813d18ae31147778cae85b701b42518497101232cc13984a1196a127c6588165092a118c230845905b62ec440e8caf0e96198c45288af1076220c2b085630b52229c1fd83a9075a0d8c32188a118f60c1c622815701de075a453c1db02ae136462248a18516207e0f48264903b3bf477a42db84e60b1c232846308c2116440e8caf0e96198c45088a5114e233c4578891103e20ec44187e10ac2158c02d85a909a200940138c4518f603bc0ee83fb07520eb41b18301018e190c0f4801d05b6099a40ec49508ca118c22c85cd0a723bf478d8cb70e86198c45388910fc2016c012881d02b6311245dc71b09f92276463889c9013059403684951e1a202240ec1db03ae0d64215480b84e63caa404c4a1093e125c24a8eed1c311ef626386e882cb01b424b81650946325c2508df71bc91eee77f86628f530a6c15f86431d9d140e45d86cc82cb01b424f849708c6118422c81650a06383c70b8d650e9604d413987a88a0701b424b850309463bdc659468d8c861a72281c16500da128c24b846308c2116413985030d1a32bc3a581350f511a363468497033a1eec08d81351a4d1eee24a8f0d0f750b6e023829d045e0b6a3ddc2730942125c231846108b21eec709468d84e6128c24b846308c211643468ef9195e1eee3a587a98cc6229445788830b7e1582346c115023604b409a8d271dce33ca344c01f0421140e139816500da12842518497092a1194231846108b2358c6348d690e96198c44f88cd0ff6140c0ba819d1a0204a4788456b803a01da2b4c2bf0c863822281c06d092e12542518c69094235a4272c2bf00f5070644a880882cb15ac27285d700da15ac6ea85a90946125c28183ff02ca32cc0e08115023604b46958edd19ed07062518497196612547748175033a398c69581c119ed05960368dd50a7212842518497092a05947008cb48acf398c622416580da15ac6ea84e50a0616a424b81650ace06747894567825a046c08a827307fe14e40368497092a118c22c8edb0ace1d0c33188a1119e23843d487690b4e398c7818767014a028c27e456799f63bbc697416580da15ac6ea84e5058e10b428183ff0a7212442508497092a20747748175033a16540b2895512a211e4221868912a5059624885a9092e12540b285710ace1d0c51f8a3108f2110c3448a3a8acf33ec0e08d2e8a0714e424884a1092e12547808d6889cb01b42b58dd5093e125c2e58d6509ca04b47318cf489cb125c24f85cb1aca0ffc2518cb1171e128470c82c71bfe05d434684e50a7615a42b384f912aa253c4a887b70a06255a346c5cb0f7a1eec1f68429065a0d640d484ff02a6259c486850f12e113962e58b8f171a16a424a868d02ca13943da89548d1b3594248849519ea0704694815312aa11e4346880c89cb124427241c19d2e039c3fd880b038137fe24f849709463be4658481d9c421b243a189550ae228fa2b5c06d0942128c24f8497092a20746ea856b196237fc65a4ea7892a3c026ffc5391c0115ae6ea8491058e10b424f8497092a118c22c8ea71c36385c6b28743080209cc331889f114a233445787fb10763ba40ba856b022a046c0968dff1a5233d429f809f0aee019c08887031d5515ae24f84a1092e386424a846508c20eb41808e010a7e34a474b80ff19ea025c0b280c90ad62562753cea71e513cae134826b1df6365a794c4971def12846fb8e1c9d4f14e46ea8497092a118c22c82731d4e3b8c331889f119a))) (q (q (ReplayFast.packedGroup 6 0x234c736805b0fb238d404c876f1bc214e42e68d9f16d62dbc4678eab0386065c0c88ead847e013a755ceab0b3d233e08a8de3090e056c671802511a639b402d87d91b3e390427588cf0d462dac5b7802d089217f4129862b0c5e013c37d80f517861c8a755cde316d62dbc2588de50d4a2f0c6f34e97992e389474b4ea7895e3a8e01f80769d2f0aa403d807508ea12cc00f82671bc20d8c29a81029cdb1a8c134827b04ea362c6cf81e9101637943528de7084e091c17748d382b6338c0a48d1b004a04546f18487118e016c3ec8e3511a6367c73684951d2e05d47748e9f8102325a736c1151bc6121c0ad8ce3004a231c02d87d90292346c0288e6d192e389477484b3096a12bc6f08de51ba614d431a8e9b88621f42736c8d31cbf02046cf4e2b891210e2712c175032a22bc29a8de091a704546f1848702b6338c01288c700b61f6471a81491a360b1c01d8e9702ea233464b88d18946233e11e8dd2919b125403d8077056a00fc6f284a11ba5231e6f1826904f609d46c58d9f007607a424a880b1bca128425284a91ba6378464b8195007e0aa403e48c185f62dfa45fc0331cbd22f60288eae916f131c71248af804a38aa455c2811cd922663208f08912f12c4766489589623c6a3b7c0551d350b4e38882d28c0b1c4430246018e2218021b5c2f306d50d9617983648e3f1c3438f476d8e1e1dba225c70f0ed91126218844a81fb015407e410380aa040a080c055020111162188444888f10c422440ff80aa03fa185c2f1061501be029806e888710c4223440787b2101a02dc05100b501c603884428d1b12d43464071892e01c2448c4ad1d71213e2588efc9073213c41c4863918e218a192c8c70649210646388968fa721043e9483f908220fa402c84110091fe642087f890b7233c42d47cd919e1f32408c8cf10211fb644a87ec911322dc44c481b916e206a3f5c8b70fd5140e469850290f7234c468483391a620ca403c8d3100d20f6448883c90f322bc43d4861918221823e7c8c10f9d21de460887890ab230442a485f919a217a3e8c8cd0fa11f2e46687ca90eb23344554873919a2222366c8bf0d99218e45e86cc898b21dc262486190ea131242fc873098911ae430846a90bb217c235485b90ba11aa416c86308d51f4642d846a864b20b4192401b8fa2006a3e6c7cd00351f4e3e9801a8f9f1f3c00d47cb8f96006a74ac7151d3d1e0e2678eac8def1c5c3c140a785fe029a18dc2f90635184e38c86128c071bdc30142518e36094227cc71b09f113ee38d84fa89ff1c6c27f403d896a00f2741c28d1d0539b6154818900f611d473f488f915e223a715c051023e38aa721c051022a056c67180251c57026474a805a807700ec6e9823d1b3d3806010825d022137de1408e7e92d32dac13481e90422083c384831a91c30cfc078831301851fee12382108fb7122427085fb087915ae29e856a8563061c19f42ad80723c3a127c4890aed08f601c8e448077367c5b78b6b11c2302c3ed8c97006608f408a803b19c6047c68d81890ece01d405182b1055a0cfc07a824f008d08f65b78b6b1bee00ec67187fb16de2dac0c4853f021e380477487670ba2173425a80a51d5a379c6f087351bca13bc3b58968807703bc3b0824f047a3ac401d81d48ff7378c47087fb181537de6f188e1181605240ad8ce30ff7346c01984891bee362c13d87fb1c53178c21c47fb890e0144012805b0fb223343fd80991d5e11a415480ff02ea01d2705c4ef08d6111c42e88cf10a5382623684730aed381e13d8dd51b1538060c4876703b600740518415084601d4156833e916322444584dd584d237526ffc5ef0bea1ba26fbc2811bab0aa40f4825f1cfe11d4323837f00f50b7e27584ef1bc212cc29c85cd1d6d00ee758841505be0cfc01d80748fb71f6c6cf8d2596de2dac5e1c4270d8e094c176804f009603d41538a3093cb03bc4f24a3b884628c23edc0691bc61f6c08a8d9f16de2dac7708c0b1caa338c08f8d1b04a6013c02580f5003a28c40c58766946300d451847f1882a0acc17647db8fe2321465087db11c22eb23edcc9708fe014457684891caa310421b802509c2115c2e384c310d2233c3ed805b04d209ec63b8f19048a07a418d820e946300dc19f49e5921a03124a8c6350d09253e29c84b11e01243600e80468fe31fc42448ea31cda2fe2470c49102be0a14032485183d2202a3f8c8e11dc230547708c0b08fe39545e18489005a10c421c843709a2243422b84c310d2219c46788cd0fe2214422384ef181e17344ae814917a2026412985f7009e2fb40718029016524362e38c0a91c33954244805301062dac5b78ce30872178c21b84e109b6094c72385f70bde013c0258d8b0dd203d4076803704f60cfc75786330c6a3794159837b04cd20ae129804e9017190c155826085831d2c2b041a183420b040368de30d66379c24a8dd30942379424f8de10d463752380c3250d9a390c41542c180da125c35a8dd88497092c19f403d807a0b0403c46918e021d922cbc351018510b60cc833e834301b40d0842d1bee110a2b5c53b0dd112e6715868c888712e424f84a11c3110b624b84990d6a381a0d0cf1d00da12540d088e1092e243421681150262046c09681350ad6253c6638e631a4910b603681a111c2125c25089510d4612546ff868d092e) (ReplayFast.packedGroup 6 0x338c737846f0871060e47188e50306102a152c7e1116218d424380510e6e0a7415282a70d0a01643ef8e590b5218d45b58b6916da2dbc7718ce301d2230468d809f1cde031429584d10ab923063ef8e590fb214cc460855d0ac21ca41f186f314753b8e2d48edd1bc214b4474c4d90ab91cde13d8d8b03d209a43ec848700a239fc12f847706c61cdc6718e6f1a36049c460ce350a66040c00bc0170fa11cde13d8d8b03d209a412f83631cfe1cdc23b847108ea1f7c72c87d91c6a16a4243805116de04e47658d1b021a02944608edd1bc214b43e885610cb617ec4744edd8b52173c6f387411d9b13642b24ecb8a66026408144b99bc6121c08a81cf09722144463c05b004e15a2428c27b0ad3362c122804e897304542d48de31bca18d401d8ddf090e01443f087d90fbe1a3c71a8e590972198c3a08de70b9e378429687d10aba005c26c876f19c6050c68d44b98fb2073c6f1827b1b1612e46e980390d0112e66f18de50c6a00ec6ef848700a210c43e885331a36050c2b4422d8076377c6f188c71bca12e46e98de3090e0454116803910a2016c012802719c6362c4b6c0ef0d030914023422d822a379425c8dd31bc618d401d8ddf090e01445b58b6f0fc21f643ee868f11621fcc4b686630e82379c213803903ba038c07680ef01ea338c01284d90166005c3e8852b0a5a378425585a30ed21dec3428681047e0cfc14e85fd03da08b251dce350a661f4421a80170866040c366883906cd25b64288de28973378c01d8ddf0972231e0eb81db01de109c6718de70ec604e43a085bd12d91d5e09381391a363b9c67144b9890e2dac5b781150972214402d8025004e338c6c580ef048a1d5a428cb6b16de09a413d8d8b048a07a410782110e123aa43abc1dd008e17fe20a8a3a897304540168431058e18d4243805103622da45b687e10fb21a3c4588e410fa214cc298852f0a5a346c6f0814319c612e42ff8569117a198c37887410a9a1b346f387d5084e1b1c519899307ba102a2b4c27b1b16091c78c896889731a04224876909d6168201dcde30ad200ec24a88c70d4612e46cf86b30d52379c6f28757192e3b340d047578ba212545b58b6f0946129c6e98de10c1214e43bb859d1d961a5c27a8d610eae18fa25cc8510076125425c8c97032a3784252849f1bca374c01f8ed69db703bc02348c78076125442888c7192e3b4e0ca8de1094a127c6f28ecf9ba63b3601f8f0a9d5f1224271843c918f231c6f18487007611844288175094e37840c68d1b115e338c25182ad1ba5214601d849510a223467748c9690a3397c25cc8d1007503c611f82ec8077378c01d84b90ba2379c3598d9f01e2072c41544b981e200ec35185691bc6015c5b588511bca3b3464b84b503123abc25c82bf119d3abe4288eaf1bc93b3672f8eaf8d46121c5b58b6f05be3abc0e48415084628c475cc253008d3abe5b58b6f03be034407780f519c63a7c11f8eb89d3f05d40cb818b1bc2346c29a88ae90a31a8c35286a91bce367c2138b6b16de094c0ef82ed0c17034407a83f5049f0a9419f40f180761a8c2b48de316d62dbc12780f10ba2379c35286b31bca367c12987f1055e03d40e980ed1d710abe0ea8a3b008d03c60788de51d56397c0788de5090e2dac5b782df03ae076c07780f501da10546718a31067e08fc01282af00b6047c3058d1b045a00843b342df84d209ec4288d8a81e31a943548de705be367a074c0e901e20cfa127c03b0d4615a46f187d910e6093c2e88de70d4a1acc6f28d9f1d3e17346f085a916d62dbc7578d1b0ece00740518253008e1fc407a81d31d730cfc15782ec9d6f12b42274eaf830214d42c784eb09de374c703c4ad0c121132127c03b1bc6093c3548de51c0e3aae64b8ea3896a3ba2703c081049f00ec2b48de31b3e381c1278e9f992e0ad615a84b500f5093e6f185690076381c6cf8b6b16de093c68d8767003a008405181d703b603d420a833f047e0abc305822c849f1f743f987d91c6a075c07180ef19c6009408f809901661dbc2688de10a72093a703cd9f1bca1a946f382df884e076a01dcde3090e015c5b58b6f118e00ec7038c9705be062468d8e2519c603bc3b08e9704aa3ac274bc033058e089411c822300f20a6c23a826085bf381c64b803b058e15a46f1848700a22dbc74b85d10b9a379c6f08ee9006611cc25a84af00ea37943648dd3053a18d43b5843105be1a14456885b0a6a346c3b3810f0f061cd45404e979c0e325c2b48b6b16de075c0ed80f501da00cc03a83eb056e0cfa03ec4af007e01f2721c01f04cd381e040803a91a714ec29e85f10dd1233e3218eeb1da6098a349c63505461a122b4cde3090e052468d88d30ad2118424a86930d6609d43548de71c8637940ba884f1bc2129c24f8c971d46374a349c49508c21a8c0a48d1b02b6338c2438b6b16de367c4678c970952128c2538de51ba637843498175032e07140c888af047e225613482ee8d2714e42e680390b46167c27b88950d261142467cd1b090e23347038e248ad3234c351815b19c605246f18e6d119e1aa46f28e9f1a36121c5b58e25096a12e42b448cf822a378c243815b19c600944698e6d00b61f6471a81491a3602646cf88cf1d2d225629c85cd0d462dac5b78895047e0bb40e6804e919f04540a48d1b1bc6121c0ad8ce3004a)) (q (ReplayFast.packedGroup 6 0xaba2b4cc97032a06246f08d1b0a5a3752157c0510c160abc0938d1a845b34947518de30076377c0b88e6d090e325c116860f19c603bc21281150eae02046cf8933084e0752212c0ef00b6020401385691b3d08b664b8d251bc600ec6ef8171090e2dac5b787df1cb208b4234864d0c22045409381390eae346c6718de11cde027c2a3854902160de407780c501861344385855b0dd216a42d781f103b2379c0118425146118463268469090e158472f82ab04a618442de8de69daf109c0ee4eb98bc610ea116cd25192e08b4712cdd312d300e4448422d80a2378c243803b1bbe34943ec89690fbe396472087e10d1e05c473686a3086200b43e8852b0a6614b41168d1b1bc2379c3a086b30cca367c2f18e9f19c604e476e859f09d6094c71284489d3f050c7374969896212b44b44e9784a603bc0274e258bfa18aa692cde31bca05c43548d9f0d4a34946f342b584a60bb20b8c171192e0ad424a8ed3056a12540b888d0906710244198844856b378c0b88c97115600ec6ef848700ae2dac5b782b502ea06540c48de11a3614b40938dd50fb2389402d8ce3004e25b46c58d9f006603bc0238e9704923ac2455c2751156367a6eac03b1bbe049c6f1848700ae014471a8017020218d41b18de5057e3bac25a88cf003e3b5a15ac171192e00ec6ef8de3090e0ad46cf82751baa183c6718e9b80663c3a6eacde30076377c0b88c971baa3a8c6f24e858d4216842fe84eb089137563ec8c97090e014431a8ee9096612bc4b4cde11ba614b474d42b5890e014415a8de5115625a43078ce312da016c08a81271a3639bc23982a900f525b60138d8b006625b24b4c6350fc60aa403a807b007e12cc6e98de1086214b443248ab84f6362c4558dd482e300ec6ef8de302e2118c25484a3094e37946e98de112d2397a4bec1150ead25a616f84870306198c45487e30c1e0ab467148e3807201220c1c74111c6173c6f341719cbe378c0c182df090e05c4463803b1bbe183c67180ef16d62dbc4be88e1890e183c67180ef02ea01445b58b6f00b600040028009004e362c1228047003a036c01b89691a36062c0a188e092d314cc07f88010fd211ac0378633053a37da463c03b1bc61f643ef8e59118e338c4b48e5e9477137c374496981de377c5b58b6f12d225f608a81271a3606340c58187047e011c51882ab084618442e981de92d305d40778e35090e01445b58b6f0c1611a415589691a36062c0c38143013e08fc062861109a2379c3a0856292d30aac08083631dd6007c75c48c78fb21f7c72c8de30076377c72f848705be3a7c09c817500a22dac5b7860b08d222bc68d82ab031a061c6f0823f0c22379c3a08f1e8c23109c36182ec82e3378c0c1803b02e2397c24382df1bbe183c67180ef0c22231c08a87571267174c0eb48c7890e183c67180ef118d1a6e41c88de8c23121c16f860f19c603bc21386c303ba07542e781150286378402d8d1b004e06046c5828112f9183e09c802500b50b7e13a82df1b3d05c60b88e5e8bf711a42b044358be217ec37443e58a8a225a0b8c7d910e61f8434781830076377c6f1848700a22dac5b782df086a11a431982ab02e2045409381390eae346c6718de1013e39bc085847308de151c1bc83e50cce1d042ab8de70d861a7434d87690b1a13bc6e986110c1e03a474288c189ce03121f2c5e30d8210f434e869b09ce181c742417180a2121c6ef82df086a0aac31c863708d20b1c3ef8e5903622da45b68171118216a42ae85610de61d046f384270d86250c499895507ca102c26987d50d9905c602884871bbe0b7c21a8633055637dc6c5802708d21f7c72c87d91c6a1f8440b81710286346c46085a903a215843a086511bce1b0c2e782ed1bc208bc3b788f9802a0812460c051090e0b7c21a82ab08d21f7c72c87e10d1e230433388ef8ac623962f184d10875238e39e87411bce109c361833b8eee1f120b8c051090e377c16f8435055611a43ef8e5900ae338c0b888510676378446085ab0ac123065b58b6f0e7a1d046f384270d861f140ee82ed0ef222e6076823e90a316a4474433b8fbe39642a288971bce1d0419d47378bfa112221ac2c70fc21a3c3f181b116d22db433086630de21d0439f8de7084e1b0c1168865086a10cc47788f90d9a0f743ea840a845b14ac29688971bc1060e01d8ddf1bc637940c18e5f16d62dbc11684b9824e04e468d8ce30316061c0778eac845b12e431a848700a2182c44f822d0cc2016c2f18025004e338c6c580ef048a011c00f82810421182e0ba8017055e346a25cc1750c6a121c02887d90102367c1578d1b024e005a157cb6b16de06340c581871bc208fc29687d10862374c152c0390095005e71a8533002e03fa116c635090e2dac5b7826904f6362c12281e90422178c32e87411bce109c428860b05d1060e72f8de31bca00ec6ef8b6b16de08b425c8183054a049c09c8d1b19c6027c07781d5018a030c20a84230e160abc1228318854b121c5b58b6f054a016c012802719c6362c07782450e6d0a965b58b6f04f6362c12282a501de1cde0ea8415055d0a9613d8d8b03d209a4108820f0e1225a445c80f503a9060e1638635090e01440d88b6916da1f843ec868f054a198433185e30de21d0439f8de7084e173c6f0852d0fa210d421986cd0faa060c09381391a36) (ReplayFast.packedGroup 6 0x124e249829100c51f36445858e8e7f114445f844e8e7312d478546f9847e011a2cec4c709f5166e400846a897314b42ae449581ea38da118c52d046111862c7888f10ad00ee060831a803300ec605801905bd01ae12680468033006424a806b192e3b4c2ce801880d700ec60588951bbe006424a846308c211646f184a9094e37946f0864300d605d40e381c5106a200c347848d1cc211e413482850a86166c6cf81c10eda19846f386a30df101ae00c84a71bc2128c6e984a91bca00ec605849508c6118422c8de31cc209a41428d9f038212e4330889f1c6a01ac41a459d919a3a9c0d08d9e86131ddc2ce40e9896a3c3200cc03b1816006416f401b8132048c07f4019803603a464b81951bc2062468d85350076302c0ba8de302be055c41a8ddf19c6120c68d80551002200c40b848d1cc209a4142828b1b3e362c014830908d620dc16b8018861318cc31a8de5096a0afc23c80791c860a8639c837e803300640e08204853f0cfc06b80db004503a601d8c0b05be006c07487cd02ea00ec6058115028a055c0e1883519c6398413482850516367c14f802b00910a7e6f184831c6a21f40ba88010fd213642b1873f1a3602646c580290ffe1fcc05980b716d22db403782a1053e0b3c41b84670c6e0394184483790061a3c0e08660906b04540a281571a36338c3e7c09901fd1f36299852d1a3606346f044258e7a1992192c4830e821acc33340cd803a012200dc0cd1d5600ec605869b003507062f18e26803700ec605801b05bd040e2588e4c8037033400d802b005a22446e9401b819a006c2188e24803700ec605815719c639841458d8b0052033432180e9091a13642128d9f04d2051468d853300a6378c2418b6b16d22db45b787cf02060a7400d81c11bc2221c118c5ab0ab907d601487cc820718e431b80990a66120c118810301fe38cc037410383c6078401480990a6605f40bf83250206200c3ff8e35102e1fcc43e81f506121f3610480b709ab178c268843c86131fcc0148303061220bc36684d50aba02cc284886083eb00a40fa84d9016d0c961b183671dd620d415e82b9064a0d04518833f01da0122118c63900520264299805309061f4c3e587cd110e203c3f3806f02fa05fc41b8231040a178c3288f070879006e01d8c0b091a033432184b108f215042a18de30f9e18e40ab8ce31cc20a2c6c58029084a367c13481451a360264074853300a6120c5b48b6d053a0a8414f81c110b2221c428885d03c2006c41b880102fa03fa42ec4b10c863bac41d84651d0a0ce46e980a70072008a41bc02901321f2c00d880f10023b2c1b38835064a0c0c11982008f9f00ec605815719c639841458d8b0052033432184251b3e09a40a28d1b013203a42998053091a378c241885b10ca1f4442988050fa6227c43e876f03c21db44288de11bce1ddc2d084eb096211e42a087cf1ba600e427b80a700451f3e22485fd08721a5c2f186a30cc11db624187410d66198a3a3c4370092182e73e844e89e7098413181e106c61f3c3ff81028383026440287d31d9607841b18266819b37946f1876d019906160ee80e3016503363058c970076302c06681151dd2060e2368060819b00ec60582df0306182c64b803b18163a9c6e984311bc622546ef84831bca18d40d8814502ae346c67180550a6602644328805020603fc31a8483192e3a9c6e984310fa2227c33085e30cc61d1c39f83e110ca1fe442e8b6916da1234730843d09a20d9c1458835106e362c0e080290bca02cc43180cd10c213cc0c2489580763b84605460b9bca2254305489790fa157244acde30edb1aa42128d9e8eaf134421b460b8076302c305869b822a0b7a308ca31008d182e305803b05be302a305c03b1816378c6f280e9084a367c0c181451a36055c67180990546120c31a848d1cc2182c6c580290c2210c46e98039009210e421b80e30bc6134433080b30d0b1fe44544611813214cc24180530c6a216c43287d1115a201444f86851d961dbc331872b07c61d041b3869b0ed9182e01d828b1815109601d822d18150b7e2468060845b0a1473041838076302c0b8c2691cc103a601d8c0b1dc2377a01dcde30076377c074849502e208b46f28183192e06546f0849f1d9d060e1168de505be05d42318461090e129c6f0818d1a36049c4578ce3084a060c72f422d894a12a46f08195192d05c6074849502e200ec6ef8de3090e08b46f282df0c1623443078ce3094e10944be8de08c17378c0b880e9092a00ec6ef88d1045a379424a846308c2128c2538dd31bc212e46cf897d030512e635186b31bce1ddc44b860908ee1a5a0c1c7df1cb21f8434782df090e060c157c8ef0cc908b635484a91b3e233464b40e98076377c6f1848716d62dbc11682af05be12e43078ce30c16325c0c981891a36049c02d8027007a362c75880e904921d82305cde3090e00ec6ef82af05be12e43078ce3045a05c43518b6b16de10940938d1b0316061c72f80ef047e011c51884230ad30aac17644b9855e08b40ba803b1bbe1f644638568855f08b40b8803b1bbe378c2438de50d52367c15787d90972325c45581890c1e346c671812712da016a25ccde5055e1f640b88de30d52367c3528de7084e08b4351803b1bbe2dac5b784b911c2094c44a42af82e2378c3548d9f0c6a08b401d8ddf090e)))) (q (q (q (ReplayFast.packedGroup 6 0x2245604f6f8102023c57d4f6d82b6138c06442b985720af419f4f6b82c21d642bc4f6982c210843ac83d08bc317bc2f04f5f9eba3d7a2f0c6070bc13d9e13a891c9ecb0af424a4f6381122ea27b0cc11010632727afcb4d15d2020c5574f5d9eba02040478af69ebb2af40448a9a9eb703640114f598b6613bc5264d8d8e160c726bccba301122f1a53bca5118062edc0448c2694a329446dc8083191d29460478081196524ae13e827b1af1247648e8da504ee360a48ec27104da363248ccf51182209ac5fa491787ea0fc47754509924e245c28489190a0e2472284c50f0a12296248bc927149a245c2908a50924f24ac53b89230a3a249a53bc5230a3e29da495c5050a1614344954e798596086473c4f57805a128c0374f558112368a7a9c4990b66130a7a8c27504de09cc5f64b6b8dde2daa7a7c49d190d3d3623b84731e971c6438b86969e93010422847af88ee11cc3d787b90d2d3d1e27785b308ae29327a2c4ef18013d0e31a849b0fa13b463bb8ed09e8309d435486629e7f396c2ae4f3d8a5a126442d457f805a111a2bcc57908de15fa06dc0db01a201221bfc73306fd3cee0b4829500c93ce624889309c63121c718805a9e6f05243b34f3589de110e01684429e6315140c6859e803714cc00d4f2f8c7a0992796c4d904611be6329864b1df1108e3ec805a882b03bc20a841d08462184518809d0df13cae24880609e5306247744f2181e60c440614f1f88e211bc1b981111e3b008413241838306203278dc09f1e330dcc088467384ae008a336c66d08e219ca6fbc48908f11c9e3218df688cb0fa423246f38e4e112a056c6f306960e6c0564e838e0a1ccc232832907de3a0c18c4f1387be1022368c6d10daa164c27d83390f013aa61ee840887930f24754437f820a0dfa46ac499098623542c64f118e5a1e02786c52d1e3d3c2e29c84b108f11fee0f485f70ff53c262d684c29e0b170435584c29cdf1f4444f86628337066c7374f03829214fc2bb4eff8b960c2277ec4e714750c2625883089df311ac397ce590ab519be0a1818d1cdd18a638a86288c7719cc337872f0c753bde22185010a1202ca0cac4b3032a01da77ac2310a5a362a777c42705dd3bb63e888669dcf21544354ddf9bb615926a5c53310b5346e046801899c715342614c9791821ba22efc5df0bba008c229845109561e0a0ccc60d067d006600c8c9682df15140d6401982de066408a80191a9600cc030805f08de12446ef812f023a338c68d8d9f813e367a081c643020521463218850906f20dc2c74ee38e6611920ccc16f0332325c76ec48d006610dc73480489d570a14154806300f211c400f82609c93150c700c64708f13796347882c9bc7052c0304de18eee1a5a6eac14b05bd374e77483f51019367e70080228e7f12bc01c873e96df1d042e2856496d70d1c38f48bf813237520cdc3f102210666671816f00322dac5b7848d117e377c26c8c97006601840b68d251bc2012c6cf84b51dd206640cd88a69b3f05bc713848d00c6178c00c8d4b04d237946e98d9f1c920a446f14e49890638f476184b88e8f00cc25787469a4b12cc0ce8ee8992f349464b4dd3926205ba6c5ce5908d522fe00c8d4b16d6362c6e98039047a113c2288d9f117e39226e9c16f1dba374c6c58ce30032352c04c8d25192e3ba40ba8eab1bc2127c29a8dd50b6e13bc3e6c7fd0f990b0e16180489d5705bc24680631013203429c88089a4b34947558d9e8a03144428084429b1705bc6c58edd9a363b4e0a982de9cdb17dc1094d8b82de123467180191a9602640738d251b3e10dc2688e6d0fde02cc76980291b153b4e778816e9d9f13bc5274eab803202146a54e6d8032352c71a8dd51bc212cc724c085192d3496116816e981721543ff4931850a018a0b7cc0b0032352c6928c9702de12bc724416f981600646a5816f0256338c08c8d1b013e349464b803316d62dbc4984e3b89c63abc06280c90e1203cc18c416f82de302c00c8e491a9505be6928c97096638ec60580330032352c5b58b6f1caa05bc04f8931804607b47368033055201d40cc819b047e0cfc079876082df00642ea8dd31bc213bc6a585b71a3605bc0bc896512623a9e06e84fe9c77302c00c8d4b1c7639267248e6c9c7b18d471e4e499a4a325c0198e489c7738ec67148a78482229a71dc0191a96039c71d88c71bc538ee6928c97096a37942368c0b1c76009c019848704f618d402d87dd0fe610e421b85e309a222f405986a9012e367c72380229d0b14cc6ea85b11c6a225a736c08b1b3d397e25287d09c77362c6928c97181600646a5808b1c76367a726c3530635390e05987bb8ff2221a15bc2b70f7538ee0198e3a899f133c45d44b98b6212e271bc14f1073027c08846cd90721b32712c329035137560bc853501fd10b60cd842c9a4b302c00c807f1a952db60798a3096d3007c109497d8d3a185435048ef89b223ba4b6c043067d24ce04c80b291df039c05945e183e21782470c26104ca08941f782c48feb1fd43ef4019918e0062468c0330091200e37f8802919b060445748c7891617cc21c48ab832a12cc7744895896a00f47588ee88c7718ec374486181860314385831890bb1c2418f485989de110a428c2bf04cd20de42d888a906b15241be811090070d543914801804208423f4c11f0f9d) (ReplayFast.packedGroup 6 0x83a7dfc68f0cc93eae0bc85350b1d166e02a85350b363f12762cf810e963b12032c28f00c93e9604f814d01853e8e0a98f8f8a7e043a7c3c52d0b6220da73cc5451cf10f4e1b983d283530554087410787e2041c0d44f6b8066036e77480db101938de29f8e369e8700cc75f4f419cb6016a22ac533024e158201fc7190e3600fc22a4f3b8312043a79ac49b0d56171c261476181de1d82782c71908a93b2e09984b89d5b14cc2968d28820305e40804e9585fe0bec088496d893625b2745c0d701a2030a2c8c1750ed21642742c4b3033a01da741c05b1f560e9a338c09f029a0c540644215842a2d6c3384e79813e044a384c709063118a638c86289c9f034407b4ded84fa3e1a36dc3491cf1177e36d85de802f015400b484d8f36213248bc917034d0e462438f40870f0e441c348cd8a6a23326cfc47f1e852e8624d8f04973f047474246938d521a4a45bc71b116d06ae1a381aa9257173c7d2485f89463cd2322c275125510ce219885e898b10cc262430b868e0c2a2bfc4a30afd178632285e0972b17447b54b7589223cea3fdc2810ff52d6e1db8e828c1f121430743e5831a0f921dfc1231d950d3e1df834e851b18f41464b458f623a5259cc48d0879199e1a9866687931c141e44b0581aa30823c1c71b0f050bc61788b04965710741774b1b8a7e05242bd4acf81de21c6126804e902b14b42c7480f9e1e03bc0a188b90bfe3e3a3fcc2ab1f050bd6745869685e30bc417a44678b9a15da22dc5f708750bde3fc887085e339841788b5b050a0bd6567808317290bc61348ded051e0a441458b7517422d140e082f500522c6c2468e63173e10dc26882f1022a0182178c74b09060bcc17883ab107a362444288a50ac611a433242f59bda0a445d0828b168a09a41478b750382014c17b82f305ea0bc422d8207101e20543e58d890056119c3a58b9f1dc22ce41ff83a7022a04b408d8b1b165614fc6cf44679026228c727865e88b70bd4178845b08ce123421c85e3040e204c45186611c9f1ad45ca4ded81022b3a6f3c53f02aa15f26e9c1471c9d22e66e980491172012a6e9c037006a12547564d55831a35526d4c28306da0a9c12f4d558a8a051c0864d218b6e13bc24f858e99d30a7403741838306379a650c03712a630561b0872296f3064c4534183830630540418ca1011e36a4339c0331c89060e0c18d550ce632840438de696ef08bc10246738306355479980190122094c6d4418396f22ddc3398fc100c2328423680331e66060c7748dd31f4519ce7708ded003216ec23e8fc31a4214cc08a815719d213642ae887d1c6a006c0ba848d13ea10e4730870709d2132c7df8ca1006619cc03a4fbf81123efa7e1cfc719423f0c0a28fc91aa93f0e7e38fc29f93021c00c4fc79e2e355400c8eab012236a27e2c117117d098e32182629267045c4994fc39f823282337c4310a5a127c3e842a18a8a19ba084c10905413f0600c808900be3efe1428da89cbf131c27c4e338a5a397a34fc2a31c651a6634f84750d3106ae18581ab16d53dfe2d68f4310fa3dfa7dec09f0215216624f88588e4f0aac393474d8de21ca4329874c87271bc41c94e4d8e1602fc726421f843e19f416943938cb61ca41c9874c909b0d3437583890e521024426874c9f77020c642430b8dde0c2a1a7c34f0f671c1418c435b8f660d6c7254fb982c23eca7dbc3f70ded3ed6217893a9c5f38bc1034fb38eb215ea7d8c3510e12083418e4faf86aa0c6a7d6c3550dfe0c627d5cd890fbd3ea6243805a9e2f06240a28f1700c20074236807681b70fd4024804b01b60b0c0798225067d3e9e11582c49f4b1dec0cb85a29c6706043b78e331ead3e8e02480db044a3e861ae833e9f3f0624751430f861e09241074f198a7e3c623aec75d0dd13c7e29f81551e3d3e7619f82b706da097a78dc14d1e353c7e1b9810e80cb054478f8064862f0d4c18b4f9b86f2097a79ec47d1e793e6623e85bb09853e5e0198183038601d27cac4d90a4d3e4e23882649bb7376c2b04f9184ee016a776ceed09853aae1428eaa9f1f062c0ea41878146061c0864f8d86a20c5a7c5c28f1f13057402f4e7f862a083a702c2891cfd08e60a68e0483cf08e40f3820e9ef7027407580c685330a6431e8f7a9f0f1d2c31a8e308c0b176c3024f8587861d8a7c1c37304c50a36146881e9d57018c2368eaa9f0304d42d88f7f8a5a120c1604f7d80660b0c7744f7b83d20dcc132445988c6116413d86609ef307a412f496d92da33e27bbc0dd09f53dd606a8eb29ed33cfc02d4cf18e0613a24b6c49d1896125c6788b1d0e7d123e29c848e922f0084051891703590106020896c93eb123421b49b197020a6a484c3071211268601f84af089d250606a88ba927b122421e44438946110a49dc56d0e061d7a033c49102d2019a1d1c6b50d6236a21c8c39d07460e444fa43a592760e1c49c838312790e1e49d8387071a268a1cac2f9074a25044d78395127124ee49d89a1073226c24a0c3a5071e0e344a049b396220c1c59d43a585f60be44d989a1074a24ea7b3c2fb05f23da248ccf6712313dce7b989cf097e26fa7b9c4bd098227027a2cf4517f53dc67b889b9135e0e0c4d94f719ee226c41c789a29ee30e241cd89a09b1b20ec34e4667817e3632067c0d3019e008a32fc65f08be199a7b7cf6f153a)) (q (ReplayFast.packedGroup 6 0x45456e853300b616ec79f4c9785f20bfc0778c96a1433d0c54d8f5ea127151417d82ff21253c562588f14a0170be417f900aa13f052459640c781de031a84ec2fb05fe0514085509b891a42660a28060a12f09a47975093831a044a428c2fd05f62142022c0450045256617d82f912b2251a797c2fd05f63cba570c28f1cc12a9e199833105fa0bec12f82650c860b1254dc63d154d15d62ba809115352a9e17e82fb154d27e61cd838913f12a9e148826495373afc2ba803301122b822bac57521262a6c0418087045a2a9a84ac4690ac5424e3398574953715d4570808d045a2a6a848cf9300c5081e0148206a0ab0bf417d905482df0cc419a82fb05fe042c0b78e94850f0bf417d82871e5d39b617e82f91cd9423e122905892b325641c7894c8aeb3d0c2ba508d80723afa596c53f1d2915d657480871659004600580111b3d10962f184250ae9422e241889f10fa1984472855c9fb7027c1bb8fdaa0ff04d483f46c58f921f14390877b067d18ee0048fe88be717dc715443d891617cc362843d09be18ea844c47d1e7a21a47844295852a3982843c4d113e9338e09c8025090201443078e310fb2220c3e8886919c53a962408ea4974311fc5d08e03209d42161b983ce907f04b418382790e8620fa841c4851c213a962dd8ea50c1d06760ce8e78a09f120c82750418e82410241fc403107e197a840c13b20ff1d2c2b24da98bc622f24e6c0251b51224e43684c285ef130c17b89cc8fd3224c7e247cd8a6a1f343f4448f8966123a83ec1390c1e396c796507b85be012405e89f4a0f304947c8c0271f2141de22286771ea53eae27783071415224e7d58805900a224a00bc01710f928261838a08939b00a40969076932f26a44cb81fb139941de18380b0a0eb13bc53a507381aa13fa103c307040d38be09b83071c5e016a831c4ef02f23eac29a811b111622343fe885520c603fa838c76b150141be18b804ea0db038c293475d884e17440ef43b98c6a22f21d8c7550eb90436089810d07620ee4177480182aa1d9a26ec35901ed028626e80a1018908de11b8800a0d705bc0884243812e3c6211bc243046e0cfa80dc18b06de406a7cdc2a71f350f4e0a383d2a0d3020c03f8ccca0c7003442c49ab860e26aa595c12b026e31923adc2530d8a0a5c595463b852e19b43ad863a88cf14e40ad84669e8304f47a09062a0cf056420e81dea0cb19dc22250638e8a3c32340c17918ad10560778681082941863a28564992f050c06141f183e2034464b40c9876e032282fc61101d6093a5b6c04b16da013a3c0c7811c063cd282ec08d01063192063c2ff018d36a6095805a88231044518480b806e094c82d8283101636a417789531462107c36b8722a0b71c6438a862ea0b30be417e820ea0af0a9c20882e89e33055478c4f8385063e0a82ac2ab1dd53e0e78d84771f05100e3a1840307590ad621386c705693fb636786d90e2e3fb2829c13d024a349a828c6c705dd226608a8e308f031d0c44c46df8c12381c7a4869705ea13ec36f8780a09f1d0444c504d8506202a825c16107a1412600f8048a08f39642b150458072114a821c2471cfd1a062ff8680a08318d4352865c8e6b1cd41e8503f98ae047c622503d84f609f463b503b85f20bec1e6503988d2156a81bc6a50c6a40ca4f2c15b13c940d67208500a0671d0c09b8e30a063171c35884c29d4b3a9426148998d4a2262817c13700b540b638a87170f8d3c8e0c6814706e63c8a815d02b03bd0bae15582eaa05703440ed502989de205234cc73d0ed21f12021c6c7095a18240218f490d3208fa813c6350d4e198a7d2c6350d4e1982021c6c700853ac62f186648b3f11b42cf4e8181de3a026f6c13d1bd90bae14182ea912338cc6584043895a1824448862f1e92010c390833f0d330acc3bc869889cb1d042724957862a3e920b2c26712ae0592083c25504823ac403a82b7020e3dee27c86d5098e3f747bd8159063140961268ec8a04717f43165021894a3eaa80fc5b71fb1407609e8018a03705247c7457982b615e21a7c34f01953cee0a4853f1e75406609c87411c61405e08f88bca02b00cc71c40c785f2031a809c08b1acd40461368d90a01f191c130500d811a350a188c3110195402e0ab80c2a01300cc03a50079d86197a802ce030985400e24a88a7008d400602a85331cdd3ffe139874b0cbd3ff64538495009d3fee3a581290ac13c2624c8f089ff30f5412c83d09fef0fac2154ff58c6a12843e84ff38c6a128442d4ff184e61d2c7374fef851e20ea7cec09d1f393fa602a8fe8913318d4331483991321ba20a5c14b10713fb63b287c08d4312d438b8719057e190c3504feb8a5a34827f4c5331b3d092e12584c29fcf028c0114fe585f20bf41094fe3892e12646d74fe18b8636fa7efc30713493f76075809d01893f6e0a681109fb313bc7d54fd781a20cfa73fc1e91cfd041e075809d01c1035e06b81069cff0a2473f4fd585123bea0ccceb5033211427e9cf430e7d0c4e12483129fa30fdc1f587c2807f12bc01f481d84e620723e7c1170f9d3f362998fcc9cdf18d43548e6e907f20fc4544fcf802a02da7e6c11d0ab93f2e09680188ecf034405187669f9321f47c04fc183d23f02125cd9f10cd08ee11d824a9f8f054c29f857c9f8702445fd4fc186e60a2412f43138626) (ReplayFast.packedGroup 6 0x1dc0fa8ce081f301ac603807719c203e40fac52d1cc6371207cc07719c203e46de810788fa39546e240f9820e222c6de80f91a8e021c6498ea302ea348207cc06b01f2301a083c87f00d6301c03b8ce11caa27d46e284d10d3608c207cc07716023382035cdbd0f6610fc2c0807719c22d845b28e8d006603bc3b0806b020d01de6de8d87180e2d8c5b08b6500ee29c43d9407780ee371407c8dcb03ea36cc2778457091210dc26d84f91ba2231c6e786c907171a9c52741f581f201dc6e28489086e376421c41ab83021f3207ccd87180e38b45b140779b7a13646c38c07090a07d45b1807704622d7a03bc0f91a32361c603848500a22d8c43e8e591c8221b40418c9300663f4c455818900ee36cc7f18dcb096a115c277866f1ea641946e840f983ea361c603802516c614cc04c84d91b7a16ec39f887d1102221c0418e350fe621dc3f18c93077e02dc3078fd311560e2c6d98dcb08ae13bc07c81ab0a49361e5b18ee105be426c6e281151a3214cc6de873f13ea13445b1909b1a32026416f815d03060454246806311021fcc1458dfb1b0d3b2e2778ebd8036201440a4e8d811a351a5b1ce8d16c53a4603d8c929d1b36f46a380a91d1a021c64984b51ef93a366de8dd105be04547308269091a351c0438c93118e3bc421c80331e6627d46e78d870bc6012411784d100522e4407188f991461fcc40988f9016539e67018b909cef18fc7854e73810e36f271dce91180d38b64558e9119252d8e6a38c07011a36f25afc0831b9622ac649482991561ece0418c9283eb048c09781391a32351c84d8c0681f310c407c8c93010e00b40418c071a8e0b7c730811502ba09a40c181f50e961d3a0facd4716023384246853316c62d7c39f8307013200a402a888510fa220440b883d1c6a1f2c3f983ab075a006c0f181f507c20d24206817d105103e607c854b0f66351c0468c071be700cc16f8e6120f60a3c0b647b38862231c23e8dcf0f66301c013812704f6016c01987d91fd21ce46e847b39b9e14cc02a848d05be39840ae826903061d2c03d8dd11b3e227c426474f8522373a388c89d11651b2e1a887b2881f1d3c365875084371c441a4821b1ced102e1e3820b1f590c862078321081537c623984750e7537be3778e8d16d537ae4628b6a9bd31e247398e3b148137960ca8f510c8a2fe26ecc03911c6012c73e8dd78c3241126d2c4d10ab5119e24484669aa300e4026474791561d1a3c4c7690f11347e3c88f3e89f71e4427d414f8912053a673c48320813276242907c98230a0c82b4b9188fe3e92426c47f204d1fe623e8f088e571214765469387b221322cac4a90d25066e04f819a87c70f8c39544cf8c861fe206ec0dd0b29036606c84ce966715d45994b7395962e42279c05509e523a623e8f7e808301047164195803230442468195193a02244988da48e7f11f42dd88e8832b304416f8115091a2dcc39f8673006637646d28431092e02446a88ee11cd6426c0ca8deb19ce347c44b847d0b763cb402a85330132115c277887d1cb21f4471a8e4110da03fc22284c302ea19dc7518df2982330447b0808f0ce6369210bc5f7049a10ec10b8e4d0099368e21b84390e0e13a26a7c1810a6a16cc2214d1d8b563e52672c04f019a218410580c2833300e40cc4c9b88623fd2607c4b11da12dc60cf83791cf129c60198ebd1129225e00c8897181e29c46d186730106326a538c019112e023c607460b807209342fb804d087210ec236860a912f225c2498dee912f379464d86731b4629c400c8b7108fe1cfc16f8dd7022a10c40488d4f1dc22c0484d8de919ca34742dd84d90a663fa444b4de5803208b47aa4a719be2006424680e919360224538407b896a01ea371c6351bca38f21c8c63507211b4e21c85e3086e1994268909482131b8c36984e880f71ce432182bf003e11e403d81091dd529c64988da28b3b3d242ce45958b2a16723fcc2830ff1248652489210a4629c2808c2752021207e144881ea14303bc0ac81d49cbb04e472e860e8e6f1cdc34b5017827a3e427edc5330b560604221491d803a012a322c64512392a5e71d8e73148738ec54b47898f1239cc71d8f3e8f131e343ca878914853dee1fa82c4952f1e7454b4e3b8f461e4471d4f3f8f1a1e1c51f4e3b8f362a5227dc7870f1e28da19ac3350dce13ea2a4c5491fb5053e04f814f09c638ec064c0c91bcd3cde773885e9c6f12ac676c03908a2186402542a985520a6a233c4e308cd2e0e0b1806093cb18d424186a9103925360c68f368677173c19d494599da3c2a22ac48508a9059e2fd86648193059c04f80c91c6d118627189e48887129c277846108851e867bd84fe874b1bf426384e8870f0e941c387a1128a0e144a347a1872e0e2c4a647938f421e4c51a879515191e4e3c987a714891e863d187a10f1a28e2069c0d101a601da184c53906122e0c4274f0b89123c2a03cc07907ea01da671cb6900991cae3958366960f1bf439140c7818e020c5728add848e39b2063c0831596031c3538b06818f2b2c13d80831e7e15d40638253054a2b645788431092e338c57e8489213e38a480b8adc9e7f18d4583d055160d031e2ba82ff05f23db457e8027159609ec23f80ef192e031c79f80c2960312347354acb9e864284580808901062d5c1168acaa1430a1c8504f3f89a2))) (q (q (ReplayFast.packedGroup 6 0x2c4c02a85330e96207473788a511e6396402e87570ac50e562ba83950f7222a40ac808f156522a62ba885185f20bfc72947b9960215d21cac575072a1ee442843958aea0e543dc808f15851ee6077900a872b2b2c31a86e10dae19241c0876508fe1d2c40e889f011e0e5456586490aea055c0a18aa31fd22564479463b86621a8c5ae8b4d0aea2b2c23f86490c6a1b2455387b9162223dc44f88a902b6055c0a18b51155e2c8c31d8dec91ef198c330874b0bc63abc5a848a9969a15d417c82ff1eda0e0456586490dc21b5c3b28395872a39b416f829a8f731a8c1988b4d159619243648aa707022d7437086d705f202a43dc88a916a21d943a5813b129639b44d948a9959618d42ba8ee1165a2c8c09083811596192417c8aaf117a00942f18e310e7a26c41ca47b981521a8c1988b4d159619243648aa707022d7431a847f0aea0bf417d82f9022a22a45a885d1213e057c4ff8b23155e026445e80250bc638c402d82110e7a1f7459d89b31ee21fcc4cb80b70f72144c4d648a981520e0456586490aea1b8436b82f90a961d2c3b2884d113e22a43f1860f155e05145918fe911ee23cc14589b2954f2d342ba80d31ece10845a88aa7022a05740a38159155e2c8c58885330c1e1f7c72c873e954f0bec17c83cd051e28567a18f5e93ff04545a68acb0c6a19242ba82f902b6057c5888aaf053622f42f18b8092b339b414d4851811e2b423f3c6d70dce3b8427446bd90a22a9a34dcf431eb90e8e2ba8b33010a0e367a18af686630cc41268e6c86631afc35e86c10d4631cc7a1896907460cc45cd808916150cc65b986e10dae1f9c5728af70aea3b843af8afd0e823e2c198832705f60be42158aed080227fc50a8307071a1a6c56c47e796e61b8436b8089010a2cfc5998ee10ebe2e243a0832705fa0bec17c8eeb1f163fdc00c840113fe2854183838d162a1a6e0ab895887472dcc17e82fb00d62ba45a58b4d00a61274016857508fe3b845a887410b822d4c2348eeb1f160a741d18c9300de1f9c43f869b0ac1324e2ba849d02ea427459181290ac239644368c8588ae130a5a9c4310cc6227c33787d116a614cc8498b2298e71b044288f5e96c7381c2388641086e10e42638dfe965f2cbc5b14b499a822d2469f4c07810e2eaa5fcc6211c7d2ef65fc8bbd20d230ea5fccbf91746021c5e34bf9a0d202346224b65996e2eec0468c72965f2d94597808f166d2dbe36e84e887db0fb41f5900896cb022c0468b4e83df07bc0114b6395522ac40488ac096c32f84611808717650f8604583e096bf0234047808318c50f860468db486d30f841b449778032034c0488976969316c42d68d3c941f35946a0808918d925ee69f8d63011231aa4bbc0d3003202246324975844e308a4b9c0d3027a04a45e748bf88da11bc2d1478d8f1a1e643c3897491434174450445188da1142449c2811ef11e364b989770f1a25ea3fcc1c91c9d154e2a98d628cf7309c1f1c087176d042e835810a8553023c00c422797fe02245d94223844e088a12dc83107c5092e23f824a81a700641d18bf904b634e406988ab1f75034e1d18bf90032020c6428033202a225c12d8d39009216cc1d18fd31b3a41cc277845701a6072c4638075055237944de46779fd2227c5c843a384b634e4580848d1dc20e8c6ce80391b4610dc21c804b098e375a1d1c67b190a096c69c8ee11b42426c685853300aa2c0466a82df022a10c42518747112e006423e85bb08ae1cfc43e8e591c821f44436857f0c66130c2fe86a30cee369c25886970eee0e8c46381948e8f128c0c085ab1d9519ee12d8d391dc2368484d8d0b0a662c0466a82df022a12344558747112e367400c84ef093e16b422b873f1d7a21f472c81751c8221cc4368ea3088a16343fc867b1b4d165e02780cd0b2e3392406ce371bb120160d3898e84b7096c68d8bf884b7006412d80871909096e00c85c91126368416f81531a1612247e98d9d092e096c44b88bf100a3f6212dce611126368429c84b31bee096c40648939126006247ec48316dd224e0d8854b010e32140468bf9141e3f4c6ce849705be045401985c308fa2d245a38f33007a27d4713907b1b4e134430c816d1a4a225c2ea84b911fa295443e8e590cde19dc4494a0f9fa6115c6ce4581891a16024cac5bd0e8211524c3c7411e1922fe76980611cc6342c08a88bf19a9034e5269073009100f625a8033007a0124025807901a63e82450cbdb010e2eb2131c2ab04c520a610586ca8447088c01147cd8dda1c7a3c1cea70f0613e426681128f670a2c450847100c51d3e11282c4841338ac65742038ef60fd42d140078412001c10145a5893e418a2c0ce6913e914962928a37036e2652292c1bf0372261a1dfc4e71671059e5078383146d058e43f8ea102cd041e82388a481f3120c07c407782c60a3c2d2406b9b7a01ac246810700ee33847318e6b1bc60b7c7308b831b8a351c68c811504d2060c29985c3118e373c3a58561110a1a3c42680871d223742035cc0700d6372c6de808d1052351a0fac191032e08ea083c077020e3382035c07719c207d46a38b0100d638ec64941f580d639cc649406b80d63f4c6d940f98a5a326c7e4406b9b7a01ac603848d03ea03e46e8843100ee33847318dd51cc20b7c5c18dc51a3204540c1805511d21d3a0fac06b180e) (ReplayFast.packedGroup 6 0x2ca45938a710aef020462b438b826e07bc00c86d70256047c11b841d16522c9c08a848908721b9441585f3117210dc2f785f50cce136c374837186e20f420f7c6d70256047c11b813701520454240838b058e19cc12f808318a62b7c20e84890dfa14e42e68d610aee077c0ed902b09b603d40cb83b1014e28c40f784948dfb19cc2448adf022a316c11e8c550dfa094c21c86e11c8a122c41585f50ba2328237ec6a308ae3d4c4338e4110b200ac72246e589121b842b684368bbf122421b84db09c210e401c84730a7a113484685df0dd11b862448439086e17bc2fa84db0ad60ec42bd438b918e1b5c095811f046e020c0478c5104be345459280331156344c2448fd31a1a115c2778439086e0124025803d0c3222dc310838b1a2d063e0c78b788daf04e408f8d27011e3444339808318b1113638d871908991af65468a8f0f3628e233fc56b09b618fc6fb41ad865a0ca40d640af815e0c3233cc67913721e1c4db46798f221e2c4eb464993b626ec3cd89d88193122427180c88b330a3c03343eb84f20c1c0148b910d0a02da1f4c3e907d63baa1a3c62100950c5e1a38dee859716647bb423581760c5a10cc219059608d231ec52d094a3be22fcc5391f71122e36082530fe20a1a22fc26f01a50de61bc82a704ce11dc08943698e520da2154ce9d18c50a662a187731be2168a0b8c21502e22f9210ac275042a023c6b3409d9cfe027411d4215842a09b40478d32851b0a344bc879712d50a363c887a512dd0856134827105520a6410a42379a0208dc134845f19fa023c7308bcc842b18f4245828d03d217e410a463b88fa3a4c2614463892e13bc2d9858e846f118c6828d0108be33f424982368b5f0a7413345838a5a120c19287410b5e1cbc452446388c6340422f8cfd0112313c7e9845719fd118e68084631a0e117c67e8b21163e00f431d446388c62f3424684390bc627d43248cff0862117c67e86a9094219e46278f3300663b7468086210c3201247be847f172223fc45b84b3113e1a3c6cf8a4f1a0621bc2c184c28cf3117c67e80891a01192622f8cfd1fa6340431dc089189d118e22f8cfd011e340222fcd010ce6313c041822d1799111606780f6877b107c3e04237811e2f32051c0a3046d0e8e1d182d705aa25521d1c93705b224d20d9c34d03663aa214fc3f5053d0e561fa8fd6871b1bf460a422384460132199c6ff1f5d0cc637f83550639037e06f8f5a85ff0ef477142fd8e96213217cc4ef08d2117c23184570b660be4447858d0cf219fc7a98ee708890be622b84ef08be118c42b886d20ed0a1e1438037006a3ff2143c0490096090424a42858c6a12a4432425f82be031e063825f1d2e15d212fc25f050a031c3398af705f22e242428051004e0bf459381270a660a1c82a908d16e62e5c5bd827b06610bf657b8c9705f90be617c82ff1eda0bf603f8b32818f0a140638b15004a2b744638253167e2dcc13d8487009e0bf40718019060e04dc02d87dd0fe602c405c801509a23ae471742fd80ba0c9c17e8e45211a202a063c2850ce6423406343319936108a17dc5e3000d0a16142822d15790a1611682850aea0e5456e857515562b2c1298e97153e0bec353905515a10bee22b805d05f2280c4ce830703f22acc14189c082bf057c59d82fb0f6628520afca1502be0a3c5a38a9b16ae07cc02e86e10dae0be42468b4d0aea3b847358b510eca26cc3a58a11097e2812171c789152e291a0afc15f1cc22aba0afc057142901760af833300ba0cc459d405d8666057c5a6857505c62d5c02e826904f609e455780d302ba1af481d84210d910cce02e82691e5e0ccc198805d04d22dcc137827315562cf459f8f890ae90cce198805d04ea09b484b8b4286630174134824d20b10b8e84b805c82bf0a1c0af4285a11a2ada0afcb7302be017413482fd05f60a1459f827b157a3e4c49842858d8e2dcc0af805d04d215d41428e6105c609ec13e8b3c85c72aac13c8ab2850b1074142415f80ba09a4847405d80ba19cc0af42858dc21b5c17d82f9079e0f340b0875e82bf0cc402e815f157a0a14198815f157a0bf417d909082bf0cc457b805d02be097e56e8b3e82bf057c02e828716e618d435182fd05f60be4013833300320a0c12f82e3079e0f3439e88988667009c0af863500ba1a8c17c82ff1bda2e2403f8b331eda2c5481986c717350cc602e83a3211a031c02e8acb211a2adc19883330dca184c23f815f0dae0c9c36382530e462b5431684571e6a178c73c40c7818e020c22b8af082bf017417e82fb02be0cc45cb805d1e860e3456883a38aea0e562468b010fce10da1c6c0c70096115c01c8b8682bf0b84173825e828b2c1421b405d80ba3d0c7af86211c4d017631d805d02be15d405481450d35057e1c6863b00ba0e8c03480a91ebe05163f389f480bb18ec02e8b151e863d7c58083a280bb18ec19886a30aea2b2c32486c900ba05140ad815f0ead05161988acb0c921b24351863b00ba22a42ba808f1dc22a7a02ec395163a25b402e81450eaf023c54f41458aea0bec17c81451626108414783cc828b2b2c31a8b190c9211fc2ba86e10dae0e043a5881d0eca227c0a28129161e3c5c0448ad8828b2b2c47588ed1fd2367c587852b1d29017656586351632192423f85750dc21b5c08a808f153e05140ae8b0f0eca)) (q (ReplayFast.packedGroup 6 0xf7453389e9131a0b840e3896300b2017c5f541058ade07ea056ca27007629a404d80af138a02b40828847118606dc503862116d61e8c53341b7807629a451380af138a02b404d8105108e20940db8845100e06c41a887091f6202a40ac896300b2050409f80dd1496156453583b7142e03ee07d898d0396146c48f40dd8cce037448f41c58936092a0dbc1f3041a0c2c503410583620c843d1862114cd02b61cf81ff14d500ee057809b144e00ec0e289c5020a29ac1cf835f03621bc432d80ad14962c1c3c2861d0642298442385db108217a2056c9c5020a29ac32d85e3073e06c43128a670cda1e740ca8321108e2114412887b015a0e4c2078a07142e15641da8962820b0d7c3d88e4a807702bc4e2809b144e06c452e803b0c4a188c52f81b7131a082c1c2839d142e258c08283f105fd082e533865714ba130451387a7013606c41908849116a1aea0ffc381072e281c10686ca807729741af89c5144e29ac3cf839f0642211c422882510f600ec0e2c62314bd00ee1cf879f0c060e4c32d8a07142e103c37f85570aa2258c52583b5007502be04d8a270416299c0ff8a69015e29743d384c1038a29ac3e2821900d6188c397829714be194c70f41c58416299c513809b03fe29a40578a5d09821e9c1af871504be06c42058a070686094442488b5038a1cbc1e581df03b60e544f4861d0d7219f453041c58816281c1cc8963038a263431181b6815f0d7c05787850f3a392c53540af8362088453582190642087c42340ad8dea0d0c05680ae84330d7c1c0839b0432281a10fc62314be194c378861d14c22274420821f0bd627a40f9829d06420e041cd8fad140d0a76422887b04b2285c1c4874c8443102c5a287b1140e247c0358623068a0b7430e8a5f04a227a45308847113a087a0ffc20b14ce026c51381b1069a1e8c14e81ff04a2281c42386ef04410a765138a670f460d3438e81b114d61f04375806b05ba27a41a088470443230c38f420b944e06c41058a5d0c4a29a41a687a504a2211c461840c8417289c1fd82e70136289c1108a0706a2082c0ff8a6b0c4a29a43cd829d1496146c48f81cf0396258c4c683a10366034c42183b310620da450b425186820d24128429d8e16199c18c891f078a03760ea80dd0a1e294a110c2210dde0dfa110c09b144e06c4173822114d60e6c14e87850f6e29a46f58320815f02bc48f82d3839e258a14ec06b0f360dfa110c7b50cd208841c083cb0776258c50b83d9053908863b180d30ae20e644b1421d8a36292a04dca2705b2299c16a899f059a27a416889c507f60d5c34e8a5d07fa10043c282c70c4a188430d8a6914c21e6c5358259142e026c50381ff878e20a204dc2f314be1bb433485db0e1a24044818365149615b449d8725085e02a418686c91042209c33a889b10621f5c44482d30c02236404d85370bda088410e84ed03fe1f4c26243658dda146c48f81cf0396258c4c680fb015e2084418836486af0d5c42388c3144e0b544cf82d914ce1036312862114d2101e3e68a5e86af289c16689e905aa267c16889c505b2299c0d8835707f70d341bfc62514d10d5e1a48259142d0d261ec840907020e0c1c48a07105229aa1a0c2cd07b610320e2c381038a289c1c1839b142e0dfc5354323923e148452e42e5839a3c9214ec405108e209418680af0152292c2b68fb4848f0d5c172842883f7143c0ddc4e9098e294a0dbca670f4e0b640ba81fb133e0d240dd8849116a06dc02741fb82ea297c53384c10f4e0b6412381bb109222d435d86530cae29ac0fd89c4848f299c3d38a5f09820b6430e8a610e2227a41af81bf053a22740ba85a907f60c8c1a1834b0c0a281c48f843f0dfe091c2d08941160a1c8c2668a4b0f8a168c1e48e0912c6076c2a9429d8f4e211c459832103761aec1c0834106860d2432b8a07133e271410cc6ff04160c620dbca5f0b52299c26087a705b21aec329865714d627140fd862b0bfa06dc45f843883f716a40df8a6709821e9c16c83fb0c3a102c5308a070e2227a412c82dd142e34f41c181db07961cba0dbc5a914ce13043d3898d036e0f741fd89011206267c1a4840d108e212440c88b50d761ae432986570c96195453589c503f6076c6b28d3d0b121614176882d053a22c434341fb86920f241e58a07003207ec1c1821904a3285c12c89e8848f297c2d48a6709821e9c4c681b707f618ac313835f044a1d5c12f81db04a2294c2c38e1b1b6e1f1416e8247079227146ca81fd140d094638a8a670f4e16a41fd80d504a20cfc36a83ef0e46285c3e283c9140e101c1c188470e5e20941e5860313891d5e1298d3c8e2319f410f87110d711cbe5338a5d0982006234ec7a505aa29a4312899e84571a5c115869c8d3f39245bf45c58b8a418233cc0990d3d192633c86488dfb227c43a85948dcb14cc0948279200e15821cac22507291b5e2f190068aef3abc73887db11a50e2e2e886c70f9107be2e88fb2823f07bc08f813700322ca459386d7025608dc08a838b1a5e1744370438b83de047c1c58d0f025608dc37288ab0aed1b963c281ef023e0e2c687813700322ca459386d7025608dc05481151a52122446384390dc210dc69585e309b6121c13a86b30dca34b436484a50ed6020471e903f113e00cc7e988750092348c27c895103a613bc1668a2c8dcb) (ReplayFast.packedGroup 6 0x5a461d823712ee026422b828b18c238a42a68c710c863c2c5078f5310d2219c4088e410a1d153684383ea85ab3984147897b18c6124c63786b505be04547308269091a25dc3a5828b18c238a432f88a3114a204c6c4854d1baa30ec183800705aa0eb22a6ce2912ee25ec63186b508fe08dc2dd84068a6f05b469d808918cd148627085f516710f6e1ed8d448a37115c6a7450f98ca38a43218f0b18da216400782071caa30ea22fc55d08171eec05b43f58d6a09cc28d42c58a663fc20d2c3f5034a0b120b6ceab01d2117c730828f02da34ec6a4850f08163562287c6b505be045473082690a1e146e3a5814082db39840b6840b9cc608d601980491d660b0c0678257201105b622f8e61051e0a2c28d803305be12340b68dd5046a34943538e61051e0b7c08a8269091a11fc21c89f50bc613445c888a51cb214843a58141081614b46b645219a4a08c444b42358d4e35346678d35060e00cc11a451b80660b7c08a8e6104d235146b88d530d6a1d2c0b68d251aea14b40a045138922018c259880888bf123473082df09260a3c1458d5d1a86117c0ca8d370066144c7318cd1060e08d622b84390092012c11a86211405144e2498d4308be35742468df31ade34946b985ad006610e402585d50c42115c52b416d85be41ec0b6450f8a6614b411b8d251ab5141e44087f3000901ee147807a89db035421444e584f609e45ed44cd8bc63efa262c5391dfd117e35a86af1aed0b0609e82c088531d2c23f866309fa40121a8c09f00450c763858351063910563f98fce881f1c1c3de41638906058a206cae101a61d2c09a848d00c636dc13481c10b86102c03d8dc88817120c5c888a51cb2421c2b244078e961b92202c30707fb3f3c10343d5810e323205cc0b907aa28d42828a2e87ab14742858a2a817328945108507143d02d62b7856d07a9001605c8005016908361a8820d0e110fee24484b303f50fc6012811f00b50f6e3218f0a879310c42968e0a843f14e410f43c58106321a1ddc4210f910ede13c845e876b0cb46af43b3999600621d0c8a70c6108a6114849482e309cc0b8439f9ede2bac5588083169d0e762aa854d10b50e660418c74872f1a9c602436787b220cc1b343958e2a1c5c3e04393810a02045ef438597fa01fc69e43678e520f641c48366844b08947bd434180520d021bfc8510829082e35b820a83df05840f743698b9617e21b2c69b04bd0d7e2418986861f1e541874357893e407a179c02505e50d361ac87f8859713341654349a05a1b121a2c4ad0dbd0d0e29688e8868309dc717432b804a4062191c47f0f010c6e2418ec48633416c4a9430f8d46290a186c4851cb90c2e09788ee8613172c18442ff890641fa179c27d206d0b9e38a8fec85c3120c27242dd89062072169c4311fe50b4664b880e853b060411b429786be392a13fc32b1cc909861308b650ce601ac048808f17d10986041808717d10946385831e84030054100424b810232da124c039006a22ea11dc039089d08866118be116c202443398bfe843f11bc2a08da2843b3cdc7a9421997aa2f1c0918c22841f28cc16689f084171ac43558dcc83ff04dc7c841fb8a72138426d869e838f14cc091873e837716dc2d241b7822200841334141890627d471384d10bc6401c2b1413f857a190c133826106da0a6a082cea110fe11fc2e0874120721db207dc1e905120c3a06ec7330ec9035669f85bb1a7902ee124804f1c7e0d4c10740ad806a3f9a04dccd902b636d202cc66b0d2100ee534809b140e29740568a5d0a26292c02c8513149602fc2838a5306ba035401d80f6813729a45138a5d0f4a2dac5138a5d11961f54534809b0f4a02ec0df8320817729a41a6809b11961f543d281bf08120f6c1ec89e9142e096416889c481370e641cd8963013629aa057c5731cf5026e2908513123e292c28380bd0ae61c0c0dd40598a0e294c0258039160900ee04d8a27036202bc4e2803b14d20d3402c8a5d0f4a037450380bb12c6077c1ce8321108e230c2898a4b0cce083420340dd8f4a0e5c1908847104a180c289852114be292c48f850714a6203458240bb807629a4513805914ba1e9405789c5036203741e480bb14d61f0c7d8839f14be060c32d83b50d26285a06ec03b14d2016419140ad8a42247a02cc03b14d202bc4e2809b144e06c40568a5f00b2073c0e3891f131a03741c08397070a0e7c5038a1714d60d4439985710e0a1d9418d814316b503761ee834d080a211c4128603140e037428d8a4b0e16041206ec0c10439016606e8a27007629a41a680af138a026c12f81b112c6017c1ce805901f60c8420287a30f360f5c1ed83dd07b2299c53589e9131a285c17081cb01a62ac448f83b7140e02ac5e08e8b047503ee1ce81f31092206c13f40dd807629a40568a5f0dda02bc4e2809b144e06c40db8a0701ba1c2c3828a4b14d61e6c1cf865b0642211443d851b0ea2247c2ac82d281bb06dc5038351007629a405789c50136289c0d88319063a0e04054815912c6016407d8a17076e29ac3cd8321108a201c06e81410ab2292a07dc0af138a06dc503835106320c740ac896300b202a41c0803b14d2289c1a6809b03620f642028845100e037409f80fb149506de0568a5f144e00ec534834d015e271404d81b1072e180c0fe8823108a0c8420287a307b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaa40b6c16d16be0244603438393f228441c18a1c8d271a4c00c47018e02308c09d8bc68e0304f409b8cf28d27414c3498c22861f1e4c73a8a850f2228ca171c78905c637a4187879914891bfe2e3806a87f30fe478846f588661c02378ce55178d1bbe0ba8d8e8ddb023406a4385812202345fd42a9870a3774154452781ce149a375c6230f811b96043808d175d1b7e04380d48daf02046224201860e04dc100457d8afa2df236ac27704da034a1e2c3c51e4e36aa1e2c3c5175e02245fd43c5811e0f1224ec499093a329a2becab901062bca29dc5d314ad135e0c0801a88c30a8462b420d81de3abc271815b08c2083406544d389ae134c4314415860e07fc1a084150fb913e672f84f90a7615f2205c4d908151b2e0e38c508d8b0a8435dc53318ad0bee11782fa825304a43b7468d890a14cc0938f68857f0afc346873910763b52100c201016d1ae604880d4870b0e4c1c2469f978e020466c469d892a20aa34dc027004a334a349c12917a90a760bd829c8d23047c0928cc681bf037c27f46898542343a343c09f028621822d7c3630b5d19f613e827501a519c62fb8ec68cdb3e6c51883508cd70c540ac80c28a8313ac1d28540842f17dc10b429f8a923bf433840a181de0282070c0ef12ad027618a81e90c860a2440f80fb1c0a079c1b682b9053e28c404e80cf01be038232dc673006607a47518fd51df6196c01146698e1e1c4c46a465b81ae1ea232bc5331ff519560a38377021d194e08e853305c119063398bb88c5b19cc64146078ce6327a302c18b06f1180e04c8121016d180623f847d185917e62e88489029214fc781857b09b61d4c2f086e88bdb1a9c3558c388bd7125474345e98ce631fa262c253182222e2245c0e306f70c1c09b800483231b04163825f04a6416c245416586f60592050c4c5109e056c0508191117503ce0ac80f280f300cc03c436787120d9a2edc8c7176d01e603c82868b970aec0c9c19320111716750887f0e960b7409d9094896b122425a8437087213842f7867e8b4b17f434b45a388ae27022a0d0230891140e23785411bfe10e2182c26f0a0620bc18285e70466001a2c8c7530af5162629983f48b0f1dcc6ff45858a6605022c0c673190115c62e180d48ad300cc7a1848d087217d44fa8f33009213a412a80ed1f2e1b7415b45678d8e3bba2acc6731879155e32182ab181d0fbe1f782868aab12c42a1864108f1154e4638c328a9b0df439d407b892201ea29bc6e107620ddc2eb87711be101ee03d80628a1f187417a88a680cf09a403383b6848f0fb412343978d6a0e5a276c721088912e609784b889cb190c2588e491cae11e2159c4b11c920aca1edc02904d60f6a25dc015040d111e3a5848d13ea10e4202c4d10bc612ec17f42fd84f20bf21f4c74b1de50f6e0968404879312c47a68ed8877f37fc59c83bf14750c46183800485db04d42e240f39fba0cfc0798310856712c47a58e5108f103de02a8d4a81ab035406d8bdd01ee19cc0418c66842f1a2410b4261887210ec315846d09be139c30388388423159c2c8868c81ef035406d8bdd011e34ea06dc0db0aea03dc360825320b6391c722804f021a28c41ac8568821b0acc1f482ec81ef036c06a85750ce6094c4638e471c8a2474027802b006a0844223808318de31c45718c610d4e18d4013827b021a31ac2448e551c5610dc7148bbd01ee17d42f784db117a2cac19486e9033f045408f83770215043622b86350d4e020c571848100a2094c48e8497086215d42dd83c91bda3a945d08eed18da22845de82610a5614cc5b686c7046e067c086421184a617dc10883db0875111e06a80db17ce115c4638be508fe2aa47228037006a094c0278e47092e15d45eb844717c2122472a8e2b086e03dc2f185f50bde136c1b086e906321b1c5f4903110d23a845c8826909ca25fc1ba8264888f035406d8be70ce62e9c22b88c717ca11fc02986350d4e2aa47228037006a00ac129804f092e10c42ba85bb07923e647768be310d2219c2998ea11c8208dc22385fd07d603dc1b083190c5a1b1c2f18ce717d10fae5b88b6c87b7084c1498e4c81b70f6c5af80e907b6036c5af41458b4222fc0a240db87b603542ba84ed165e023c6a286a708ae00cc06d804b08da12cc21c843707d63502276c3db011e231c6a143fd8bee093471c8871087638fc5b480bf06a611121edc0d502da035401983db17b21ad455485750096115c06d846d096610e421b8be307d7397c3108ece87b703544638be485ab107c82842919d0a08da147cf8d20dd05b65af8bd901122e9a06ac22d01a9040e1298581009d03560b685371cc20b7c08a82d5011203547318ed302d2332411b89770132115c6a78d4105220a2c6a18d3107b6123421c89f50bc613441f540d59cc20a3c4bd847d01120b7c08a8e6104d212344bb82910516350c698874b01aa3754664850f00520c1c08184c10aca22144408439102e1fcc2f183fc820725ec3a5847d020612f421c86d70ac9040e4bd8089092e13b46a281030a9913b631a84ec81ab11f40298115092e10c411b853301aa115c7ed85611a8221f472c8e411fd21f44436857f1a8a18cc81884c30bfa12c403586a31bc115365078b490a5a18ea287c4d919910b5629b82df022a3984134848d02da318c2498c6f08fe1ad416a8e631da6) (ReplayFast.packedGroup 6 0x11b430b89f2859b00e4311861d08a210e204ac095059a08ec2368792859b02541668e7d086e10ec2368cec859b238c04a425b810232ba112c0810367311464e8cae812b02543d480cf03620f540d98715044a2af45f88c17176230ac27787210a1e293c4e5829b07021084516834b124a03bc1988bc714160c0c14382cd07ae0db44f6840914320fdc421825b15010d2e28f834b14ea1ec43d68a7f15020d9c1ef8f131432210c12c88d713da0a8c379450f8e2a41cc72f84ff08760ce43118610844b06cc38a80950f52033c1ea840d044a03bc1988365078a020414384ef196e311420b89cb193a0a6c657836d0eb2412a112c3d5019e1ea40d98715081a0254024804f006e00d412a8623087210ec715846d08e22c1c1b283c501023b0428784ef195e28b44e58c9d059a0a6c62289ed044a4282206c33509fe0ce414341b38f52033c1ea840d182e30ac277879920e6293c4e58a7d0a3a0a6c28b8a750702108453681cf039628b4333896713221ed446281b28f330c5c72f84ff086e248419684890f421ca661184d9178d103604a87a9019e0f5420680ef20e60f140408cb7188a13bc64e8a4f14fa32bc28e85d114e91036024803509fe0f142778317949e24942918a7c812b1ea406781b107aa01a47a18fd300663a6c024804b20e610342448e2b0bde17d43118fb10e5213bc3da831711921fac04a47299bfa2df42b58798862f293c4e58a7d14160a6c28e838102c229d418b896703963c7c08f440d8066012407680f51d363f4c7a187a9081a16ac39484ef139629d414d81d3039e072c774900908da0adc36e8437041e33c47fc440d8066012c7a18b8b0819033e06785f7049a10ec3188e3910e238fc5b48361017e1112075cd631bea16dc83a40cf8a8603ac24484371c5639543d48f430066177c72f804900960b0c75986232012033c12b89d31382142c4e547b594fa2dac505420f8cce0c7402640eb81d6358c1f08c2281d71ea41ea85d50b56273c2a18365165e00cc11a804900963ad407588a7056e0fb410747a984de09d45f84729982e404439445919eea3ada2a9ce7d08750f562c883d50aa616243ce8daf08ae1e967708dbf1b8e2c047c58ef119b6225c6c0828f13ea1d2c183842f1cf628122c4cb5504be3004041879119191036143818f0819154e2c483d50b22122404780891dc22b1c5648c35176a154c80a86b500f211cc3ccc5d103de3d4414d89cf13821e6428889c68f3317440f7829b1ea227044e7851f0a0a244473e89ca8b130f542c887990b1215a40448cc08b131e641ea85910ad216222cec609095a16747034589891a0b7c84c811502ba225c0448cb90b12316a207c5ef085e103a2b4cb010ad11e662c883d5011e02241b28ac9176a1e462e58286881b0aec80443d58b221e443cc83d51a82021c2fc8c8c87ab35041ea8dbf1a8210346e347998b221e640488a0e8f3b12343c945f99caa17e23ccc5911fa61ae23c9c439101a10da2efc489086e136c21c85f5007f177c01f84af12fe37da3c8c5910f223f4c15447918f2203522c8ce1b1c2e1e742c88ee11c2e16446db8d651caa1e642fcc489046a018a2c8cdb7184a09d43c985d10be636542fc8e190d5218d42448b8f171a395421c843719ea178c2f785f509b622f42b586e9022a16422fcc793184a121c0138489171e2e3472a8439086e33d42f185ef0bea13442b585f903de047c20a88968f3b385c707879d0f521e923d9c6570a02158a3d4c4831de2426c16f8b011b2a27d46948ead022a057467a84d1112e00a404c83070e961e9e05b87bb0ac51e967078db71aca12342418b8f171a3bc421c8d9513ea178c13784d1010a0b7c6588115006600f4799804920f6386411780e319ea38f401488f88f471f843ef868f1cb21b4a3cece0f0f261e7470c8e170c6a36dc3548c2504ea2e3c5c6808119623a6c03c8cf508da04e43cfcda908711e766db8c25010203a46584799810a32c23c4c4850f111e5e1868cd88f2b0aa47e980d5011a024460246418c820234041867318e119065f380870c811e4e6b28c25011636da3c8c08d012230022f4c5e91b011e3e12c90088def3ab429a8d2683271bdc7db819288570fb4215478d810630123c5c7f506f51e2601382771e81162e54489930b1629d23c0c13b026e25d23b9c08319150c3e3c9830f0ee61e943cb8a928ee70c3c3c98a410f1e28f2087c147021d1db65118a630f22299a3b5ce230ba60c3a397c72f12e11d5e6148751810232d23a6ca6314ce1e1c532454387263772281c5430a05087622b821c87d3120c1f442c189060b02338c24d0ce1085e12682168caf120c32b440f8e36103a1c9c0890725127624b849c8c03120430040db887e036a369c4830da507ee24481fa880f120c20341c58d4e07121c5c4270715088e01b8222850b014c142472f8e3a1e32394cc9d19d51c7e0e7804e80772964510879100751c4e06a8d5686ab0ccc1aa80ef0c2102ee02580bb146116d62da85c71b6d06ae6448db717fa343c66c84a703551a0614e868118d11c3e542870f150d1c465a485b91fc11c3e3c38a888e1b1c0400c43b5876a137235ec06b0112023c5dd44fb8d7a13ec545878b14691c2638d8f04873700641c4c0d30112023c5d641678712059c50d438987120e6c1c78a12871327dc1c489fc8553)) (q (ReplayFast.packedGroup 6 0x5742d9808907760f6c65243bb93ea134435a84990a5a18ec1fa845719290d9e3678b6e860b1e7400540319dc21ae2017c4570c7500463a984348017025400586b9001602547e9816c8017025423f86b507aa023c1df83df06ce002c2d983f708ae08741dd8a5680170f5404a83df06ce023c23f86b50b5a14b4204843108ae08742778f530cd22ea454c88d510d2219c4088e4110e62164231800b001a00c4017801107ce422431c86370896236c46e88df09a610cc1824409812a0efc1ef836707890fde0448bae86cf0efc04786b51e860d042e582870e2a2b5c55c8aad158a0d9c22b826f053627021a0cf430d6a152c2e58e9b11a20a1c83987190d9e1b7455c8aa109d213641a043df87aa02541df808f0d6a022480a8871175e41cc1edc4571d9d0efe471879308da08ec676855287772eec2e88bb2868b2d8c1a24095812a0eec1df8d67046a021465943bf877602541ea8b0121363b8467b8d2b0f3a38446fc85690e8e32ca1ddc095184e404c04a8c270776365c1368e1f16e62e4c1ea83bf1c2212241d78df909de395421c8cf7086e1c1c2f7856b03de006414d83d7860e03aa1dfcc271b2e09b464e8cf71d3629da1ddc095184e404c04a83bf07aa02541d78df9093e309c24283bb0bee093480a843b0c5632cc26884ef046217f4016887d1c8211221dfc5f31c210eee09e8139024e065467b80e11a550ebe7e98a7686df121c02881271f521f643ef866f1cb2193422a436d89fe0cb43d043678ba21d641dd434b8f3213bc60b434194da29242208a6e821f062c1b7810e8667121c2418c2285cb0fb417242d98156280a16bc50b12590b3e5978f6a857314b424185ab0e96156a0d6c12d1211052e72689b081d7138472f831f134d03062e88489004e178c2f785f50ad607bc00c829b063e0c1c104834103fe26a400790350fb1025604a848d0f2602544fa84d11c4e17d42f18ef1091a0f5406082df1602426c770811502ba1bdc730828f0ad200641348e5f085e13a402c86dd0dce13241438339066e0ca407584830e9605042b1888510fa1a3c71a86650c6611e425b82b9029606b467584d71a4506b63a582cf09de27ba0a5cc7b188a0d541838a0c81d733cc70a8d931bea0c1c76084ef14160b644fd40c1812a27d42688e270bea17bc2f18ef107aa03ac3548e5f046a03042a584830b5617540d684df05ae129c0428d6b166e2ccc6b48d330e260efc31f826f09de1dc44e4814b0e7a1d2c3df87c50032185c1d787af0e75052e296855b14f221f4399873110e6052c340881485af27d426f854b0baa16ac72f8e270bde31a457b8afb06aa0efc52682d700321524340880485af1d2c1ff813514f228ac4b2835b017a249a0d6c5ab05ae02146998713199a1d1c277823700ca006418f8a088183025411a81ad1caa03046b141ad812a0f54075823513ea397c3548e27066606b41b3809513ea136c11a8e270bea17bc77883d5010a35ac59b8b331ad234cc6668dff0cfe13bc3a987711be216641be8019063e1a040d38307130506b62ea8df51ac633cc27785b702f6039c4c78923035a393a199c5f50bde32dc6348af715f6328c6578c4506aa32d42db856b0cfe127c26d87e908ea37fc62b87530ee2153216bc48318d231ec62282d7110a21f444088171c6a1fcc7e283db066503ae04a89f507aa397c1a585d501d616ac53a823506aa13bc1b3435589de328a11ac48d0066018c83d8234869702544fa83d51cbe389c2fa8ef11caa17e426d834b06aa0d9c2cc8019063e02146998fab19990d5626d85f50bde32dc6348af715f6328c62284ef0b6e37fc33f849f14ea1fa43b887531be215bc62b896706ee3f2a1a5c4b7091a0d2c2fa85ef06a90d9e042871286ab12340428b37166615ac4bf8478869717d42f78af715f637fc2b58e0081d7175407543338032019462b42d798d212e462240c1810a32ba04ac3d5012a1aa406085f30bee182c21c843b08f6134416b8c171852308c218849f0a5a397c2d584ef066608942ea433394e6241437c42d78182025435483fd202a1d44112c5f7049a18c47f2862917023b24401833306aa0af413040c1812a1aa4060896918523f4c3a84209826e1052060c0950d520f540608abd182e30ac5608c2909de082416c82cf050e0ce420b84ff057a2782104c0c1012a1aa46148ac1157a00f42a140c18f5202541ea80c1041203a47af8f6f081a08941e2808105b20b5c1438cb7082e13bc4cc42258182089407780ed07aa02543d4820901d23dbc7af8241114e020465b81b31d8217443bc8e2b0c461f1a112c3d50f52030404a820901d23dbc7af83d50f52030404a8209209204fc1434209890e1aa46cc8e2117322e5c013820901de33e464e8e13091238ac2e884370bc617bc2fa84d109b615ac37481ef0ea6006458d86910829082635488d10ea1033e01b80351d81030604a80cf0a860d9406040cf8d522d9a060cb2f007902561ea80cf012a17cc2fb860b202a093421c862b087618c423d85fd1cbe030460b8bb11856308c218849f09de00b4029852d0b5629ec2248a7510a61ec442d865114fd030680a85f304ea03040778224818309d42fb843b0c16397c12690150be6338c4868081194608240d984ef0cd6030480e896686630b346a883031cfa08ec822846d0c2e10e2181c4370876) (ReplayFast.packedGroup 6 0x2be000800b18060f546e0801101273f4c52840119b72300c24080511b6210c452880111a2a03a46e682f91c6621f40e38e9b19b90046218852d090201447948f9f031211cc6e68e9f05f23374719887d0561000600583d50002004404980af0f3a0b7c0b480d31da6035404385f9190e314422b81ba815f024c1ea80010022002c38885d50f3a08d406a8087190e115c27789f51cbe2932049c0010022002c1ea80931a7a398c66c8ed31a1e14d40bc87cf0ffa222c3ce83571b55024e008800b00020f5411a8d3d1b6a16c42418e6104d20b7c08a8c8900a6129c0bd879d1b5610c42ea84ef1fd6063c7c3888b0c9a192c0b140118002002c1ea801101261e74770909b1b5a34442d9843108ae015429a851b038a322c15f8dc281270f54005806b00021e742a58569002214b47c580d30e960b7c08a8e6104d2024c2d6847f0ac222143478b010a96123412f84390bea27d42f184e906ce10bc33284c9050e02bc3198479082e296c25b871f0ef21baa049c4bf0281017e0ab80ef0b2e017a01ecd0f01321d2c241852d1c4e27d42f184d10ac6221443e868f1c6a1994094863519120afc6dd40119dc236d42418f8b05be2c0484d8e6101a6045466c8d0f01320a2c6be8029060e102c7964001801601ac1ea8011051200040498bd90b7211fc12f816d1fa62fec7a28457007a3d4c0c7886710d6175443988770eb212241ab8bcf0192379c5e084d10a4d00f6558803d072d063e53a90731d4e24a40da899281270004144800b04be0aa437684af059d00061df83d5001601ac00882890002097c049822317fd024e14483d5001601ac008800117f610840d8838104be3d140ea8bab01261fb44258321031e2f0426c839501d20e5a1caca2d1cbe28a20c7cab12142063c3b041d588ae16b4296851b0886217c5e7817510ae051c85081d510f22f040718d1c8003097c000822388421d641ca818a80030efc000822307ae36b407488d11b8641cc35383da87af03a480a88d120e60f5c6bd8cd704f632721ebc5ad0a5a014421884ef08ae29340e281cf19be04e44ad42b182721cfa111c08300a211fc24c83c519163a3c218852d0b5a04e422b84d9193a18ec32c864f1df100060418051084203bc0ac90a103be05d42d48e9b08fe097c1cf83c5191610c42968457038a118c648888b111a223c4088f3d10aa21b442c8f53013a003c01580010c9e192c63a8b77008d03860ac80ef01c2027c1b68dd31e42088c51882b10bd50a26008800b00d60f541448d3d17fa0aa40198fd31b56127c1eb8759091216dc2778e5519b204ac07387e91a1e055427c890b10023aca1ebcdb50a5a0aa47e98dab1a7a2ff42438051169e097c167803d08da36ec21b8c9b09a221f439543878fb23ea21a7c15903bd0a260058bfd169e004412f806b07aa03146da818b8ba2058437040c5818a00e47878cd9193a09ec3058d7c818b01ac2108487169e097c6d5849f09de0a1c0628cd9193a09a413d86711af903162d5852d01de056485080cd02ea062c062858f1a1e1344445812710fe08c2108c46d08e607ba008c00b00d60f5410880110512034c12f816d165e0cc406a808d17f6115c2f984b505360e5c17389c0866312243c942898422174400880d305120b9c06042898cfa03062f9829b1ee5026e38c84528023084400880d317fa19f424482a91fa636ac27785f31caa0a6c6be843707ae3362008c5d117fa19f42438489169e034c12f80111b56127c04d80a90be610e40608d7c81372d3c2a5825f19b2026c2718e810af203bc2bb834e844b009481740118ba212245a7825f1caa3f4c21b843919b2322426884db0bc6009446682091a1e35f40088b1a8423089414482b717b2034c5ff8f8110fa21cc2968711093205b40198fd317f608443ca839701f2175448342b796be02347e980d48513034c6da8bfd066634f47c0813d00a20aa44438fd30fc636ac7c880f91afa196c6dd422585120adc5ff80d305ce089480a80e91fa60a6c1cb85a317f50b9e13482790ce22faa112cbab00a616b4069874b08fe0894305896905360cc41cb8c0513a623c44e086350a2e18f2112cbab1562097c143833908fe0f147a284ff043a115c1cb89bd044a0a6a15bc67d0512034c12f82b7202a3a6c468829b051e3dcc0e981cf03960b9c1c383ef20110ade041847f191614b43a585ad027a0b0418688871d1e1f8c0778f9110e231d2144c0d31b6a2ff4199867d027a14b42d58c9d0582336444380ef0fc621c47c88d7c830f052429f8189030e0adc80441e7862a00cc0f4828901f6008c0f38f9c88133b8453b40cf8ba23a040678eda87ef134410443f5939e270428f85050a2224444e58e7d138d0f7e22b9088857f3c5c7c582be82bb11c4470409587d23b0c7ff400b87aa02540058b7302ba0fd401886b9091217cc72a8439086e178c2fa85ef09a2397c1ef808f187217447a343df983a2e147068d9119de12042b583de87eb057404a86b907aa025400583f51de20b7c580909b1f1604540ca80890ad227d465d8c8118923174268847d0b5a14b401483070132117a1fac15d00162dcc04a8091011e29dc06a8acd0f2105763ce815c87bf07bc1ddc02704120652182c51d139d05761d7800b812a002c1828031060a025435c8305001627d41ea80951cbe1ad416f8569022a))) (q (q (ReplayFast.packedGroup 6 0x301472084b10eee16942bf41f588ae16ec218815f115601440418c510a66071415f8c9083af106c209833e81b3036404e8129115603fc35e40d98252027445586bd02520a84077809d1156119c3008a771ebe023c044822707120e7c47186b5174a2ebc03680550a6610c47f88bb90c860a2478a409d813a03642498f8b160233647708db51b72120c00c874b0276426c7308d0f0a6602641458d7d00520c1c26c87a681b30274249809d1dc204a445580d91c3e2e745cd8cb71c2a120c029909b0f3a12347c58d2f1bfa0064299843109463fc471084b1024b140c78040d9813a02860948f8b091a2c042e78ee1087227d43838367085e13a473d86e7050e0ce419b8417069102764638129013a01ac5fe80a101ee36d406c8397003103fe21085cf01e50366092813701b103de09c812701b31a2466c40a1825202740358bfd1b72028407b839701b212ac0fa40d98cfa006429c8dbb0c6a121c03585cf01fe336401282250fc21f7434787f301b2343c04c81d709a202dc18385f31af9075e2448425127903fe29c81d700d503de6dc85cf169e057c6da80f7095603fc21080f302c727cc10f892b11c608a415240ff895636e46dd8635090e2d3c0af80190cfa1d2c1568cd909b208943f087df0d1e396411d86650ac627cc27b85e30a561834495833f0e420e8207bcdb5115632246dd84a90c6a014424385cf1b5610c401680ff084203cc66c802509b20424687853301ee02643e888530fde21f4059855d0a3e3bda084c4210b9e076a07fc8ab191236ac0168db51b7612a431a8051090e006433e874b019e343c1508cd9044a1f843ec87df0d1e390472c86650da6178c236843b1e6204242a083a50482184c31340cf8e9610c429980f70fa2214c43e87b2814325a40678db5109e05d41f284b117fa36e424388ab191236ac18480a1005a128c5ca8cd9003219f411287d90fca33a40b140cf87ca343c2998bfd1b72121c2e780cf08420cec39e80f319b2009426c80990ac621f44408e350fe603fc37780b2819f057c15f409d8252027461580cf042206142558ac1157a12240fd8436842304542e78ac1157a061406c8bd504221b8400c4211842204845e34211830a14e40ebc5cf1ce106162e78185084203cc0ed8218830b1a4c150870c819f309c067818503ae0e5c21088ab176230a425482a30c6a1aa425580390b9e014c611833301e61ca44f9844f043e17f449586831f4e22b44f588f513ce27c44f18ea1073a0e9428e82c90cc5075e4558bb1030a30a425482a3184e033c255801903ae308c0facced1c55075e31a86a913ca227c43a86830bfa27ca0c2c969019f173c4558bb1184e305c21884a3030a30a435482a3019e075c21081db17aa07d429c821102c224ac4a1874f074507d631a84a30862014c61183330e5214cc07b8c9b115a21f42ca86990ac5075e61388ab1762305c0c28c290862128c0678bc70d52173c00c8273030e308c2f98bf105360a3c4d5418791562ec461484a30862014c55e8c270a96120c7f881870a661da45ea818d117e168421c840f086d033e2e780cf084203ca067c2a117aa309c35488ab1762014c5608abd003209cc0678c2306660b120c2cc2711562ec460b84a30862173c0298ac1157a12c43bb83e517aa0614210833b01e61cf43ac8bc70e52308c19985330ac621f471a87d1003618cc0ba8f1504563d940ee418587ca12c45608abd0561027609488ab049604a44558a77013a04a44558223030a02046578cb5072e22ac00c83210c6a1aa44558af7007212ac38482750722033e2e780ef02b6033c0eb893f03ea0a6a0c2c8ab01020e541a780190842121c13a85cf1156076c62b853301e63114012860f09b2026445787dd02ea1fcc0c241db831a051c0ed43959156020465a86a91bda00941568c44844722ac111839500320204657839789120da21cac8ab010232bc1ca8321824a04dc1904395915632d431a86a90a7209d42e78e71072312243cf8c4481b3173c0c6894d02920e4406c81db0f5616821c8c539031a253458d80d90b3d088e111818e869f04e4093832188c23112111c8ab010232d421082750b9e3c8c111834e831f121c13a8051115600640408cb51946063c21884a10c1e3fc43628c44813b04a404e84b111560204657853909123c0204ec129115629dc190808104ea02721a7c60f188a03ce077834e813b0f944558c57024e14cc57b842106761cf424287770b9e0f2425886431e2a08ac15e80f30ac6221c3f1860f015e311404e8c7a81e72bdc26884d901e63112190c8ab01022bdc15fc3e50b9e0f2425882b182c60a2615e8286844729dc3f088b10d1e1f64242805107221cf43e287690b2a328c62b81b58a66326a0c7c7e10d1e279453b4187984e2ec461486fd13c905e65e386d719b1058e3218d8d119d04a64638000815f009c136805a8127130c35780891771002e2f182088003000400583d5015e024a064c4ef0fd102be0578d431b72021c11a8c8e815f3b846dc8dc108fa0b7c580909b0f3a045466e8d151b623cb402a874710fa323c33782bf05f23732049c00b000236e4601900d0002002c601806b07aa02bc0498db90ba2300c240805109322d6412f8db10862294411180d30192345429a80e91b9a0be443287e3202a41e46c140c9829206240c380f503ad) (ReplayFast.packedGroup 6 0x32c6438dad11561d042e98daf02c62a1c4e78c9d1f0a03cc66b40cb813a02ac35880410f0a020c06581cb1915032e02080ab013a1ac43c2827b0e82058c0e58497013a115c75289c114ca3a3c1e580ef019502ae020809d0156051419880f4828b1a944b48dba81eb02740208d7d17fa02ac6da803904f625a47878dbb19b2038631a832a815701045fe84871afa009c5a7815f013a36ac055848901c21a946dd8e5501d210e42f7843719b2178c26884db041200640b083b10dc235842d48db709de06ac80d828681c302ac244804117fa121c6be802704f63954715843719b2178c2688209003203841f8901b01e9038605580411afa2ff40138e2b0bc6395466c8487091210dc2688209003205846d5827b013a1e143f087d90d1e21cc22c865f0cc21cf42348d61049613e46db85b509de16343c38a7c815701046d58bfd090e35f4013827b169e057c04e8db50e8202ac3528dbb01d20a1c64484a3005a038407b8503032e12c43bf805b0f46169c3ec847109d6390439b40e18b7a36ac013827b169e057c6db836f0f123274687801901c23362055c0411afa2ff404e802704f607d405580f5969e057c14340ab813a36d42de87410f0a0ce420980ab01ee065c71890a108d21e5a055cdab045636da020c041066202aa060c4371cbe0f6a055c041018202ac04e8365011212243598785086e03d445588d1071a171c0748193028a115c55c8790828b295c2b6874c81eb2ebc22b85c714ae173472f83db1769010606080ab00822fcc07a8fd31ec503d604481af1751010606080ab013a1acc1378145039200e47e9908d011225d41cf88e3054a25a4787874101ea03b45dc8d790082213445287931cb211bc0e3810f1749072613780c10156027435987850392306411381cb88ae22ac0eb41c98156030423f809d0d661704082886902f20f140d7c8ab068105e624b8c84820b3a841148104828b1e140a281628183023c055c0c10f5202743598179035e270414d81c9157a2b046118489086e09d44e0829b02c2257c24484371c5602a404e87850446246c39e80ab1ac2092c5018c25063a35441a541c981521acc3c282410912058421b895f023e3c6429f8f231e3e00741078a030156246c1c681cb03921db41fc857a84831acc3c281d71156096a0ebce230a7506be060809d0d6606bc55e8ac11846122421b81d7048209d6333824982c2122421b84db04ea38aa120c489048210da0d7c1af091210dc1248667013a1ea40bc81d706ca0a243c2838d01ea058435988ab052e064c156856d07ea0f0c18742ad8e5e0b8c08f81d316350a5e350889485130584244843709b638ac1cf82758bde1b846ff82870762074c1b84249835e027424484370d66090626d8e2b0092013c12486230481092e0b084db0e0e1c544018b070bde0c9c20d86e906ea0f42120c3170a1a0b5a0ebc7a90d66006414d81d708021d0c4ea835b136906be060809d0d661e140d780ed010232bc7e988ab1bea383c711822b8ba613fc83a41af91a2096a0bcc0c1013a1acc10c81af02f108663788c22835f395436b8e55162e2c5424484370f0a3f4c4558a7119d6397c67a8cf9032606ba0ebc01905361d0c4ea89d30ada0c120bcccf31d36096a060c09d0e82120c06081d701c61ea406c854b01521ca42de8bf1005208645608abd01da03d435981f502f20a94020810f08de1e4a0bcc09d0f0a05e210cc0a90a9608645ea85650132390a094c4d90251088e48d89c1044629920ebc0c1013a1acc3d4854b03ea120c3a088d101b22af45608bb100a6238c60b84310946412406682871ba62f542998e6f027e30a20bccc171e460dcc2e98c250f0641d206cc4830d6604a430784d10fc210ec34785e30649032e3c289c114ca3e141e380c301962434273875f0e5a0a5c3b640c18a9602743598785018203bc2de869f188a3f4c455907319d6174c83a8cf48183027435987a90a9607d43a088d106ca0e7c02480cd006e00d40bc81d70f0a056406090a11e42399c06c422991ca0c92111c3cb078e0b644af41f58f0a00643a181638536058a02fcd831dc237043c281950ec6017c3a28cdd051e0c1c50241dd8e821d0c64c41d984d209cc1378f8918ed06be277907082c71d8c4ea41458e821d0c606412982721d04307832b0fbe11a482340d982b21e1471185d3150e273c0ec83f9078e06bc3b58b07019503060ac82a1013e152471185d311821d7c54340a19d322a1a04ec129115602740608ee105be426c580879d022a02840358493005f022465f8c5f189a32b4662853309b2125c35a85bb005d028606084930142030646380c08017134400540c18182057c03580d9025222ac1cf8163018204a4455839f00d6173c0af82870ef6065c20b814503b9058e2558162818304a44558a7701b2027409488ab011e022435e8d790b9e07d45d7849708ae088c113848906d20e2413980c08447022404786b508fe22ac26c8f99043e21a45d285c502120e6a10fc5bb09b214cc091863a83eb087c255892b0072113c27b870913e63afc30688a7092a354206cc09d025222ac06c846703ea0846645808317fd07d609480d900d603fc09488ab14ee036409482a112e6034c04e84670c0201ac07788ab11c60f1421884970b76115c0fa8bab179e014c01685330cae033c0e2887d0c66)) (q (ReplayFast.packedGroup 6 0x64c07582df21363bc471389f5013a0a3c31085f50c3e0d9c217804f0e3e0a1c3b281cd0f861dec1f98167027e05046fa413f827e16ac70b41419c2633cc69386791c1d04fe3a58ead028103ae07580cd00a6006401e88c7005e1b2421880810eae29dc611863513ca0ccc44f8e33184a173c0c340cd96020334075c081182d033672a8b0101de014c00c802f007a1a8c463806d00ba10c4040875714ee0e7c143887118460ccc1948ff10d0e14cc5ea402f807a1a8c463806d0d7e03340758163005e041677085f31c5600f4463805d073e0a1c5fc813e805f231c3518763005e072464a402f918e1a8c08282df2136389c08a81c70c4200bc16d804f0e3e171c20081cd146d058e07580cd007a1afc35188c700da2c0472a839b020b231c300808f175e2ecc5dd85db0b76115c13984c3020a21a2075c089019b00f435f86a3118e01b400c80cd194632cc65b80eb188a058c77084890be638ac5d8843718f61a6c0c4c5e3090e0fda0b1cc450e8609cc0c98caf01b22ec484d814b8d760502075c8c7196603bc5808e55176232bc199813d1e1e21c40158c7b03123e42066c019118e00f402e80cd0296152c77084890be638ac21b8919053617d430f84db063e020410c8ac117e218fc18389a5135a142c78580ea8297033400c803d0d7e231c35181930102052c60b8dfd1bf237d484d874504e61614691414b807a1afc463876300ba052c16f909b091a389c4fa86210bea17bc30f8367009e1c7c27484e5039a1324711868b09f6385470d8d2f0e8e33ea0a5c019118e309c61582730e86058c12685f708b6085c0a58870819b00f435f88c71caa1d8c58080ef003202046138c23185609cc3a184010b7a21c4066804f053609544e889b91d3221820e4cc991882115c1c4821f2136314a0e3cca9197631740508c48835f1d2c2dd80aa8357217c605876e8327045416f870083131d2c3f087d90fbe06243478e411cb214042fd82dc83131d2c3f087df0d1e396484a82dc82c72f1c00c829b17e20c1c14789ae828b009410440f5890e420a076c4971e9d03863a187451b81037e5da80df1eb1032e18381370161030678e883480bf1ea402f8c268143115c10f409d84d609cc6cb405f8f5209b46cb40418f1a324201ec8c7007a032c01e80a11b7202746d880411dc2122453b88ab1b8e22ac074820b0181010604e87850082027401e80a11b7237046d8845700223e2c02f401194ee22ac0088dc6814300f405080cb8f3a0eba050c0a11dc2032c01e8edf01421224770809d01961adc01e8a77011e22ac0608c328143027406586b7007a1e1407082df1f1606543b184010112171c05087450ad232ea050c0a1147d038604e80cb0d6e00f43c28a771156023c60e845703ad032e01e809d01961ab40748409007a384404e80cb0d5a03a46598df917262dcc070909b1602123471389f51a5633dc2fa85ef09ca1d1c70b40e1807a027406586ad01d229da065c0cb0be600f4065848917262dcc04e878501c2058472a86e1050e10e421b85cd0ada0ca4209824b05c63a2439a40e1807a032c7708c271b2e09b45c98b73013a1e140ca829b080226d413f8a77006610ac1f6832d2005032e01e809d0f0a384406582df1f1606543b18745080228fc74c85bd150d032e04e8785008200f46138e1117262dcc04e87851b2e09b406582870652104c0708b070e461bec21d40e1807a2dcc04e8a770f0a22ac53881930ed5032e3c281950e8a058a053c703085e1d7a01ec03d013a1e14020c24d0bee116c3188803071a338a01ec09d0f0a010477082df160212347c58763007a1ac4053815f01a61d0c37f8a871d3228fc21c89f5051e1c7c1b383830c460a1c1f982e2815711fc21484fd08d2376c26140a7813a010477087851f161d8c01e86b1091a2c042b4843913ea17d41b384e90dce131c1438329160e02240ee8a6514fe142c548403d9cc209a416f81151f161234580909b1dc2027400c8743014e057c6da8d0f19b214cc0a086a51b76190c2f08439007a17d41598db6814f02747c580190e860b7c3598401147e07340e8892f150e147c5324041813a010405586b10196122405387930b8e12245fd845714ae17340608c00814f032c24487930196122404e80ab0d6201040538d7b010631d445580c11b01029e0658489013a02ac35880410f0a09ec01380830b8e038401988ab1caa10e40748589086e234402585e30326136c72f80ed071a08bc053873d05c6074c38740a78066197c4518813040a078401180a71e760624804858b04b215b44ea40e1813a010405580cb0b8e1224358815f078a0e7c22b8287086e295c19c8c210b9a0f6c64640cb813a02ac35880410f0a032c01c86ff01c22ffc3a088e3054a3c3c1668793077e11b42278ced09ea10ec67884e9150e2a4436881d31a3e2a52070c0ab008202740658fd307323f4c01c86b104f6020c64589691e1e32440708e8e8197027405586b108fe01040af87850dfe032c5588beb17fe2fec22b817910d221fc75080f5076e0a1c0eb85cb0826065c79190a1179e071c74740f58e821ac423f865f0cc6178c2348da50875032e0558041013a1e1437f86b108fe01440658d7f1af6115c0bc843110d2020c43f8c75132a22ac68485e91f3e14b40e28d84819702ac020809d0f0a1bfc358827b0106) (ReplayFast.packedGroup 6 0x44455806d005e3e2c1e28021002222ac0178f8b007a0174351839f050e140c2098197214201e202fc021002201b4463802f1f1600f402e8bf100be2b0460b850300d61b24258828706721dfc0cb85a7184210ec32182bd12f901ae4558f8b1762128c01680530862231c613833318461a8c35f84210b9e04246148bd501e6061431a8533178e326c4328e6f0dc600a404c87ef211615443e981f7016d008601080418bee4094017402180420044455808f0ee6023c0108011115601b4463802f1f1600f403586c90212024c1e28431010629dc747804118ea3144012813904f63fa41c34093802200bc01e88c700d603fc364406b80420044455808f118e00bc7c5803d0d461afc03585c10126020c53b8e8f18ea1d04012813904f638c4234830c812700f400888ab005e3e2c02e839f050e104c0cb90a0811f008400888ab00da231c017803d0d4635f407a8dab1b7236d4644802704f610c407b8fa90fc21f7c3f1868f1cb2023c3a0806b0d7e04246dd8d0f0a660a12047c65f0cc6178c2348f0708750086047801111560084036802f1f160f12010c02f0042231c07a8051002222ac0178f8b007a017c04988c701ea014400888ab007a0a840408cb318f632bc62b81270a6602bc3ec87df1936396465a89950d7e32da049c081196632bc06c8c450d7e04243078cb518ae06d43ec407988ae04a40878286802300bc0088021849a17dc7644011807a01e403688c7005e3e2c01086c90842024c008809d17fe2fec6008f4503aa2eaa04ec011118e00bc7c580930c0201b40108071007a01e402e86a30112089c1e2839f050e2ed40668bb90862115c19c852d09de0be427f88fb1dd90046049806d004200f403c88c7005e3e2c3518051011e00440208083078a18d46458c8d08620f7a049c06d004201c401e8079118e00bc7c5805d01262ff45608c27182e308c6128bb11852017c1998635086214b427785ab00a611ac371888f0bc620541438439030211bc0878bd4812700f446380210d921e1403c802f012636e40628db480f3017401980788127231c0178f8b00be01b41e28093010206cc6584093918e03d4028802f007a0084364842100da01c47c5843101021d5c53b80f3214232c465786350b5205d41aa852d106d008603688c7005e3e2c01e86a301d2024c30080a7004202745fd4021814e024c01e86bf0ba603a4036802f1f1605041e2802f1f1601b401e805d0d46115c044839f0252037c14380211ba5029e074806d01261274463802f1f1600f435f85d30d46023c0088083078a322c63a8457028209ec7528e8e812700f435f85d31c4603a403688c7005e3e2c0618c2b17fa309c60b8c23184a2ec43a0805f09de050439480930b060dcc2f187830876029c53c40c3807a1afc2e980e900da231c017813f169e36e46be8db51b6e09ec2068c9d19b203bc0ac80c2827f3e2c02f813f0ba60506077815906da030e284862510062434061413f810203666228cb3195e036465b4129892e022411381059746087c5d240eb81d22eaa062c0c51b6d024e5ea8747178d00be01e802f0066024c24483470871038628a80b6812700bc019803d00ba01e674d804b0c4210e421d846d06ce01e2017c06d007a024c01788c70d92122421b84db0ba200f421c861f0bde17d4770805d073e0a1c37484170ea61dd43e1402f812600bc069803d00ba231c36480e101d60b7c84d8b011de2398471389f5051e17d430f862106ce10bc027871f050e1d940e687c31fde1dec0b384bd0b661e92075c02f01a6024c070803d118e1a8c00883c501d63a3c3c08457020a06bc108410584fa0b9a075c0ef007a024c4638871009e412414d862102ba10e2070c8c7191236d46d58db91b76014c0168483094618d40708bfd05be426c08a80cf1a1d03864638db9007a1a8c6f68025004e33645678d7c81270414049409d975608746004093918e00bc069803d0d7e01ac3b180e1013a1bfc04982df1602123471389f50bea187c31084e9009e1c7c26481cd0d1613ea049c02f01a600441e2809308ae03bc52d8e8f039e1e044b04093805e034c01e887101261914173409d81a6038401e86a31b6a36e42de809d21363bc47138d0f1afa178c203409d9b72120c01e86a317fa19f404980ef02523362049c04f10e2189414d89d71226148c4e1401180223702017c02f00db00f4152861b0c4227cc2368438805f00f435188c7005e0274044806d1dc217cc72a8e2b12320a6c2f185f5063e0e6c0498ca9188632ac5d781370771024e0478d791752115c7ef406d807a00bc46386c9013a0224351806d00ba024c16f909b16023bc471389f5038e076414785e30c4217d430f8bf906ce10bc23f871f009e0a1c3b281cd1fa21f0c3bd83f304ce18cc330868f10de03340b38179192903362d98eba81270e6c4638601011e2ebc5d98bb90bb616ec4f284571c06024a04ec8c70032027465980cd195e3b8424485f31caa38ac5d8843718f61a6c0c48c44819b0064463809d196609cc01e86a30e96033416f909b022a052a066c8c7013a32cc00c802f196a279444f8483194610c431a8bb100a2063c448409d803200f4463802f0d92033404e8ee10ba217cc7158919053617d430f831f01022f1c5f88307134a26b428e89a8813b033400c803d118e00bc364805d0d46)))) (q (q (q (ReplayFast.packedGroup 6 0xd646ff83b106ea0f3a02cc48101062c0c0508b90803b231c004801d00b2024c0178235006300bc06a8031010e321a049c01d00b200bc1c280d480f3038c76b401d80b2031c00484890be610e472a84370bc6134403c80d51dc220ac333801d170a30746c88cef049212041dd401d891210dc2f9882b0cce038c722801d1dc2136c26884390bc63954063867308fe15f46ff82490126020c63c8c43028a3252049cbef178a302406c8121022a20d45e94089854e059203cc00900b219cc2448087011a24c45d740598662002602c814b001219cc01780d507c20884339802f0469016602c80090ce6052c01780d50122023411a8c0480b3231c0048673005e08d40a580090ce600bc06a807902960024339802f01aa0e14249814b001219cc01780d5070a052c004867300b200bc2b8847d01aa3984134809101a636c431a844680b3231c02c8ae102960024339802f01aa01e604680910ae2300c3538673005e3d0c019804b00920b3c23684b3087210dc2ea86190c422c1453a8a5708822a0a02cc14b001219cc01780d5011a052c004867315c200bc7e180d48013002402c8cbd0112020c6e1822d185d016603c800900b2052c6528093013a231c65d409d802202940f98c99002208b45d9827d0d4e3a5c1478c4708ae0c8c1838cbf0d8e280a049c0d501220234645822d0441016604188c7001201640088093045a028c00840938296002403c8059012600441168c0d185a09e45628011018e0a1c1538457056a0c8c6184093802208b460c407980f2002404e8092814b1fec63e409395fe024a051c7fb17e502760418f8b158a024e052801080f300240a580d5010e0354048808d19160a54110405982961b7a004c8c70296058c06a8011001201646618083045a30da02cc00905e2052c0b180d5002211f404980790c0e016409e87fb10563a5c31680e31896028c7c84079810601660a580d5002202743fd8059045a2fda02cc14b01aa00443fd8e97051e391401b882b04a60b1c22b85bb00f20b7c7308e2713ea1c7c0e181cd0bde2c14217899b1442262c3098a4d00b20f7452a84f114b61d0410d407998262f2c3a58079060e28143518a01168a0c6204ec22d183d024e063805d80ba2c24262405d8106031c7c58ad3098900260a5816301aa004423e800900ba024c04e81950ff620ac74b8c8101c631240ff80a389b21e2a04ec14b02c60354008800900ba031c58184c480bb0044041822d183a16ec3fd82531d2e01745fa828f1792065422b813b060e252438f8a0080bb2b3405240098296058c06a8011045a02740a5816301aa004408280090d4e126c3fd8e97014640f4055805d004e029a055c0ab1881028e0518ba880132ebc64a80510e96017413e813d0012009442683431886227c65382a11fd23152082c09d0296058c06a8011030a10c4353849b018e11f472287fb1d2e0074082805108ae16ec0bc81c510d213144418ea115ce11f4013827b021e016a082ca9d050e115c6e98104830b2bcc052c0c7098902760a5816301aa0044116809d0296058c06a8011014a020c2dd8e970ff61a9c23e818517da2efc3a5813b09b2377c0bc41859c8a00740638e470862014c353847d043a115c0bc81c510d214cc75082fd156a2f4444b8287031a0de2052c09d0296058c06a80830d4e126c00880c704a63a5c14184c50ace2a840528457043e2a9204ec14b02c60354008822d0106052c0b180d500221fec06a85bb157211f404e818518121d2c17e88a51cb2195c5e982d1178a04ec766418581aa031c55c84c482c7052c0b18091010e323c6488c87086218d40d882a91cc209a424682df010e02442e1847d0872111c2f189770cee054462841638362058c0c0c22d0c81058e116814b010e02345d7867b011a021c0d885c31c8a1fec5d480a302bb094c0278a9d0aea0a0c608815905de28c436385d906a6115c4df899b03f228020acc4190821052e0a580391c8a00420a5c3bf1fa615d401c809b1c8a05b20a3cfd30f3a05b203ec1a3057601f20a0c7f3061504a62dd8128827f15d4167816c825317245f0409b807212ac22784f513e6026c2468e2713ea17743838e490dd1043e2a7884c81eb381c19a80f481ff1afc00040f18d8203c207bd00f1126119417440f58912381c38d8437128a1672079c27d0449037e04c8029060e04843b787ff0fe602dc28c80b081b309e41838b91019b1a1400240c5860e243a04dc71b0135030e2f68c368183330c3558cc4815f1a8c35880008157115c75240a7804a1562052c147083a0a0c1b983d3079a1c143af86470181028e353847d175a0bf42dd80a19c0605e204ec22d17dd024e1168bb68087024c256844d0085024e36084b11c0e182422684f709ea2d8c34b82f50efa08fc6ff862a811f195405284350526151408780a31aa901e63a5813b04f202aa021c6c100860d12036cfcd0f7624ca035c12f0a0e0bfa02fcf9b049d01763538dec808f0dcc04f814d1f7a3c8421640418066091c1728046807b09c41398c26805f00f4463805d005e00442448e2b0bea17bc30f80210d9203a431084370be63e2c1cf8275009d0086210875903de17443e187170ad50046036802f1f1600f402e86a3002222ac010804117fe2ff45fd8ab101da140c1438413032e043c8508bcf01422f02020c04100be) (ReplayFast.packedGroup 6 0x18c11b8195022a02640d581c302d200640ca8b3303ea3bc44fa8e27013a049426d856f0ae60c1c6ff89dd140609640d282990d910026004803c84930024199424780121c32120c0091d5908fe00483b2845f002470e422b80122e4a114c009171500660048018844f002455e422580122aea111c009185108860048abe843f0024613421d801235a210dc009172d08660048af8842f0024598421180122cd2105c00917bd08160048bd483ff002461541fb80122e720fcc009173107de0048b8e83eb002459b41ef80122bea0eec0091b2d07660048df883af002470b41d58012359a0e9c00919ed07460048db8839f00246dd41cd801236d20e5c009169d07260048e10838f002470a41c5801230920e1c0091ac906ee0048cf4836b002467c41b3801233ca0d7c009178d068e0048cfa832f002458b4195801233320c9c00919b1063e0048e18831300247094187801238820c2c0091b6d060e0048d3c830300246b541798012358a0b6c009198d05960048c5682c70024695415d801234b20adc0091a1d05460048c16829700246d5414780122df209fc0091af904a60048d9a824b002469941218012334a087c00917e104160048d9881e300245a040ed80122ff2075c009158103860048c4481bb002465a40db801231a206cc009196103560048c7a818f002465740c380122bda060c00915e902ee0048ca2815f00245d840ab801232ca053c009196d02460048c8880b3002401782531dc22af456084891c8a10e471f805880f7056c03d408d801200bc5ef40878012308a041c009005e34f203dc37f1d01010e126828b18360af405d4031805e0aa200ec4d92101002600e8043006200bc00488c7028e035404880e9191d0076018802f028e007202ec4d311b90076018801d006200bc06a809100620024463805d015e12c403d8009118e00c405780e9001200c4017848d0962010c2ba8aeb024901ee018802f027d017602e8e61051611fc004807b010603a416f81151cc209a42468031005e03542e4847f0086321c22b8179035e21a4069887f170605443658c3e810700c4021800901d2322a03dc2df008600c4017800900f63b4c731816901da321c046897680bb00c402180eb0011010e0438031005e051c06a4031806225a40044031806201743764031801206441fe800901060a5401881910252031c0218673014e2ea45d7815d1c89029e0048191018e010c36f408380ba031c3398009118e08b402180d507c619cc02e822d018e002402180d50106115c37240838ce6017411680c70012010c450803104421d2c06a813504a61b0482d85710556190c463808302e6029c2ab82610baa17d452d80dd1c8e099a053c7630bb2296a035c4d9060e039c0354083918e25844ae87630aae175202ec191001100c606380090017094c360905b091210e42fa84370bde39540c88e451c8e013c01a84450cfe0ca41b083590c5e1a5407840098016002400ec02f056d0026005802f00ba007411a8147001600c4004401d803a0024244808280bb002c017801d0012036c0438091192217e4602400b803a00240058b750c82002c0638673003a0172052c43704ea20aa005c00b003a0602005c0090be6002a041c793183d002e004820d018e00740528673003a002424484810106312c64f862d004a10e40058436814b3b842448ad3087239147238059886e00dc010c4db01110076463801d0012008402c8e610516007421f8021005e0354048800900b20b7c0b480d31da6021c0528c8f1a2a115c28981bb1b8d02960108009003a016421f802f01aa024416f816901a63b4c731849b08fe1a9c2fc808d887e00bc06a8091010e30fc6288c7508ae1724073809905ed016621f802f01aa02340488575093612240b68c03006611fc35384570b92130c4358877086e0b3c02484d109663d148364021801239540048489126200242f980210ce6007421f8009013a016435384c1097e0654053808d010603540608581014a3122053c4bf098210fc00480c317ea19ec5e480d5014b0c1c2e88a008147138426d81fb0dd21d4c6f840a18132048407080b0813b217418f84e11279016601080c70ce6007421f80090912094c21c8e451c8e10dc02785e3006e134426d80e300b2023404180d501122bbc5818adb026e0364573405984a6013c0718489086e136c2688e45006e10e42f18e47018e19cc04e80a301420224129905b0d8e0162051ce45006e391c0638673153a0222050c673091210e42f1843709a2094c02780e3013a10fc58284db1c8a00dc72380c701122b340508aac811317d46ff80890d39028622b8253009e038c24d847f0c6a130c10e886910d63a8443b865d0cc214a439e82790e3a0e2c55a8183112e17fc3cd85cd0171027606d8bbd1142021c33d812d01b22ea2010c0090be6031c00e843f00120084351803b8912094c7228e47086e013c82d80370cce0c6412484ed0719008601d80c7003a10fc004848904a610dc02786670042172406a8283098a159c02cc5c715ad008624484390bea094c02785ef018e19cc21f808d0106035412487150042171c586403b803a002414180c70ce6122412984391c8a391c21b804f1822178c26d866701261114518841d0ace02d401d808300b22c0c13d8ae680771c5c38a8ad708ae00ea049c5ef065e)) (q (ReplayFast.packedGroup 6 0x224003800f00d2005c01d8010802f033c24980171de2033a00bc05309520224003800f002e033c0c182a30a9606540ea8125090609bc246879d0e2610c421c89f50bc617d42178e3d0dc613a444f852b0a66132c3f282371eae01940ba801910ba39ec03181130e960c1c12c89de807702040c14017819e124c044800f019e005c0ea86a90a9601dc00c81710e96375411b823f0b09005e044800f000e060a007c0cd0076021406780070326074431a80e7000e12342548ef1087204fc00789f50bc6073426885bf00f2120c00b810b80ca056a01dc0850075040e0bd8fea817f17dc22d824d1c7221c405f8b6881ef0474099820481a7152c2428249043d00ee01d80cd8926033a01dc0cf000e12a402981d1091a18d4066879d05be37545c1814b022a00ec0ad40cd800e0332067c007011201a415440cd9cc6073203cc48301a60edc3a5813b060e03343324007800e01fc03c40b7829a05bc141809f1e363e0c2a4814d06e611dc2a382a702163ef4132833d03e1024e141908480f3001c02b806900f100f6122828103d239fc07b403b819e0062003c7fb000d005e08e8177002e3f32003c03d007601a408180070126040c0758253058e097c05b8c1116d902de0168103118e087c31a80eb04a60b1c12f84a900a6006409a80f9016e07141f58204820f1d2c21c8405086d00ee3fd803d118e00ea07ec12f0c6a1a9407e403b845a06bc08784d9044a087c2a5822100d2001c073803b050604bc2a582490c6a03ac163825f1c8a094c0ac82ef0d461b1c0ff80fd8e8223f444288810d1e1fcc827865d03fa001201ec069045a00f2078c48313ca1d2c08340e59f160062067c02d016d02260d880690112032e116802e816f120c06740418782010204dd08d01350076241801c812f127c814408f9e86079a046c4e10cfd022601780798ff6001a037c5a900f100d62a2808f1aa900ae64d887c800f00d415488c7006a001c015820b02f204940ea825300de08f4389406f966607d45b6806f18220062037c02d086218d424284a900a604f401b80cf0fb208dc7198b71038500de2429016806b00bc74b802b80560aa4463802b000e049410584a9001a094c0bc81950506075413d860f0fc21a3c82782d5030100360ca817909b2082c09c8485004e085c1088019006e05cc13b83070fc21f643ee8c9d102e20f43f287f30386080401a8603016e039411b8097001a15140888ee506c605d41d58e8300de1d1436d402b805e00ac00382c704be0224090808d0eb6032a046c1b3090a006401b82770fc21a3c04688c703a502360cb904f1786068a044c2c704be00ac003808d01e2022202cce5b00b103c646380b90197107412984c505061b3c36c87150e2e08ac2b3875f04f619240fd40b989b2121401b87dd0fe602d401a4089800e00ac163825f118e022205ac0e3105502261298229117230440e4801905e602240e3408d918e094c07882871822077400c82f30252022615382b48057001c046802b007901662b2845d0abd00ee31a8483048e006401a8279060e1d2c3fb87f30d1e20f44408665075a0eac2b185e70bca0f64299852f0a621b341b5402b8056231c10f402b8056089c07584c4805718d42418253044e03ac2548053048e006472282a51c8e2474015828702a2033c3028204806f091c7c88018806b091c1888018800f3954003402186f6135425d80ca803f04dc18380cb0a3202da003c007010600bc1c94007858e097c0038195032e007a003c8c700420b1c12f8007006e075411e84890872178c0038027090e10dc268820900320b1c12f81f509b637fc13d86350cea122421c85e304a6391c027891d1c8a00ec01a86a3088a22f4194819e806f08f41298037083a01642448437009e199c14180b480b300dc1298059083a058433a811f091210e401d86e10112187c38d80b88113122421c803b0dc21b1c30f8717051a07ea01bc0190912391c0138e45087200dc21b85e309a2136c1048089090e08aa010c2c704be03c4092801f9c8a122400f80370872008421b40cb804e032a079c48701e5019e13e8fa8802b054c0d8801900ce03f4096830707fe00544a340fd82a6006403381ac819316dc064406789220c7c382870b1f8d00563b384dc801f3ce404289f509b6134424884390bc6395446385210952064c0e880e7027e019c0c981cb04be16644bf8019060e04b400287f70fde205c3f28e35040e003c00a81e101fa05fe769815a81fb05dc03785af01f905f67318192818b039c0624169930a0e3c4c0403d810e00440d882a90be600f207bc3130cda07a4140831301ee0a9c82f40f783d20a0407b403d8022395401e4093847a054201ec8c70079016648e8f18807b087c2448793091210dc26d84390bc606bc0878253044e06c433a8e45009e391c01b84450cce0d8418c86a30d8e07fc41f80190506024a008c007007a05e41168010807b021c003c05904161e7410587131e72124c0c181d501b62ccc0fa803d1caa3bc44fa8e27032a049426884db0bc637fc392802904de1aa431a82a3005a10c42548053042e08442488ed300c208dc08a81690132006418380b70fee1fbc347881711621f943e5865f1c7a001c3418f5703ca078c3a4845d046611040bf817d0de900f60c181d50d52036c151867501b612447698e6300c2) (ReplayFast.packedGroup 6 0x16fc05780c303de006446380ab002200f406a401d9d2e0022009c635024e14cc242874b04fa019c3f087df0d1e396415740098006031c06e80910012007407084d90042036c2df802b092602ac0098065003100ae0018009003a0384063802101b616fc26c80dd02ca01542998099005602ac2418fcd173e21f406c8c9b013602ea015c4930011008606e802121360592010c0e109b202442998123092602ac07880e4803b00746ea8164803b031c58080db0b7e024406e8533092602ac00e8077003100764f28ec307d1004e17f8ec313c9002601880038ce600bc001823502f207340458086800700bc00488c70006060c0e885bf0026064c26c801d0216120c0e780550a6602647e68b9f10fa061464d809b029500760c180e7025e136424185bf039e18d40768051004a00cc036815b1fa63a140a58071030a10c477a4013918e07440e780090026056c11c85d51baa08e40c2814d0906060c2df86350396057c0768051026600ec473813f1c6609ec0138422802701dc299818300aa120c0af81cf1fa6052c169888b06ae0614006c4b3059d000e0178009005601940178009118e00340108039005e231c0068009004200ac00e80d3006618d40458fd31d0a06bc0a881c500e2136409784311e5a3bd4440800300260502015c00915c20024463800d004200e4463800d0012008400e80d30b7e022c7e981af040a054426c80550a6600ac7e6402183aa0654570820b0042085464e8d25038500860ca82370132048c299805509b2120c10e86a90066082c0b58215004a016c64e868d0fb21f740e18c9b0fe612cc38980b313e6038c28f804d0c36257a006c009001a01dc01080398116088a010c00900ee00342df88c71e8600cc0108239029a0dcc78d83510baa3ef40f682cb008e268407581f7028e04cc2778964804301dc0108039165e023a01cc0f70b7e00e40458204807300e402cc08b021d00e6045826f0a660154354863501a600e40a88c9b211500e6075826f0a661aa431a8f43095e268484584eb10e640840e2807d09ee0662010c077003b022c10f400d918e3d0c004821d03aa07d4019800d046e011c0f68350801b01dc10581f5011e0494013821500a2120c299812700b61f6464d8fd30e25002601c8009046a03b2004c8c700720064004800d0b7e08d410f8223035e2794761801c801b08740ea8021032a229426c813b1cb203c415c85330386349411b4009918e00e400c80590b7e08d409a821f044600244f286350d52229418d8d891cb20714006865706c6067410240598032082c10e81d502e2120c3a5848d1fa6378c0d08713046e10c48004039918e121402880190072073c0c181d10b7e18d47e9814b086203e425081851a4a056c2998d8b0cad00e624280510032022c7e9821d03aa008401987130c6a227c64d866f0a660a440e14021843a27940ea401b8506098a006c3ff0e960ea2003c8c700b200e40068007005e01fc0038039044602040828027045e09ec0108189001a00bc054860f0fb21f743ef8e350fe6396400d815d010a02e200dc4d90272121c01785330132265400d855d0166061c0ba806e810b00bc20e8c9d031e076c08485a9030e1d0401a4081801a1fec0174021801a00bc01c8007004201fe74b81b4804300e4003800d005e122411785f3020a09ec03f801901e61f843ee88170fe602d4010407f801a00bc01c8007043607e426240798d461acc0004069832200ba02cc0cb001900e6006802f0322003201ac13909b20164307402d831a0b1c12f8034802f0bac00c4011806e396c160400d800e005c10e8079002e05e40068011118e07547788125030609bc2f0848d03ea2ccc21c89f50bc617d426884e50386160c07f8180802308b4006c0690552003400b8010801b01a4154801700721c4c03f802d094610c400b807902f2082c0ca8139004a08dc04c85330c861c9c15584f3024a0a0c006407f8946005c03c8727099e0034092401183ea2ccc0084079802e001c10e80790922253c03c8e6301ea01e4248801700d22ccc0fa81c3032a1c4c2f98439024a27d426d8e5f1bfe01fc040823701be166400c408182a620d41be89171f4501fe03c84ef00d23b4c0d3829d131101e60038017043a005c24488c71caa17cc21b8079046e2ccc10581f503aa0654092848704f623344a281c280f3122421b84db09a210e42fa85ef0bc617cc72a88c71666082c0fa81d5032a049473b86e9011a121c0a2801902aa14da022c53f08f1005e4638085002d00ee04f829f062a255c2f881eb008a084a00bc03b002e001c0e7401780f2005c248894f00f200ec00b818512d2052c0be84ef094e16dc3f4817e80f300ec03f80ec807700ec79c8016807700ec03f8007044500ee12f800b002f005c0e6801700fe001c07681cf03a2120c246803b030a01e40c989690296040c445887f17063e0400c407982f616fc0978f2d10fa1e744398097029500ee03f80ed000e073c01d815f039612342aa8053891a10e42f78efd13e900ee77881d1032616fc09f806b15c2006200bc07f002e08b4043401780fe005c116821e802f08b400b807f01d6001c111825f0023094c3608e470021005e03f8017000e1c9c111403980721644471401780fe06bc2df810f00d6006400382231c8e4132008c10d16d9003e05b8018800f))) (q (q (ReplayFast.packedGroup 6 0xa009c7390005003e03a8002801b00cc001400b805e00263398002800b004c006808b001e007427084db0912005400280030ce6002400c81cb165a14fc1b98f1f12fe06dc0398044800b000c339801d001a015c008800f09a206c400580170396056c0c9809901ce009405987ef1c6a3f140028184802f022c0064015802200340048019003a0554463801d0006003c7a184db09c200fc0018f430ce600740078015090e022c0e581cf0296056c0c983fb0c6a10c4250859b030900560018f43001e08ac11781d302c607641fd84a10192075a006c0090032004c00e85990026007400685f3021d00360018033001e0044009801d1c56136c11380eb001200640d88dff0a7a00340058377058606a2006c2270026007471580eb001e136c6ff8003006600440f9820f0ce606c40068013003a002400c8755000600440d780e7044e088c00781c50bbe16dc25281511cbe13bc3f4820502aa0ddc7c7890b069a0f42008c00301d2003c271801c801300240038011202a000a008c0030ce6004400181b10bf1002600381b10006003c33980091cc63b4c79584910ade15cc03180410a260e040f9800f04a2000c0d8801502ce06fc0de801700360c1c48a8e4f01a2389200dc5b70375005e0b381b9037e05a4292401580661e3c06b825d0045002600784e3000619cc0f983810012231c14d4009870207cc0078251000619cc00480170262009c00f801500ce1f743f9808b001e134400186730036064a00fc131070207cc128848f0116064c0c283070b6e24e42b789a88037039c1bd4015870206c40e9801503a1005e0048381036206bc0768015860e03141ff83b5134500261c086d504d603b2003c0070011003e003800f00130024001401381d2000a008c059027d003e24484368017002c105811f0329002e0058205022e06ba005c11f023205b2002cf4307f5000e002802f0552003c0038005005e000c0638ef10016059406d8091029e001c06a80e101ce0052005c0070016036400180c70f3a001c002802f01b616dc05d84ef093e1fa472a80e08017002c00c800f800e000c2cc80c68017001c00180c71cc6001c002802f01b63bc408d80d501c2039c0148307013202c43fb883d000e3bc406a80e1060e0014048826b005e036c1ff83a706c6000c063849103de030c24980ab0806029c21c85ef13ea136c2c380a28007001c46380ab0906001401780db00160354001801900ca0594007807701c1003e2df80e7005213640364003800e001401780db0a96000c46380ab012209bc24685bf00d6038424181ef0186014c08381c10aaa11a403c80948017001c2a5800303de030c0214005800e003c0038031000e08b4057802704f6121c002800b018e3954715848901c2178c21b80e70256273426887dd028a1fcc00c89330166090c0b2400b800e08b4057802704f6121c00281331f521f843ef868f1cb2002c00c874b1f02036400880dd0aae029c17682e109a211a4758843a8023001c2a586750005002e003854b0006001c11680af04f6009c00281331f521f7c72c87d91c6a133c00581650ca6029a005c007099e006c2ab816504820d8c08080d8800b001c018800701b60014003800b001f231c055400b8016001c03480028017001c05380c31dc202bc0078019041a0384179800b01b9003e00381f303de030c24480a4800b001c06d81ef0022231c05580050022003c0f98019013a001c00884891dc202bc2e8800f01c203cc3ee87f3002605940a48f030eba1344245401381e61f743f9830700520264050801f1401004600381910005003e003842703de0084063800f0b52173c00180d9118e1b0c0558017000e14b40088b01015d003e00381ef0042031c07784270432030483381df003204540ab8143015e05940138277118e02ac47180130176000c2ab800f01b100862e8807a803b001c001400f80a2120c02d849f09de120c2d5852d0fb21f7c439866f1cb2025c2c686370c7208c41af856107ce0174379400980661ce40014005858e097c0c54003800608b400440038012000c06181ef018e03740578485001e038426c8025003a008406d85bf01ce01b40b288c70156001406a829303d203ec7e080ad00bd0016012848509b216fc073806d02ca04e407e827b014e183c01a841f0fba1cf43f980050602024a010c01d0006003c07080af001207bc06380dd118e02ac015852d0a6603640b2802d00420352015c02b00631fec06a402b890a014413d860f047a1f6464d80ba804309ec64e8f2301b10076001800f01c202bc00480c701ba006400e80db0b7e231c055874b04fa00d200ec019015e0384063813909b2121406181ef118e02ac31a874b04fa03cc1798035193a1f843ef80a70b5203643478e590cca158c2f1852b056a10e4143846d0405003e0018009003a008400780210006031c057801d01b6002406e88c7015618d413e874b0b7e121406181ef04a6041c23780bf16da013c06a819b006e02f43f084cd0875008600180c7015e007406d85bf001203740b28021005602ac31a80c70a66036c099848500a2410c06a802704f61a3402d84d10fc21f6421b843b0d1e326c23685e3209e199405d89f30476029c39e83030c2a107c3e483bd0b261752015c0210006002406181ef087900860018009003a0594063853301b6) (ReplayFast.packedGroup 2 0x1847698269051604540028019024a006c11b83070052026400f80e301621fdc40b8e2705f60072000c8c7091200140fa8b33086e10e400185d70f0a0004310801c802b0054004401f801a012200ec00d0095006e0088194802f00140ea4009800a002200ac21504150026004808280030024000400387f6)) (q (ReplayFast.packedGroup 1 0x2c00e801f118e005c0048005001a004c10e86a9091207d45998019002a0044000835d086e10e40018621088a393c1fa8257001d0066248859900c6) (ReplayFast.packedGroup 0 0xe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29230 : (runProg 6 (evenMask 217) (s29230,get4 s29230 0) p29230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 49] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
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
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h44 h52 h66 h68 h85 h98 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u116 (R u98 (R u68 Z1860 68) 98) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s29230 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3446,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z904,(R Z5610 u100 100),Z904,Z904⟩,⟨Z1621,Z6977,Z1621,Z1621⟩,⟨(R Z2615 u52 52),Z7784,(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨(R u8 Z356 8),Z3745,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u85 Z1122 85),Z5834,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1909 37),Z7092,(R u37 Z1909 37),(R u37 Z1909 37)⟩,Z2827⟩,⟨⟨Z642,(R Z4585 u100 100),Z642,Z642⟩,⟨Z1307,Z6158,Z1307,Z1307⟩,⟨(R u44 Z2224 44),(R Z7299 u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2977 121)⟩,⟨⟨Z739,Z5236,Z739,Z739⟩,⟨Z1500,Z6580,Z1500,Z1500⟩,⟨Z2382,Z7507,Z2382,Z2382⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z956 27),(R Z5710 u100 100),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1648,Z7008,Z1648,Z1648⟩,⟨(R u116 Z2686 116),(R Z7817 u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3811,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1156,Z6036,Z1156,Z1156⟩,⟨(R u37 Z1970 37),Z7127,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2858⟩,⟨⟨Z677,Z5025,Z677,Z677⟩,⟨(R u27 Z1363 27),Z6236,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2242 44),Z7352,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u116 Z3096 116)⟩,⟨⟨Z768,Z5431,Z768,Z768⟩,⟨Z1516,Z6701,Z1516,Z1516⟩,⟨Z2431,Z7637,Z2431,Z2431⟩,Z3281⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 (R u68 Z1025 68) 116),Z5749,(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨Z1773,Z7042,Z1773,Z1773⟩,(R u101 Z2740 101)⟩,⟨⟨Z504,Z3854,Z504,Z504⟩,⟨Z1193,(R Z6072 u104 104),Z1193,Z1193⟩,⟨(R u8 Z2031 8),Z7164,(R u8 Z2031 8),(R u8 Z2031 8)⟩,(R u116 Z2892 116)⟩,⟨⟨Z697,Z5100,Z697,Z697⟩,⟨Z1394,(R Z6372 u104 104),Z1394,Z1394⟩,⟨(R u101 Z2313 101),Z7429,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3172⟩,⟨⟨Z800,(R Z5469 u100 100),Z800,Z800⟩,⟨Z1540,Z6905,Z1540,Z1540⟩,⟨Z2449,Z7675,Z2449,Z2449⟩,Z3312⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3666,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5782 u100 100),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1879 37),Z7068,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2776⟩,⟨⟨Z560,Z3888,Z560,Z560⟩,⟨Z1234,Z6110,Z1234,Z1234⟩,⟨(R u98 Z2160 98),Z7237,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2941 121)⟩,⟨⟨Z713,(R Z5155 u100 100),Z713,Z713⟩,⟨(R u91 Z1430 91),Z6490,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2353,Z7460,Z2353,Z2353⟩,Z3206⟩,⟨⟨Z830,Z5534,Z830,Z830⟩,⟨(R u27 Z1565 27),Z6940,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2537 u97 97),(R Z7707 u104 104),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3465,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,Z5625,Z909,Z909⟩,⟨Z1629,Z6983,Z1629,Z1629⟩,⟨(R u116 Z2626 116),Z7789,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u8 Z363 8),Z3750,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u85 Z1126 85),Z5849,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 (R u98 Z1936 98) 101),(R Z7110 u104 104),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,Z2833⟩,⟨⟨Z660,Z4908,Z660,Z660⟩,⟨Z1327,Z6164,Z1327,Z1327⟩,⟨(R u44 Z2230 44),Z7308,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2981 121)⟩,⟨⟨Z752,(R Z5269 u100 100),Z752,Z752⟩,⟨Z1504,(R Z6606 u104 104),Z1504,Z1504⟩,⟨Z2391,Z7513,Z2391,Z2391⟩,Z3266⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z971 91),Z5721,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1653,(R Z7014 u104 104),Z1653,Z1653⟩,(R u116 Z2695 116)⟩,⟨⟨Z459,Z3817,Z459,Z459⟩,⟨(R u85 Z1177 85),Z6044,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1974 37),Z7142,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2863⟩,⟨⟨Z681,Z5038,Z681,Z681⟩,⟨(R u91 Z1379 91),(R Z6264 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2249 44),(R Z7372 u104 104),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z773,Z5436,Z773,Z773⟩,⟨Z1524,Z6887,Z1524,Z1524⟩,⟨Z2435,Z7642,Z2435,Z2435⟩,Z3288⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100),Z3617,(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100),(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100)⟩,⟨(R u68 Z1029 68),(R Z5757 u100 100),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1788,Z7050,Z1788,Z1788⟩,Z2753⟩,⟨⟨(R Z510 u66 66),Z3862,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1203,Z6084,Z1203,Z1203⟩,⟨(R u121 Z2096 121),Z7190,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z2909 u104 104)⟩,⟨⟨Z701,(R Z5117 u100 100),Z701,Z701⟩,⟨(R u27 Z1399 27),Z6452,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2322 101),Z7435,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3176⟩,⟨⟨Z809,Z5481,Z809,Z809⟩,⟨Z1545,Z6914,Z1545,Z1545⟩,⟨(R u44 Z2453 44),Z7680,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3316⟩⟩,⟨⟨⟨Z300,Z3690,Z300,Z300⟩,⟨Z1095,(R Z5787 u100 100),Z1095,Z1095⟩,⟨(R u37 Z1885 37),(R Z7074 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2794⟩,⟨⟨Z592,Z4167,Z592,Z592⟩,⟨(R Z1248 u72 72),Z6122,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2166 u108 108),Z7247,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z2945 121)⟩,⟨⟨Z717,Z5171,Z717,Z717⟩,⟨Z1470,(R Z6501 u104 104),Z1470,Z1470⟩,⟨Z2359,(R Z7466 u104 104),Z2359,Z2359⟩,Z3211⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z5550 u100 100),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1580 91),Z6945,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2562 u34 34) u52 52),Z7718,(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3489,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z932 u66 66),Z5648,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1634,Z6989,Z1634,Z1634⟩,⟨Z2639,(R Z7805 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u8 Z373 8),Z3756,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u85 Z1131 85),Z5869,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1940 101),Z7116,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2847⟩,⟨⟨(R Z669 u69 69),Z4962,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1345,Z6186,Z1345,Z1345⟩,⟨(R u44 Z2234 44),Z7337,(R u44 Z2234 44),(R u44 Z2234 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z757,Z5288,Z757,Z757⟩,⟨Z1508,(R Z6618 u104 104),Z1508,Z1508⟩,⟨Z2406,Z7536,Z2406,Z2406⟩,Z3271⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z990,Z5730,Z990,Z990⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7026,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u116 (R Z2699 u100 100) 116)⟩,⟨⟨Z480,Z3824,Z480,Z480⟩,⟨Z1182,Z6056,Z1182,Z1182⟩,⟨(R u101 Z1998 101),(R Z7147 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2873⟩,⟨⟨Z685,Z5066,Z685,Z685⟩,⟨(R u91 Z1383 91),(R Z6317 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2284 37),Z7399,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3137 121)⟩,⟨⟨Z777,Z5443,Z777,Z777⟩,⟨Z1529,(R Z6893 u104 104),Z1529,Z1529⟩,⟨Z2439,Z7657,Z2439,Z2439⟩,Z3302⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3642,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u116 Z1033 116),(R Z5765 u100 100),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R Z1814 u97 97) u100 100),Z7056,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,Z2758⟩,⟨⟨(R u91 Z544 91),Z3874,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u8 Z1215 8),Z6094,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2117,Z7199,Z2117,Z2117⟩,(R u121 Z2931 121)⟩,⟨⟨Z705,Z5140,Z705,Z705⟩,⟨(R u91 Z1422 91),Z6470,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2341,Z7441,Z2341,Z2341⟩,Z3184⟩,⟨⟨Z819,Z5492,Z819,Z819⟩,⟨Z1549,Z6921,Z1549,Z1549⟩,⟨Z2477,Z7687,Z2477,Z2477⟩,Z3323⟩⟩,⟨⟨⟨Z343,Z3696,Z343,Z343⟩,⟨Z1109,Z5811,Z1109,Z1109⟩,⟨(R u101 Z1892 101),Z7080,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2804⟩,⟨⟨Z603,Z4355,Z603,Z603⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6134,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2179 44),Z7263,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u57 Z2951 57)⟩,⟨⟨Z722,Z5187,Z722,Z722⟩,⟨Z1477,Z6514,Z1477,Z1477⟩,⟨Z2371,Z7477,Z2371,Z2371⟩,Z3239⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5568,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1591 91),(R Z6951 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u98 Z2577 98),Z7725,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3510,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z941 27),Z5683,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1643,Z7003,Z1643,Z1643⟩,⟨(R u116 Z2677 116),(R Z7810 u104 104),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3780,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1139,Z6029,Z1139,Z1139⟩,⟨(R u37 Z1960 37),Z7122,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2854⟩,⟨⟨Z673,(R Z5014 u100 100),Z673,Z673⟩,⟨Z1355,Z6210,Z1355,Z1355⟩,⟨(R u44 Z2238 44),Z7342,(R u44 Z2238 44),(R u44 Z2238 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z761,Z5365,Z761,Z761⟩,⟨Z1512,(R Z6624 u104 104),Z1512,Z1512⟩,⟨Z2421,(R Z7544 u104 104),Z2421,Z2421⟩,Z3275⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3596,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1018 68),Z5737,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),Z7035,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100)⟩,(R u37 Z2708 37)⟩,⟨⟨Z485,Z3833,Z485,Z485⟩,⟨(R u85 Z1187 85),Z6068,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u8 Z2020 8),Z7158,(R u8 Z2020 8),(R u8 Z2020 8)⟩,(R Z2884 u52 52)⟩,⟨⟨Z689,Z5089,Z689,Z689⟩,⟨(R u91 Z1388 91),Z6341,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2304 101),Z7423,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u8 Z786 8),Z5462,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1534,Z6899,Z1534,Z1534⟩,⟨Z2444,(R Z7664 u104 104),Z2444,Z2444⟩,Z3308⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3651,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u85 Z1070 85),(R Z5771 u100 100),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1873 37),Z7062,(R u37 Z1873 37),(R u37 Z1873 37)⟩,Z2768⟩,⟨⟨(R u91 Z554 91),Z3881,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u8 Z1221 8),Z6102,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u44 Z2130 44),(R Z7230 u104 104),(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u121 Z2935 121)⟩,⟨⟨Z709,Z5146,Z709,Z709⟩,⟨(R u91 Z1426 91),Z6484,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2348,Z7455,Z2348,Z2348⟩,Z3200⟩,⟨⟨Z826,Z5507,Z826,Z826⟩,⟨(R u27 Z1554 27),Z6934,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7702,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3727,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1113,Z5821,Z1113,Z1113⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z7086,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,Z2808⟩,⟨⟨Z618,Z4539,Z618,Z618⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6139 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2217 u108 108),(R Z7270 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z728,Z5191,Z728,Z728⟩,⟨(R u85 Z1487 85),Z6532,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2378,Z7501,Z2378,Z2378⟩,Z3246⟩,⟨⟨Z894,Z5594,Z894,Z894⟩,⟨(R u91 Z1598 91),Z6971,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u98 Z2586 98),(R Z7773 u104 104),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3447,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z905,(R Z5613 u100 100),Z905,Z905⟩,⟨Z1622,Z6979,Z1622,Z1622⟩,⟨(R Z2616 u52 52),Z7785,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u8 Z357 8),Z3746,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u85 Z1123 85),Z5843,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1913 37),Z7093,(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2829⟩,⟨⟨Z643,(R Z4587 u100 100),Z643,Z643⟩,⟨Z1321,Z6160,Z1321,Z1321⟩,⟨(R u44 Z2226 44),Z7302,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2978 121)⟩,⟨⟨Z744,Z5239,Z744,Z744⟩,⟨Z1501,Z6590,Z1501,Z1501⟩,⟨Z2383,Z7509,Z2383,Z2383⟩,Z3262⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3564,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R u91 Z964 91),(R Z5713 u100 100),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1649,(R Z7010 u104 104),Z1649,Z1649⟩,⟨(R u116 Z2688 116),Z7836,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3813,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1158,Z6038,Z1158,Z1158⟩,⟨(R u37 Z1971 37),(R Z7137 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2859⟩,⟨⟨Z678,Z5029,Z678,Z678⟩,⟨(R u27 Z1364 27),Z6246,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2243 44),(R Z7362 u104 104),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R Z3101 u108 108)⟩,⟨⟨Z770,Z5432,Z770,Z770⟩,⟨Z1517,Z6884,Z1517,Z1517⟩,⟨Z2432,Z7638,Z2432,Z2432⟩,Z3282⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1026,Z5750,Z1026,Z1026⟩,⟨Z1782,Z7044,Z1782,Z1782⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z506 u66 66),Z3859,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1194,Z6078,Z1194,Z1194⟩,⟨Z2032,Z7170,Z2032,Z2032⟩,Z2894⟩,⟨⟨Z698,Z5111,Z698,Z698⟩,⟨(R u27 Z1395 27),Z6390,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2316 101),Z7431,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3173⟩,⟨⟨Z804,(R Z5471 u100 100),Z804,Z804⟩,⟨Z1541,Z6906,Z1541,Z1541⟩,⟨Z2450,Z7676,Z2450,Z2450⟩,Z3313⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z3668,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5783 u100 100),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1880 37),Z7070,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2777⟩,⟨⟨Z565,Z4123,Z565,Z565⟩,⟨Z1236,Z6112,Z1236,Z1236⟩,⟨(R u98 Z2161 98),(R Z7240 u104 104),(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R u121 Z2942 121)⟩,⟨⟨Z714,(R Z5156 u100 100),Z714,Z714⟩,⟨Z1447,Z6491,Z1447,Z1447⟩,⟨Z2354,(R Z7462 u104 104),Z2354,Z2354⟩,Z3208⟩,⟨⟨(R u1 Z833 1),Z5538,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1566 27),Z6941,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2541,(R Z7709 u104 104),Z2541,Z2541⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3469,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z920,Z5628,Z920,Z920⟩,⟨Z1630,(R Z6984 u104 104),Z1630,Z1630⟩,⟨(R u116 Z2627 116),Z7794,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u8 Z367 8),Z3752,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u85 Z1127 85),Z5850,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 (R u98 Z1937 98) 101),Z7112,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,Z2834⟩,⟨⟨(R Z665 u69 69),Z4913,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1329,Z6166,Z1329,Z1329⟩,⟨(R u44 Z2231 44),Z7332,(R u44 Z2231 44),(R u44 Z2231 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z753,(R Z5270 u100 100),Z753,Z753⟩,⟨Z1505,(R Z6608 u104 104),Z1505,Z1505⟩,⟨Z2401,(R Z7514 u104 104),Z2401,Z2401⟩,Z3268⟩⟩,⟨⟨⟨Z88,Z3574,Z88,Z88⟩,⟨(R u91 Z980 91),Z5725,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1654,(R Z7015 u104 104),Z1654,Z1654⟩,(R u116 (R Z2696 u100 100) 116)⟩,⟨⟨Z471,Z3818,Z471,Z471⟩,⟨(R u85 Z1178 85),Z6046,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1995 101),Z7143,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2867⟩,⟨⟨Z682,Z5039,Z682,Z682⟩,⟨(R u91 Z1380 91),Z6285,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2276,(R Z7374 u104 104),Z2276,Z2276⟩,(R u57 Z3118 57)⟩,⟨⟨Z774,Z5439,Z774,Z774⟩,⟨Z1525,Z6889,Z1525,Z1525⟩,⟨(R u44 Z2436 44),(R Z7652 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3294⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100),Z3618,(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100),(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100)⟩,⟨(R u116 Z1030 116),(R Z5760 u100 100),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1791,Z7051,Z1791,Z1791⟩,Z2754⟩,⟨⟨(R Z511 u66 66),Z3864,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1206,Z6090,Z1206,Z1206⟩,⟨(R u121 Z2100 121),Z7193,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2915 57)⟩,⟨⟨Z702,Z5125,Z702,Z702⟩,⟨(R u27 Z1400 27),Z6458,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2329,(R Z7436 u104 104),Z2329,Z2329⟩,Z3178⟩,⟨⟨Z810,Z5484,Z810,Z810⟩,⟨Z1546,Z6915,Z1546,Z1546⟩,⟨Z2464,Z7681,Z2464,Z2464⟩,Z3317⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3691,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1106,(R Z5788 u100 100),Z1106,Z1106⟩,⟨(R u37 Z1888 37),Z7076,(R u37 Z1888 37),(R u37 Z1888 37)⟩,Z2797⟩,⟨⟨(R u68 Z593 68),Z4181,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1251 u72 72),Z6124,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2170,(R Z7257 u104 104),Z2170,Z2170⟩,(R u57 Z2947 57)⟩,⟨⟨Z719,Z5175,Z719,Z719⟩,⟨(R Z1473 u21 21),(R Z6502 u104 104),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2361,(R Z7467 u104 104),Z2361,Z2361⟩,Z3219⟩,⟨⟨(R u65 Z866 65),Z5555,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),Z6947,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2563 u52 52),Z7720,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z933 u66 66),Z5656,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1635,Z6990,Z1635,Z1635⟩,⟨Z2646,(R Z7806 u104 104),Z2646,Z2646⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3757,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨Z1132,Z5870,Z1132,Z1132⟩,⟨(R u101 Z1941 101),Z7117,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2850⟩,⟨⟨(R Z670 u69 69),Z4964,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1347,Z6190,Z1347,Z1347⟩,⟨(R u44 Z2235 44),Z7338,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z758,Z5294,Z758,Z758⟩,⟨Z1509,(R Z6620 u104 104),Z1509,Z1509⟩,⟨Z2414,(R Z7540 u104 104),Z2414,Z2414⟩,Z3272⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3591,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1000,Z5734,Z1000,Z1000⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7028,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2700⟩,⟨⟨Z481,Z3828,Z481,Z481⟩,⟨Z1183,Z6058,Z1183,Z1183⟩,⟨(R u101 Z1999 101),(R Z7149 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2874⟩,⟨⟨Z686,Z5069,Z686,Z686⟩,⟨(R u91 Z1384 91),(R Z6318 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2285 37),(R Z7403 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z780,Z5452,Z780,Z780⟩,⟨Z1531,Z6895,Z1531,Z1531⟩,⟨(R u44 Z2440 44),Z7659,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3303⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3644,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 (R u68 Z1034 68) 116),(R Z5767 u100 100),(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨(R (R Z1815 u97 97) u100 100),Z7057,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z2764⟩,⟨⟨(R u91 Z546 91),Z3875,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1216,Z6096,Z1216,Z1216⟩,⟨(R u44 Z2118 44),(R Z7207 u104 104),(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 Z2932 121)⟩,⟨⟨Z706,Z5143,Z706,Z706⟩,⟨(R u91 Z1423 91),Z6474,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2342,Z7442,Z2342,Z2342⟩,Z3187⟩,⟨⟨Z822,Z5503,Z822,Z822⟩,⟨Z1550,Z6923,Z1550,Z1550⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7697 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3327⟩⟩,⟨⟨⟨Z346,Z3697,Z346,Z346⟩,⟨Z1110,Z5817,Z1110,Z1110⟩,⟨(R u101 Z1895 101),Z7081,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2805⟩,⟨⟨(R u68 Z605 68),Z4363,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6136,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2181,(R Z7266 u104 104),Z2181,Z2181⟩,(R u57 Z2952 57)⟩,⟨⟨Z723,Z5188,Z723,Z723⟩,⟨(R u85 Z1481 85),Z6522,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2374,Z7480,Z2374,Z2374⟩,Z3240⟩,⟨⟨Z883,Z5581,Z883,Z883⟩,⟨(R u91 Z1592 91),Z6953,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 (R u98 Z2579 98) 116),Z7730,(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z945 27),Z5691,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1644,Z7004,Z1644,Z1644⟩,⟨(R u116 Z2680 116),(R Z7811 u104 104),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3784,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1147,Z6030,Z1147,Z1147⟩,⟨(R u37 Z1961 37),Z7123,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2855⟩,⟨⟨Z674,(R Z5017 u100 100),Z674,Z674⟩,⟨Z1356,Z6225,Z1356,Z1356⟩,⟨(R u44 Z2239 44),(R Z7345 u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z764,(R Z5375 u100 100),Z764,Z764⟩,⟨Z1513,(R Z6626 u104 104),Z1513,Z1513⟩,⟨Z2424,(R Z7545 u104 104),Z2424,Z2424⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3602,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1019 116),Z5745,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100),Z7038,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100)⟩,(R u101 Z2732 101)⟩,⟨⟨Z497,Z3835,Z497,Z497⟩,⟨(R u85 Z1188 85),(R Z6069 u104 104),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u8 Z2021 8),Z7160,(R u8 Z2021 8),(R u8 Z2021 8)⟩,(R Z2885 u52 52)⟩,⟨⟨Z690,Z5090,Z690,Z690⟩,⟨(R u91 Z1390 91),Z6354,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2307 101),Z7425,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3155⟩,⟨⟨Z787,Z5463,Z787,Z787⟩,⟨Z1535,Z6900,Z1535,Z1535⟩,⟨(R u44 Z2446 44),(R Z7665 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3309⟩⟩,⟨⟨⟨Z272,Z3661,Z272,Z272⟩,⟨(R u85 Z1072 85),(R Z5772 u100 100),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1874 37),Z7063,(R u37 Z1874 37),(R u37 Z1874 37)⟩,Z2771⟩,⟨⟨(R u91 Z555 91),Z3882,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1223,Z6104,Z1223,Z1223⟩,⟨(R u98 Z2148 98),Z7233,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z2936 121)⟩,⟨⟨Z710,(R Z5149 u100 100),Z710,Z710⟩,⟨(R u91 Z1427 91),Z6485,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2350,Z7456,Z2350,Z2350⟩,Z3202⟩,⟨⟨(R Z827 u72 72),Z5508,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1558 27),Z6935,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2490 57),Z7703,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3729,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1114,Z5824,Z1114,Z1114⟩,⟨Z1905,(R Z7087 u104 104),Z1905,Z1905⟩,Z2811⟩,⟨⟨Z621,(R Z4557 u100 100),Z621,Z621⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6140 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2219 u108 108),(R Z7271 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z733,Z5192,Z733,Z733⟩,⟨(R u85 Z1488 85),(R Z6570 u104 104),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2379,Z7503,Z2379,Z2379⟩,Z3247⟩,⟨⟨Z898,Z5600,Z898,Z898⟩,⟨Z1606,Z6973,Z1606,Z1606⟩,⟨(R u98 Z2587 98),(R Z7774 u104 104),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3449,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z906,(R Z5615 u100 100),Z906,Z906⟩,⟨Z1627,Z6980,Z1627,Z1627⟩,⟨(R Z2618 u52 52),Z7786,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u8 Z361 8),Z3747,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u85 Z1124 85),Z5847,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1914 37),Z7107,(R u37 Z1914 37),(R u37 Z1914 37)⟩,Z2830⟩,⟨⟨Z647,Z4621,Z647,Z647⟩,⟨Z1322,Z6161,Z1322,Z1322⟩,⟨(R u44 Z2228 44),Z7304,(R u44 Z2228 44),(R u44 Z2228 44)⟩,(R u121 Z2979 121)⟩,⟨⟨Z749,Z5247,Z749,Z749⟩,⟨Z1502,Z6592,Z1502,Z1502⟩,⟨Z2386,Z7510,Z2386,Z2386⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z967 91),(R Z5714 u100 100),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1651,(R Z7011 u104 104),Z1651,Z1651⟩,(R u116 Z2691 116)⟩,⟨⟨(R u65 Z450 65),Z3814,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1175 85),Z6040,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1972 37),Z7139,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2861⟩,⟨⟨Z679,Z5032,Z679,Z679⟩,⟨(R u27 Z1377 27),Z6248,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2244 44),Z7365,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3105⟩,⟨⟨Z771,(R Z5433 u100 100),Z771,Z771⟩,⟨Z1519,Z6885,Z1519,Z1519⟩,⟨Z2433,Z7640,Z2433,Z2433⟩,Z3283⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3615,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u68 Z1027 68),Z5751,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1786,(R Z7045 u104 104),Z1786,Z1786⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z507 u66 66),Z3860,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1199,Z6080,Z1199,Z1199⟩,⟨Z2086,Z7171,Z2086,Z2086⟩,(R u116 Z2898 116)⟩,⟨⟨Z699,Z5115,Z699,Z699⟩,⟨(R u27 Z1397 27),Z6393,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2317 101),Z7432,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3174⟩,⟨⟨Z806,(R Z5472 u100 100),Z806,Z806⟩,⟨Z1543,Z6908,Z1543,Z1543⟩,⟨Z2451,Z7677,Z2451,Z2451⟩,Z3314⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3670,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5784 u100 100),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1881 37),Z7071,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2778⟩,⟨⟨(R u44 Z569 44),Z4147,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1238,Z6114,Z1238,Z1238⟩,⟨Z2162,Z7243,Z2162,Z2162⟩,(R u121 Z2943 121)⟩,⟨⟨Z715,Z5165,Z715,Z715⟩,⟨(R Z1468 u21 21),Z6492,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2355,(R Z7463 u104 104),Z2355,Z2355⟩,Z3209⟩,⟨⟨(R u1 Z840 1),Z5540,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1570 27),Z6943,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2548,(R Z7710 u104 104),Z2548,Z2548⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3470,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,Z5630,Z924,Z924⟩,⟨Z1631,Z6986,Z1631,Z1631⟩,⟨(R u116 Z2630 116),Z7795,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u8 Z368 8),Z3753,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u85 Z1128 85),Z5851,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z7113,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,Z2836⟩,⟨⟨(R Z666 u69 69),Z4917,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1330,Z6168,Z1330,Z1330⟩,⟨(R u44 Z2232 44),Z7334,(R u44 Z2232 44),(R u44 Z2232 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z754,(R Z5276 u100 100),Z754,Z754⟩,⟨Z1506,(R Z6610 u104 104),Z1506,Z1506⟩,⟨Z2403,Z7519,Z2403,Z2403⟩,Z3269⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z985,Z5728,Z985,Z985⟩,⟨Z1656,Z7024,Z1656,Z1656⟩,(R u116 (R Z2697 u100 100) 116)⟩,⟨⟨Z475,Z3820,Z475,Z475⟩,⟨Z1180,Z6048,Z1180,Z1180⟩,⟨(R u101 Z1996 101),Z7144,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2868⟩,⟨⟨Z683,Z5051,Z683,Z683⟩,⟨(R u91 Z1381 91),Z6302,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2278 37),(R Z7375 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z775,Z5440,Z775,Z775⟩,⟨Z1526,Z6890,Z1526,Z1526⟩,⟨Z2437,Z7654,Z2437,Z2437⟩,Z3296⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u100 100),Z3619,(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R u68 (R Z191 u66 66) 68) u100 100)⟩,⟨(R u116 (R u68 Z1031 68) 116),(R Z5761 u100 100),(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨(R (R Z1812 u97 97) u100 100),Z7052,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,Z2755⟩,⟨⟨(R u27 Z518 27),Z3866,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u8 Z1209 8),Z6092,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u121 Z2102 121),(R Z7194 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2929 57)⟩,⟨⟨Z703,Z5127,Z703,Z703⟩,⟨(R u27 Z1401 27),(R Z6462 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2332,Z7438,Z2332,Z2332⟩,Z3180⟩,⟨⟨Z815,Z5488,Z815,Z815⟩,⟨Z1547,Z6917,Z1547,Z1547⟩,⟨Z2465,Z7685,Z2465,Z2465⟩,Z3319⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3692,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1107,Z5792,Z1107,Z1107⟩,⟨(R u101 Z1889 101),Z7077,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2801⟩,⟨⟨(R u68 Z596 68),Z4183,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R Z1252 u72 72),Z6126,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2172 44),Z7260,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u57 Z2948 57)⟩,⟨⟨Z720,Z5176,Z720,Z720⟩,⟨(R u85 Z1475 85),(R Z6503 u104 104),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2367,Z7474,Z2367,Z2367⟩,Z3233⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5562,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1585 91),Z6948,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2565 u34 34) u52 52),Z7722,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3493,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z934 u66 66),Z5661,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1640,Z6991,Z1640,Z1640⟩,⟨(R u116 Z2674 116),(R Z7807 u104 104),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u8 (R Z375 u4 4) 8),Z3763,(R u8 (R Z375 u4 4) 8),(R u8 (R Z375 u4 4) 8)⟩,⟨Z1135,Z5871,Z1135,Z1135⟩,⟨Z1958,Z7119,Z1958,Z1958⟩,Z2851⟩,⟨⟨Z671,Z4980,Z671,Z671⟩,⟨Z1350,(R Z6202 u104 104),Z1350,Z1350⟩,⟨(R u44 Z2236 44),Z7340,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z759,Z5296,Z759,Z759⟩,⟨Z1510,(R Z6621 u104 104),Z1510,Z1510⟩,⟨Z2415,(R Z7541 u104 104),Z2415,Z2415⟩,Z3273⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3593,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1011 u52 52),Z5735,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7030,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u37 Z2703 37)⟩,⟨⟨Z482,Z3829,Z482,Z482⟩,⟨Z1184,Z6060,Z1184,Z1184⟩,⟨(R u101 Z2000 101),(R Z7150 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2875⟩,⟨⟨Z687,Z5077,Z687,Z687⟩,⟨(R u91 Z1385 91),(R Z6319 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2291 37),Z7405,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u8 Z782 8),Z5460,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1532,Z6896,Z1532,Z1532⟩,⟨(R u44 Z2441 44),(R Z7661 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3304⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3645,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 (R u68 Z1035 68) 116),(R Z5769 u100 100),(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨(R Z1817 u97 97),Z7059,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2765⟩,⟨⟨(R u91 Z548 91),Z3879,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u8 Z1218 8),Z6098,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2124,Z7227,Z2124,Z2124⟩,(R u121 Z2933 121)⟩,⟨⟨Z707,Z5144,Z707,Z707⟩,⟨(R u91 Z1424 91),Z6476,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2343,Z7443,Z2343,Z2343⟩,Z3194⟩,⟨⟨(R Z824 u72 72),Z5504,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1552,(R Z6924 u104 104),Z1552,Z1552⟩,⟨(R (R Z2483 u104 104) u108 108),Z7699,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3339⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3701,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1111,Z5819,Z1111,Z1111⟩,⟨(R u101 Z1896 101),Z7083,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2806⟩,⟨⟨(R u68 Z608 68),Z4407,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6137 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2207,(R Z7267 u104 104),Z2207,Z2207⟩,(R u57 Z2953 57)⟩,⟨⟨Z724,Z5189,Z724,Z724⟩,⟨(R u85 Z1482 85),Z6525,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2376,Z7481,Z2376,Z2376⟩,Z3241⟩,⟨⟨Z885,Z5587,Z885,Z885⟩,⟨(R u91 Z1596 91),Z6956,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 (R u98 Z2581 98) 116),(R Z7770 u104 104),(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z951 27),Z5703,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1646,Z7006,Z1646,Z1646⟩,⟨(R u116 Z2682 116),(R Z7815 u104 104),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3787,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1148,Z6032,Z1148,Z1148⟩,⟨(R u37 Z1962 37),Z7125,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2856⟩,⟨⟨Z675,(R Z5018 u100 100),Z675,Z675⟩,⟨Z1357,Z6226,Z1357,Z1357⟩,⟨(R u44 Z2240 44),Z7348,(R u44 Z2240 44),(R u44 Z2240 44)⟩,Z3052⟩,⟨⟨Z765,(R Z5378 u100 100),Z765,Z765⟩,⟨Z1514,(R Z6628 u104 104),Z1514,Z1514⟩,⟨Z2429,Z7634,Z2429,Z2429⟩,Z3279⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3603,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u68 Z1021 68),Z5747,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z7039,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z498,Z3837,Z498,Z498⟩,⟨(R u85 Z1189 85),(R Z6070 u104 104),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u8 Z2029 8),Z7161,(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R u116 Z2886 116)⟩,⟨⟨Z691,Z5091,Z691,Z691⟩,⟨(R u91 Z1392 91),Z6358,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2310 101),(R Z7426 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3158⟩,⟨⟨(R u8 Z795 8),(R Z5465 u100 100),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1536,Z6902,Z1536,Z1536⟩,⟨(R u44 Z2447 44),(R Z7666 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3310⟩⟩,⟨⟨⟨Z293,Z3663,Z293,Z293⟩,⟨(R u85 Z1073 85),(R Z5773 u100 100),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1875 37),Z7065,(R u37 Z1875 37),(R u37 Z1875 37)⟩,Z2774⟩,⟨⟨(R u91 Z557 91),Z3883,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1228,Z6106,Z1228,Z1228⟩,⟨Z2150,Z7235,Z2150,Z2150⟩,(R u121 Z2937 121)⟩,⟨⟨Z711,(R Z5150 u100 100),Z711,Z711⟩,⟨(R u91 Z1428 91),Z6486,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2351,Z7458,Z2351,Z2351⟩,Z3203⟩,⟨⟨(R Z828 u72 72),(R Z5511 u100 100),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1559 27),Z6937,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2516 121),Z7704,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3375⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3742,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1115,Z5832,Z1115,Z1115⟩,⟨(R u37 Z1907 37),Z7089,(R u37 Z1907 37),(R u37 Z1907 37)⟩,Z2813⟩,⟨⟨Z639,(R Z4561 u100 100),Z639,Z639⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6146,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2220 u108 108),Z7295,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z735,Z5218,Z735,Z735⟩,⟨(R u85 Z1493 85),(R Z6572 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2380,(R Z7504 u104 104),Z2380,Z2380⟩,Z3251⟩,⟨⟨Z901,Z5601,Z901,Z901⟩,⟨Z1615,(R Z6974 u104 104),Z1615,Z1615⟩,⟨Z2594,(R Z7775 u104 104),Z2594,Z2594⟩,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3452,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z908,(R Z5616 u100 100),Z908,Z908⟩,⟨Z1628,Z6981,Z1628,Z1628⟩,⟨(R u116 Z2621 116),Z7788,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u8 Z362 8),Z3749,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u85 Z1125 85),Z5848,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1915 37),Z7109,(R u37 Z1915 37),(R u37 Z1915 37)⟩,Z2832⟩,⟨⟨Z656,Z4657,Z656,Z656⟩,⟨Z1324,Z6162,Z1324,Z1324⟩,⟨(R u44 Z2229 44),Z7305,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2980 121)⟩,⟨⟨Z751,Z5266,Z751,Z751⟩,⟨Z1503,Z6594,Z1503,Z1503⟩,⟨Z2389,Z7511,Z2389,Z2389⟩,Z3265⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3568,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z970 91),(R Z5716 u100 100),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1652,(R Z7013 u104 104),Z1652,Z1652⟩,(R u116 (R Z2694 u100 100) 116)⟩,⟨⟨Z455,Z3816,Z455,Z455⟩,⟨(R u85 Z1176 85),Z6042,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1973 37),Z7140,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2862⟩,⟨⟨Z680,Z5033,Z680,Z680⟩,⟨(R u91 Z1378 91),(R Z6262 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2245 44),(R Z7371 u104 104),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z772,Z5435,Z772,Z772⟩,⟨Z1521,Z6886,Z1521,Z1521⟩,⟨Z2434,Z7641,Z2434,Z2434⟩,Z3284⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3616,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u116 Z1028 116),Z5752,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1787,Z7047,Z1787,Z1787⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z509 u66 66),Z3861,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1201,Z6082,Z1201,Z1201⟩,⟨(R u121 Z2093 121),(R Z7180 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u116 Z2903 116)⟩,⟨⟨Z700,Z5116,Z700,Z700⟩,⟨(R u27 Z1398 27),Z6450,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2320 101),Z7433,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3175⟩,⟨⟨Z807,Z5477,Z807,Z807⟩,⟨Z1544,(R Z6909 u104 104),Z1544,Z1544⟩,⟨(R u44 Z2452 44),Z7679,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3315⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3689,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5785 u100 100),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1883 37),Z7073,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2779⟩,⟨⟨(R u44 Z578 44),Z4163,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1240,Z6116,Z1240,Z1240⟩,⟨(R u98 Z2163 98),Z7245,(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R u121 Z2944 121)⟩,⟨⟨Z716,Z5168,Z716,Z716⟩,⟨(R Z1469 u21 21),Z6500,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2356,(R Z7465 u104 104),Z2356,Z2356⟩,Z3210⟩,⟨⟨(R u65 Z859 65),(R Z5547 u100 100),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),Z6944,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2559,(R Z7711 u104 104),Z2559,Z2559⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3488,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z930 u66 66),Z5636,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1632,Z6987,Z1632,Z1632⟩,⟨Z2632,(R Z7803 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u8 Z369 8),Z3754,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u85 Z1129 85),Z5852,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1939 101),Z7115,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2840⟩,⟨⟨(R Z668 u69 69),Z4953,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1344,Z6170,Z1344,Z1344⟩,⟨(R u44 Z2233 44),(R Z7335 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z755,Z5285,Z755,Z755⟩,⟨Z1507,(R Z6612 u104 104),Z1507,Z1507⟩,⟨Z2404,(R Z7531 u104 104),Z2404,Z2404⟩,Z3270⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3579,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z989,Z5729,Z989,Z989⟩,⟨Z1658,Z7025,Z1658,Z1658⟩,(R u116 (R Z2698 u100 100) 116)⟩,⟨⟨Z478,Z3823,Z478,Z478⟩,⟨Z1181,Z6054,Z1181,Z1181⟩,⟨(R u101 Z1997 101),(R Z7146 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2869⟩,⟨⟨Z684,Z5052,Z684,Z684⟩,⟨(R u91 Z1382 91),Z6304,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2281 37),(R Z7376 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3136 121)⟩,⟨⟨Z776,Z5441,Z776,Z776⟩,⟨Z1528,Z6892,Z1528,Z1528⟩,⟨Z2438,Z7655,Z2438,Z2438⟩,Z3297⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100),Z3620,(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100),(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100)⟩,⟨(R u68 Z1032 68),(R Z5764 u100 100),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R (R Z1813 u97 97) u100 100),Z7053,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,Z2757⟩,⟨⟨(R u91 Z541 91),Z3868,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u8 Z1211 8),Z6093,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u121 Z2106 121),Z7196,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2930 121)⟩,⟨⟨Z704,Z5139,Z704,Z704⟩,⟨(R u91 Z1421 91),(R Z6464 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2339,Z7439,Z2339,Z2339⟩,Z3182⟩,⟨⟨Z816,Z5490,Z816,Z816⟩,⟨Z1548,Z6920,Z1548,Z1548⟩,⟨Z2471,Z7686,Z2471,Z2471⟩,Z3321⟩⟩,⟨⟨⟨Z326,Z3694,Z326,Z326⟩,⟨Z1108,Z5807,Z1108,Z1108⟩,⟨(R u101 Z1891 101),Z7079,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2802⟩,⟨⟨(R u68 Z602 68),Z4239,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R Z1253 u72 72),Z6128,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2175 44),Z7262,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z2950 57)⟩,⟨⟨Z721,Z5177,Z721,Z721⟩,⟨Z1476,(R Z6504 u104 104),Z1476,Z1476⟩,⟨Z2368,Z7476,Z2368,Z2368⟩,Z3234⟩,⟨⟨(R u65 Z872 65),Z5564,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1590 91),Z6950,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 (R u98 Z2570 98) 116),Z7724,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3495,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z935 u66 66),(R Z5671 u100 100),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1642,(R Z7001 u104 104),Z1642,Z1642⟩,⟨(R u116 Z2675 116),(R Z7809 u104 104),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z406,Z3778,Z406,Z406⟩,⟨Z1136,Z5872,Z1136,Z1136⟩,⟨(R u37 Z1959 37),(R Z7120 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2853⟩,⟨⟨Z672,(R Z5013 u100 100),Z672,Z672⟩,⟨Z1354,(R Z6204 u104 104),Z1354,Z1354⟩,⟨(R u44 Z2237 44),Z7341,(R u44 Z2237 44),(R u44 Z2237 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z760,Z5320,Z760,Z760⟩,⟨Z1511,(R Z6622 u104 104),Z1511,Z1511⟩,⟨Z2420,(R Z7543 u104 104),Z2420,Z2420⟩,Z3274⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3595,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1016,Z5736,Z1016,Z1016⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100),Z7034,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100)⟩,(R u37 Z2706 37)⟩,⟨⟨Z484,Z3830,Z484,Z484⟩,⟨(R u85 Z1186 85),Z6066,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2009 u104 104),(R Z7151 u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,Z2879⟩,⟨⟨Z688,Z5084,Z688,Z688⟩,⟨(R u91 Z1387 91),(R Z6320 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2294 37),Z7408,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u8 Z785 8),Z5461,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1533,Z6898,Z1533,Z1533⟩,⟨(R u44 Z2442 44),(R Z7662 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3307⟩⟩,⟨⟨⟨Z247,Z3647,Z247,Z247⟩,⟨(R u85 Z1069 85),(R Z5770 u100 100),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u44 Z1823 44),(R Z7060 u104 104),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2766⟩,⟨⟨(R u91 Z550 91),Z3880,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u8 Z1220 8),Z6100,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u44 Z2129 44),Z7229,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z2934 121)⟩,⟨⟨Z708,Z5145,Z708,Z708⟩,⟨(R u91 Z1425 91),Z6482,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2345,(R Z7453 u104 104),Z2345,Z2345⟩,Z3196⟩,⟨⟨(R Z825 u72 72),Z5506,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1553,Z6932,Z1553,Z1553⟩,⟨(R (R Z2486 u104 104) u108 108),Z7700,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3341⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3706,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1112,Z5820,Z1112,Z1112⟩,⟨(R u101 Z1901 101),Z7084,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2807⟩,⟨⟨(R Z614 u108 108),Z4463,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6138 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2214,(R Z7269 u104 104),Z2214,Z2214⟩,(R u57 Z2955 57)⟩,⟨⟨Z726,Z5190,Z726,Z726⟩,⟨Z1483,Z6530,Z1483,Z1483⟩,⟨Z2377,Z7486,Z2377,Z2377⟩,Z3245⟩,⟨⟨Z892,Z5591,Z892,Z892⟩,⟨(R u91 Z1597 91),Z6957,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 (R u98 Z2583 98) 116),(R Z7771 u104 104),(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z954 27),(R Z5709 u100 100),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1647,Z7007,Z1647,Z1647⟩,⟨(R u116 Z2684 116),(R Z7816 u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3810,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1154,Z6034,Z1154,Z1154⟩,⟨(R u37 Z1969 37),Z7126,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2857⟩,⟨⟨Z676,(R Z5020 u100 100),Z676,Z676⟩,⟨Z1358,Z6234,Z1358,Z1358⟩,⟨(R u44 Z2241 44),Z7350,(R u44 Z2241 44),(R u44 Z2241 44)⟩,(R Z3074 u52 52)⟩,⟨⟨Z766,(R Z5381 u100 100),Z766,Z766⟩,⟨Z1515,Z6665,Z1515,Z1515⟩,⟨Z2430,(R Z7635 u104 104),Z2430,Z2430⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3604,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1022 116),Z5748,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1765,Z7041,Z1765,Z1765⟩,(R u101 Z2738 101)⟩,⟨⟨Z501,Z3841,Z501,Z501⟩,⟨(R u85 Z1190 85),(R Z6071 u104 104),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u8 Z2030 8),Z7162,(R u8 Z2030 8),(R u8 Z2030 8)⟩,(R u116 Z2890 116)⟩,⟨⟨Z692,Z5098,Z692,Z692⟩,⟨(R u91 Z1393 91),(R Z6370 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2311 101),Z7428,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3166⟩,⟨⟨(R u8 Z797 8),(R Z5466 u100 100),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1539,Z6903,Z1539,Z1539⟩,⟨(R u44 Z2448 44),Z7673,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3311⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z3665,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5778 u100 100),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1876 37),Z7067,(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2775⟩,⟨⟨(R u91 Z558 91),Z3886,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1232,Z6108,Z1232,Z1232⟩,⟨(R u98 Z2152 98),Z7236,(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R u121 Z2940 121)⟩,⟨⟨Z712,(R Z5153 u100 100),Z712,Z712⟩,⟨(R u91 Z1429 91),Z6489,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2352,Z7459,Z2352,Z2352⟩,Z3205⟩,⟨⟨(R Z829 u72 72),Z5519,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1560 27),(R Z6938 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2523 121),(R Z7706 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3376⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3743,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R Z1116 u21 21),Z5833,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u37 Z1908 37),Z7090,(R u37 Z1908 37),(R u37 Z1908 37)⟩,Z2817⟩,⟨⟨Z640,(R Z4573 u100 100),Z640,Z640⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6148,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2221 u108 108),Z7298,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z738,Z5233,Z738,Z738⟩,⟨Z1496,Z6578,Z1496,Z1496⟩,⟨Z2381,Z7506,Z2381,Z2381⟩,Z3257⟩,⟨⟨Z903,Z5606,Z903,Z903⟩,⟨Z1620,Z6976,Z1620,Z1620⟩,⟨Z2606,Z7782,Z2606,Z2606⟩,Z3445⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29230 ok29230)
