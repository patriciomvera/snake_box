import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s35744 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224751857) (lf 9445723845626832846880) (lf 57349)) (node (lf 3154452519) (lf 1035935128356700206) (lf 3154452519) (lf 3154452519)) (node (lf 1646791) (lf 9298194933431208296488) (lf 1646791) (lf 1646791)) (node (lf 7584145481) (lf 120952453726259) (lf 7584145481) (lf 7584145481))) (node (node (lf 10134659219) (lf 3359031) (lf 990900775847329862) (lf 10134659219)) (node (lf 4362477615) (lf 1035945575126450262) (lf 4362477615) (lf 4362477615)) (node (lf 1744981) (lf 9372026949020989390894) (lf 1744981) (lf 1744981)) (node (lf 110621361578709332299202606) (lf 96766419140656) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 85232590957988797898440714) (lf 3514795) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120705081) (lf 9297915703657241051164) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 8855446079352376918102) (lf 14967087323) (lf 14967087323)) (node (lf 2007157) (lf 792711605111881742) (lf 2007157) (lf 2007157))) (node (node (lf 8191075032088930599054) (lf 878294296783290396) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1581121) (lf 1144001175226777630) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600452128) (lf 806241099852414990) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249050875) (lf 1071938082557263892) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 2483200005) (lf 3227907) (lf 8117459195324550135844) (lf 2483200005)) (node (lf 10920724719606218145828) (lf 878307492936286266) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1794243) (lf 1116994970222805036) (lf 1794243) (lf 1794243)) (node (lf 13282160192310947151912) (lf 990869992743075854) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 83418980840616371656237060) (lf 3522881) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131954281685166) (lf 1080989267981631588) (lf 131954281685166) (lf 131954281685166)) (node (lf 14295802005) (lf 9298276008120105762874) (lf 14295802005) (lf 14295802005)) (node (lf 62129856946225) (lf 1062958373106712646) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1279039888305635348) (lf 3342703) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11585104751532957909018) (lf 7822230220953321111580) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725987057693) (lf 9298240002412830916708) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549813) (lf 8707754993589701623822) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214830105) (lf 878300893987373086) (lf 2214830105) (lf 2214830105)) (node (lf 12953526433) (lf 9150611968144450551838) (lf 12953526433) (lf 12953526433)) (node (lf 7181475939) (lf 806241100657721370) (lf 7181475939) (lf 7181475939)) (node (lf 70927023726687) (lf 738675006653104154) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 11342651527) (lf 3227925) (lf 8191246178216592326704) (lf 11342651527)) (node (lf 1351139265060642852) (lf 1026927930309902400) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 15906480269) (lf 1080987063388209196) (lf 15906480269) (lf 15906480269)) (node (lf 1925347) (lf 1153002877863591956) (lf 1925347) (lf 1925347))) (node (node (lf 14429659287) (lf 3260747) (lf 14429659287) (lf 14429659287)) (node (lf 12416622741) (lf 7084252369413516525592) (lf 12416622741) (lf 12416622741)) (node (lf 9076798001593970114710) (lf 8855392028460266979400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926083956785) (lf 1153051256375214188) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 121506840682637) (lf 3375485) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980074653) (lf 9150539909450900865052) (lf 16980074653) (lf 16980074653)) (node (lf 9298167940976408625308) (lf 135799619289108) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249018101) (lf 693635711844433940) (lf 17249018101) (lf 17249018101))) (node (node (lf 123708011454617) (lf 878304193193394216) (lf 123708011454617) (lf 123708011454617)) (node (lf 1728707) (lf 1134999473395957800) (lf 1728707) (lf 1728707)) (node (lf 59930162274341) (lf 1112510064977739808) (lf 59930162274341) (lf 59930162274341)) (node (lf 9408965512754617893054) (lf 7231862355198526914592) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 3154370575) (lf 3195173) (lf 9445804919216218685488) (lf 3154370575)) (node (lf 131404458762415) (lf 1080973874818842696) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040845519) (lf 8855301942174068244526) (lf 16040845519) (lf 16040845519)) (node (lf 139104396091627) (lf 990879888347725856) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10805780631) (lf 3424599) (lf 10805780631) (lf 10805780631)) (node (lf 1466535) (lf 7379409283991684235292) (lf 1466535) (lf 1466535)) (node (lf 16711852185) (lf 9372026963314640552008) (lf 16711852185) (lf 16711852185)) (node (lf 2023669) (lf 6493974567954688507918) (lf 2023669) (lf 2023669))) (node (node (lf 88521357615247) (lf 878297595049787416) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228341807) (lf 9298239962830412316700) (lf 4228341807) (lf 4228341807)) (node (lf 8265145767599913156766) (lf 135802974732358) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816731) (lf 8707601874500905631764) (lf 17114816731) (lf 17114816731))) (node (node (lf 55528894308389) (lf 117660831105068) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 9371846801737359360040) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6913024071) (lf 990890336124108848) (lf 6913024071) (lf 6913024071)) (node (lf 70926889525313) (lf 8117450185926272122912) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 155655) (lf 141304224686273) (lf 8781713116566119088160) (lf 155655)) (node (lf 11745435815) (lf 1144021519413788718) (lf 11745435815) (lf 11745435815)) (node (lf 876621) (lf 9372026945722454507560) (lf 876621) (lf 876621)) (node (lf 6912811049) (lf 135805524607056) (lf 6912811049) (lf 6912811049))) (node (node (lf 14161207443) (lf 3522871) (lf 8781650087062056714310) (lf 14161207443)) (node (lf 62125695672361) (lf 1144031966183538774) (lf 62125695672361) (lf 62125695672361)) (node (lf 64327672045589) (lf 9371972909123995729972) (lf 64327672045589) (lf 64327672045589)) (node (lf 140203907735727) (lf 1071953477733564464) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 102814874558611) (lf 3228009) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416622761) (lf 1008892084880769052) (lf 12416622761) (lf 12416622761)) (node (lf 14967070931) (lf 8855464099248444571744) (lf 14967070931) (lf 14967070931)) (node (lf 8121131061) (lf 8781442890692871716878) (lf 8121131061) (lf 8121131061))) (node (node (lf 8191210140077751713934) (lf 878304192388087836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664705568816) (lf 8412616104405159706654) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15101321437) (lf 990869989521514510) (lf 15101321437) (lf 15101321437)) (node (lf 141304224719069) (lf 6051252716781923729434) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 1071946878650286116) (lf 4764852231)) (node (lf 11879653541) (lf 1008913531397734458) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 963880277192015916) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 1152999579328708622) (lf 7449976939) (lf 7449976939))) (node (node (lf 954848893111279762) (lf 3227973) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 483379) (lf 1080990361923141643) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 8855446067257749012544) (lf 1761367) (lf 1761367)) (node (lf 70926084202577) (lf 122055186694224) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 88521223397517) (lf 3424627) (lf 88521223397517) (lf 88521223397517)) (node (lf 16845889723) (lf 9150422815860589019164) (lf 16845889723) (lf 16845889723)) (node (lf 105180088500219139439820828) (lf 9372026979807314968678) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 9298276040562678857908) (lf 999877188910710798) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 4362346521) (lf 1008893184392282123) (lf 4362346521) (lf 4362346521)) (node (lf 17248559265) (lf 9298194927933650157598) (lf 17248559265) (lf 17248559265)) (node (lf 15369789603) (lf 806234503990509600) (lf 15369789603) (lf 15369789603)) (node (lf 115457138711704186634747966) (lf 9445525683944693301274) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13423018118) (lf 3424537) (lf 990888681219424304) (lf 13423018118)) (node (lf 61026184060943) (lf 1080971125838446656) (lf 61026184060943) (lf 61026184060943)) (node (lf 6376005711) (lf 1144039658134208556) (lf 6376005711) (lf 6376005711)) (node (lf 68726792478821) (lf 882790198755754010) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14429708439) (lf 3211601) (lf 14429708439) (lf 14429708439)) (node (lf 16443154581) (lf 7084360455804573614104) (lf 16443154581) (lf 16443154581)) (node (lf 14430150809) (lf 8486511190180933402696) (lf 14430150809) (lf 14430150809)) (node (lf 141303419347121) (lf 6493920524759159963662) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14832345237) (lf 3473789) (lf 14832345237) (lf 14832345237)) (node (lf 16980025501) (lf 8855446047466539712540) (lf 16980025501) (lf 16980025501)) (node (lf 53332690001951) (lf 135800424595488) (lf 53332690001951) (lf 53332690001951)) (node (lf 2056315) (lf 7231844334202947633172) (lf 2056315) (lf 2056315))) (node (node (lf 1008911880453079196) (lf 963877533915988008) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 97926681115943860034904130) (lf 9297942731852075089960) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 125909316706469) (lf 1112519960582537248) (lf 125909316706469) (lf 125909316706469)) (node (lf 70927023841377) (lf 8191093047033168429088) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 113261375774854) (lf 3391789) (lf 990899676335702084) (lf 113261375774854)) (node (lf 12819226767) (lf 1144024264971190339) (lf 12819226767) (lf 12819226767)) (node (lf 6510223439) (lf 8265096203806836424750) (lf 6510223439) (lf 6510223439)) (node (lf 1135039063399416036) (lf 1153009474933358624) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12416393365) (lf 3195229) (lf 12416393365) (lf 12416393365)) (node (lf 2023615) (lf 8855148809891132719132) (lf 2023615) (lf 2023615)) (node (lf 16711753881) (lf 8486511196778003169364) (lf 16711753881) (lf 16711753881)) (node (lf 2007219) (lf 8117288046444081840142) (lf 2007219) (lf 2007219))) (node (node (lf 122606352326807) (lf 900827138058944536) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341871) (lf 9372080982320913285148) (lf 8523341871) (lf 8523341871)) (node (lf 9371950412022486253726) (lf 16577036368) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889607277) (lf 8117360107336654782484) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 88255274414891845003001860) (lf 131954482479148) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7896134315035445444742) (lf 9150539916047970631720) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143526599) (lf 1153019922709741616) (lf 131407143526599) (lf 131407143526599)) (node (lf 70926620958785) (lf 891800692518862880) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141303419248833) (lf 8117360116132747804708) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 963877534721294388) (lf 15503515811) (lf 15503515811)) (node (lf 99740291233317385855844362) (lf 864786790262095916) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 8121000009) (lf 666610819571810318) (lf 8121000009) (lf 8121000009))) (node (node (lf 29139004497941) (lf 3473723) (lf 1153042459476590672) (lf 29139004497941)) (node (lf 7583834161) (lf 1080987063388209163) (lf 7583834161) (lf 7583834161)) (node (lf 14832804051) (lf 9150539925943575281722) (lf 14832804051) (lf 14832804051)) (node (lf 8855513644349823500462) (lf 990899679557025860) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 981886983952629915) (lf 3244397) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526425) (lf 1134992876326191132) (lf 12953526425) (lf 12953526425)) (node (lf 16846119067) (lf 9150666047623862812768) (lf 16846119067) (lf 16846119067)) (node (lf 7852564533) (lf 8117450176030667472910) (lf 7852564533) (lf 7852564533))) (node (node (lf 35736342749213) (lf 963877533110681628) (lf 35736342749213) (lf 35736342749213)) (node (lf 11806492703664302850080) (lf 8855392005370522796062) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 141302345490593) (lf 1112477078823108628) (lf 141302345490593) (lf 141302345490593)) (node (lf 17249050845) (lf 720660608143589402) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1237127) (lf 3211535) (lf 882802289357127728) (lf 1237127)) (node (lf 12550791331) (lf 1135014320964337722) (lf 12550791331) (lf 12550791331)) (node (lf 6241755205) (lf 963886874261880876) (lf 6241755205) (lf 6241755205)) (node (lf 8255299691) (lf 792714907673296916) (lf 8255299691) (lf 8255299691))) (node (node (lf 1237015) (lf 3211591) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 1144040762276560998) (lf 1466515) (lf 1466515)) (node (lf 12618104419007622332438) (lf 8855464081656258527296) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7584194641) (lf 999920072951316572) (lf 7584194641) (lf 7584194641))) (node (node (lf 121506572230805) (lf 3408249) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819325083) (lf 8265042150715703230492) (lf 12819325083) (lf 12819325083)) (node (lf 139103322218709) (lf 9372063014101892137072) (lf 139103322218709) (lf 139103322218709)) (node (lf 974935) (lf 8781641049076476379150) (lf 974935) (lf 974935))) (node (node (lf 88521357631641) (lf 1026927928028200990) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197630113) (lf 9372026940224896368670) (lf 141300197630113) (lf 141300197630113)) (node (lf 7315693667) (lf 882803943993278496) (lf 7315693667) (lf 7315693667)) (node (lf 141304358887647) (lf 9445615755937240875034) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 122891) (lf 3195163) (lf 1153018270220681264) (lf 122891)) (node (lf 91277957943850287122137102) (lf 1144021520621748288) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731143) (lf 1117024657037197356) (lf 7449731143) (lf 7449731143)) (node (lf 62129722662957) (lf 999883789067599898) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1261025489527685140) (lf 3342673) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 516119) (lf 9371846792941266337816) (lf 516119) (lf 516119)) (node (lf 16711868617) (lf 8855464086054305038408) (lf 16711868617) (lf 16711868617)) (node (lf 140753663541424) (lf 8191020979543525720078) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 52229017165851) (lf 3383707) (lf 52229017165851) (lf 52229017165851)) (node (lf 138551351525532) (lf 8855464061865049227292) (lf 138551351525532) (lf 138551351525532)) (node (lf 105784551419033653416149022) (lf 135801498337328) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389615675) (lf 8191075026037589147668) (lf 8389615675) (lf 8389615675))) (node (node (lf 11208532131) (lf 1080971124227833896) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 9150422822457658785832) (lf 125908377247941) (lf 125908377247941)) (node (lf 134705543946405) (lf 98417297195044) (lf 134705543946405) (lf 134705543946405)) (node (lf 70927023808577) (lf 792721500716531744) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 5436088335) (lf 3440943) (lf 1153029265336959044) (lf 5436088335)) (node (lf 131404458745999) (lf 1026937276360065108) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553901350691461298487368) (lf 8855446057362144362542) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1135039063399366860) (lf 90169349373988) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1319065) (lf 3342685) (lf 1319065) (lf 1319065)) (node (lf 9076653869361316282518) (lf 6862945485923151052828) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117010369560772760) (lf 9150621005030519259220) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2023603) (lf 9445453619753585475598) (lf 2023603) (lf 2023603))) (node (node (lf 87421577519247) (lf 1026927927625547800) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575583) (lf 8855193846986918133790) (lf 12953575583) (lf 12953575583)) (node (lf 53332690051105) (lf 135804585345118) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889492573) (lf 882786896194338836) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 125906229436579) (lf 878300895061114926) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 8855446054063609479208) (lf 1646665) (lf 1646665)) (node (lf 1108012517094375590) (lf 135802840023108) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141304359002353) (lf 990879885126402080) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1335443) (lf 9482770506746634698944) (lf 882795692287361060) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1080971125033140276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925325) (lf 1080962874132037676) (lf 1925325) (lf 1925325)) (node (lf 8121098281) (lf 792711609138413582) (lf 8121098281) (lf 8121098281))) (node (node (lf 83417800140907063963435012) (lf 3375425) (lf 1071986461069115472) (lf 83417800140907063963435012)) (node (lf 132504104607913) (lf 1144037459110920259) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832804037) (lf 8855473085556978401338) (lf 14832804037) (lf 14832804037)) (node (lf 1974385) (lf 1153029266142658628) (lf 1974385) (lf 1974385))) (node (node (lf 18143888236565) (lf 3244399) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622809) (lf 8855220867485170778140) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605909) (lf 9372063005305799114848) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114389) (lf 9445615749340171108366) (lf 16712114389) (lf 16712114389))) (node (node (lf 53328528793625) (lf 1080971123422527516) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691323553) (lf 8486511167091189219358) (lf 106115691323553) (lf 106115691323553)) (node (lf 17248821409) (lf 1112496870032703508) (lf 17248821409) (lf 17248821409)) (node (lf 16980484317) (lf 8781370839695903424538) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 11208351879) (lf 3408145) (lf 8781532981377116962864) (lf 11208351879)) (node (lf 15704998050) (lf 963877535526600768) (lf 15704998050) (lf 15704998050)) (node (lf 15906480325) (lf 1135023662652096556) (lf 15906480325) (lf 15906480325)) (node (lf 1941739) (lf 990873291277959188) (lf 1941739) (lf 1941739))) (node (node (lf 5838725143) (lf 3375433) (lf 5838725143) (lf 5838725143)) (node (lf 11363716797751741530148) (lf 1144046259834699888) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14430134423) (lf 9372026958916594040896) (lf 14430134423) (lf 14430134423)) (node (lf 62129722499121) (lf 1062971567246245982) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88521223348365) (lf 3506553) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953542813) (lf 9150485866255372320796) (lf 12953542813) (lf 12953542813)) (node (lf 8265136760400524181660) (lf 98415821291534) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2023639) (lf 8781713106670514438158) (lf 2023639) (lf 2023639))) (node (node (lf 123708011454623) (lf 1135014319085289502) (lf 123708011454623) (lf 123708011454623)) (node (lf 680003) (lf 954855485616783400) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 98417028759584) (lf 7315693637) (lf 7315693637)) (node (lf 9445881521099734106334) (lf 1062934181703188506) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1671309) (lf 3326235) (lf 9445723854422925869104) (lf 1671309)) (node (lf 16040468655) (lf 1008916280780783688) (lf 16040468655) (lf 16040468655)) (node (lf 7449731087) (lf 1144050653250650156) (lf 7449731087) (lf 7449731087)) (node (lf 110016824881924623630630956) (lf 792721504743063584) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1261038684137005076) (lf 3490133) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1515687) (lf 8855473066865280729112) (lf 1515687) (lf 1515687)) (node (lf 16711950549) (lf 9150620998433449492552) (lf 16711950549) (lf 16711950549)) (node (lf 958515) (lf 6493947546356924235790) (lf 958515) (lf 958515))) (node (node (lf 86440483642843358226989070) (lf 3539327) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362592315) (lf 8855473069064303984668) (lf 4362592315) (lf 4362592315)) (node (lf 140202833862815) (lf 135802840514628) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980599019) (lf 6493992585651732906004) (lf 16980599019) (lf 16980599019))) (node (node (lf 1859747) (lf 107214463729708) (lf 1859747) (lf 1859747)) (node (lf 1026937276964839618) (lf 8486403086197690269736) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1099004218327990436) (lf 891811144321777712) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 70926889590897) (lf 8781442900588476366880) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 149538950479904) (lf 3424565) (lf 8781650085962545086532) (lf 149538950479904)) (node (lf 35737416622125) (lf 1135023667417153620) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 9371972905825460846638) (lf 14698586323) (lf 14698586323)) (node (lf 69826438291503) (lf 1071946880663797796) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 32437673615379) (lf 3318163) (lf 32437673615379) (lf 32437673615379)) (node (lf 3825639449) (lf 8412471988117571960860) (lf 3825639449) (lf 3825639449)) (node (lf 8255152219) (lf 9372026969911710318676) (lf 8255152219) (lf 8255152219)) (node (lf 1859795) (lf 8191093037137563779086) (lf 1859795) (lf 1859795))) (node (node (lf 122608365592731) (lf 1135014318682636312) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325179) (lf 1008893184392396830) (lf 17114325179) (lf 17114325179)) (node (lf 70925010313297) (lf 135805659086958) (lf 70925010313297) (lf 70925010313297)) (node (lf 14020102025499227553884) (lf 891794095449096212) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1026919682362613922) (lf 954870335063883822) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 5436416069) (lf 9150611973642008690728) (lf 5436416069) (lf 5436416069)) (node (lf 8121016421) (lf 1071964475467087940) (lf 8121016421) (lf 8121016421)) (node (lf 141304358969537) (lf 1153009474127659040) (lf 141304358969537) (lf 141304358969537)))))) (node (node (node (node (node (lf 90117) (lf 141304224751841) (lf 8707863089876363362336) (lf 90117)) (node (lf 6912548903) (lf 1080971124630487086) (lf 6912548903) (lf 6912548903)) (node (lf 1646789) (lf 9371981909726180720680) (lf 1646789) (lf 1646789)) (node (lf 7584145449) (lf 120954265763920) (lf 7584145449) (lf 7584145449))) (node (node (lf 10403094675) (lf 3408183) (lf 999907975236288582) (lf 10403094675)) (node (lf 7583703087) (lf 1080981571400237142) (lf 7583703087) (lf 7583703087)) (node (lf 51132995625029) (lf 9298276001523035996206) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203907735783) (lf 990888684440748080) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 85232590957989897410068490) (lf 3539297) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639529) (lf 9371702679952213475356) (lf 8120639529) (lf 8120639529)) (node (lf 14832853203) (lf 8855464093750886432854) (lf 14832853203) (lf 14832853203)) (node (lf 8389599349) (lf 8117360104038119899150) (lf 8389599349) (lf 8389599349))) (node (node (lf 8191210140627843104918) (lf 107212853051420) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 70922862534705) (lf 9297942726354516951070) (lf 70922862534705) (lf 70922862534705)) (node (lf 12987084341976450695200) (lf 1112485874513608718) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067180253) (lf 1153002877057892372) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 990882084149657636) (lf 4630683653)) (node (lf 11342766245) (lf 900827140340645946) (lf 11342766245) (lf 11342766245)) (node (lf 1925315) (lf 1144016568389681196) (lf 1925315) (lf 1925315)) (node (lf 13282196226605658472488) (lf 999877191997833230) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 99516071190675) (lf 3547567) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080969475564880040) (lf 1117018065000661092) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16443416725) (lf 8855337980866691924032) (lf 16443416725) (lf 16443416725)) (node (lf 8657969263) (lf 1071965572361470022) (lf 8657969263) (lf 8657969263))) (node (node (lf 1279072873855819802) (lf 3482023) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 1414197357163462682) (lf 7379535384781250838556) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 68725718556749) (lf 9372026978707803340900) (lf 68725718556749) (lf 68725718556749)) (node (lf 16443547861) (lf 8781541969884674048014) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342732825) (lf 878307491057238046) (lf 35736342732825) (lf 35736342732825)) (node (lf 17248559289) (lf 9298185920734395400222) (lf 17248559289) (lf 17248559289)) (node (lf 106993846205060452603936802) (lf 1112485875318915098) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 69827243663455) (lf 7231916395095520575514) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 13490135175) (lf 3277077) (lf 8707755012281399296048) (lf 13490135175)) (node (lf 1433647) (lf 1035933474257133632) (lf 1433647) (lf 1433647)) (node (lf 1062970472097415308) (lf 1135030259721961516) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056427) (lf 720660612170121242) (lf 2056427) (lf 2056427))) (node (node (lf 10671546515) (lf 3293515) (lf 10671546515) (lf 10671546515)) (node (lf 101716973625493) (lf 7822122132363240767512) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101255893) (lf 9298113886230101524552) (lf 15101255893) (lf 15101255893)) (node (lf 141303419363565) (lf 1153052355886841966) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14832378013) (lf 3391869) (lf 14832378013) (lf 14832378013)) (node (lf 12953493661) (lf 9298113862040845713436) (lf 12953493661) (lf 12953493661)) (node (lf 1826911) (lf 98416626597914) (lf 1826911) (lf 1826911)) (node (lf 16712114361) (lf 8117261028144852451348) (lf 16712114361) (lf 16712114361))) (node (node (lf 864779649745649816) (lf 878307491728326696) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1859779) (lf 1144006672784916520) (lf 1859779) (lf 1859779)) (node (lf 64328208785445) (lf 1112511164489383968) (lf 64328208785445) (lf 64328208785445)) (node (lf 2105473) (lf 7305649331493499338784) (lf 2105473) (lf 2105473)))) (node (node (node (lf 81605370723245044522893318) (lf 3309861) (lf 891820483728162884) (lf 81605370723245044522893318)) (node (lf 131403519221903) (lf 1117002671837872200) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966972559) (lf 8855337970971087274030) (lf 14966972559) (lf 14966972559)) (node (lf 139104396091621) (lf 999887087602483232) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1253527) (lf 3490135) (lf 1253527) (lf 1253527)) (node (lf 1466519) (lf 7822131141761518780444) (lf 1466519) (lf 1466519)) (node (lf 16711950537) (lf 9298276015816687157320) (lf 16711950537) (lf 16711950537)) (node (lf 2056437) (lf 7231844330904412749838) (lf 2056437) (lf 2056437))) (node (node (lf 105014166282395) (lf 878300893584719896) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341791) (lf 9372026939125384740892) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161194654) (lf 9395896371) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114816699) (lf 7231916391796985692180) (lf 17114816699) (lf 17114816699))) (node (node (lf 55528894341157) (lf 123158389325868) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 8265096200508301541416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913024039) (lf 1112510066051481648) (lf 6913024039) (lf 6913024039)) (node (lf 70926889394241) (lf 8191237162221244547104) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 286727) (lf 141303956250849) (lf 7231916400593078714404) (lf 286727)) (node (lf 11342766215) (lf 878307492533633076) (lf 11342766215) (lf 11342766215)) (node (lf 745551) (lf 9298275998224501112872) (lf 745551) (lf 745551)) (node (lf 8121098341) (lf 130853897093200) (lf 8121098341) (lf 8121098341))) (node (node (lf 14161240211) (lf 3359035) (lf 999920069864292432) (lf 14161240211)) (node (lf 4362477613) (lf 1026943873429831776) (lf 4362477613) (lf 4362477613)) (node (lf 12544308438262509879364) (lf 9298239976024551850036) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140203773452463) (lf 1153018271026380848) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102815008776339) (lf 3309929) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622745) (lf 1026906483658686492) (lf 12416622745) (lf 12416622745)) (node (lf 16846151899) (lf 9298185957018279116896) (lf 16846151899) (lf 16846151899)) (node (lf 8389566565) (lf 9445525677347623534606) (lf 8389566565) (lf 8389566565))) (node (node (lf 1318945) (lf 878307490923020316) (lf 1318945) (lf 1318945)) (node (lf 11806492703664705568800) (lf 8855337962174994251806) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 123710025212065) (lf 990869991333789710) (lf 123710025212065) (lf 123710025212065)) (node (lf 17249050869) (lf 6493974574551758274586) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 1153011673150914596) (lf 4764917767)) (node (lf 12416524453) (lf 1026927929907249210) (lf 12416524453) (lf 12416524453)) (node (lf 5436448837) (lf 1080973869248479276) (lf 5436448837) (lf 5436448837)) (node (lf 7315742819) (lf 693635715870965780) (lf 7315742819) (lf 7315742819))) (node (node (lf 954862087250813074) (lf 3260741) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1482931) (lf 1080990367493259366) (lf 1482931) (lf 1482931)) (node (lf 52232641470535) (lf 9150593972437638709312) (lf 52232641470535) (lf 52232641470535)) (node (lf 70926084202545) (lf 129751768203344) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10805813403) (lf 3539315) (lf 10805813403) (lf 10805813403)) (node (lf 1532059) (lf 7822284264148849655836) (lf 1532059) (lf 1532059)) (node (lf 105181121531399715726917660) (lf 9298276032309361573990) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 991351) (lf 1062927584633421838) (lf 991351) (lf 991351))) (node (node (lf 6509830169) (lf 1008893184392585246) (lf 6509830169) (lf 6509830169)) (node (lf 106115288670369) (lf 9371981904228622581790) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 1112479278651703328) (lf 15504007331) (lf 15504007331)) (node (lf 115457138711704186634616894) (lf 882790194729222170) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13423149190) (lf 3490073) (lf 999895880608383024) (lf 13423149190)) (node (lf 61027123585039) (lf 1116999922857476160) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449747535) (lf 1080990361923141676) (lf 7449747535) (lf 7449747535)) (node (lf 59930565189677) (lf 891797398010511386) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 14429642887) (lf 3244369) (lf 14429642887) (lf 14429642887)) (node (lf 9002839869819446395028) (lf 7822284261949826400280) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101255881) (lf 8855446071655795523656) (lf 15101255881) (lf 15101255881)) (node (lf 140753663541484) (lf 7231790287708884205582) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 8117288054694580748428) (lf 3506557) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105565599989916) (lf 9150593952646429409308) (lf 105565599989916) (lf 105565599989916)) (node (lf 69825498701855) (lf 98417297686564) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523849851) (lf 7305631310497920057364) (lf 8523849851) (lf 8523849851))) (node (node (lf 1008911880453079192) (lf 1008913530189774888) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926090784102505085681668) (lf 7379535391378320605224) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134706081079493) (lf 1153019921635999776) (lf 134706081079493) (lf 134706081079493)) (node (lf 70927023841345) (lf 8707601881097975398432) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 113261375897743) (lf 3440941) (lf 999906875724660804) (lf 113261375897743)) (node (lf 16040583343) (lf 1144024269602144328) (lf 16040583343) (lf 16040583343)) (node (lf 6510223433) (lf 8855392014166615818286) (lf 6510223433) (lf 6510223433)) (node (lf 1080994218402152652) (lf 792723703766319140) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1253525) (lf 3244381) (lf 1253525) (lf 1253525)) (node (lf 1368215) (lf 9150296715071022415900) (lf 1368215) (lf 1368215)) (node (lf 1117015867253227720) (lf 8855464092651374805076) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2056439) (lf 8191075022739054264334) (lf 2056439) (lf 2056439))) (node (node (lf 105014166282383) (lf 954870333587488792) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341855) (lf 756691601769955358) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 120958292688988) (lf 1843297) (lf 1843297)) (node (lf 70926889607261) (lf 8707655917696434176020) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 88255274414894044227608580) (lf 136352529055788) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486430125394151096454) (lf 9298113868637915480104) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 1153057306105086000) (lf 131407143297191) (lf 131407143297191)) (node (lf 70926084087873) (lf 8117459193125526880288) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1204359) (lf 9482770506747171700960) (lf 8191147092427720228900) (lf 1204359)) (node (lf 11745419399) (lf 1008913530995081268) (lf 11745419399) (lf 11745419399)) (node (lf 1695949) (lf 1080959575597105196) (lf 1695949) (lf 1695949)) (node (lf 8120999977) (lf 693632417336082446) (lf 8120999977) (lf 8120999977))) (node (node (lf 46731190542357) (lf 3506491) (lf 1062971565098647632) (lf 46731190542357)) (node (lf 106114751783081) (lf 1080987068958376032) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916741) (lf 9298113878533520130106) (lf 14295916741) (lf 14295916741)) (node (lf 9372026984762365821102) (lf 999906878811783236) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 981886983818403986) (lf 3260781) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711688377) (lf 7379481341585722294300) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 9298240000213807661152) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852433461) (lf 8191237152325639897102) (lf 7852433461) (lf 7852433461))) (node (node (lf 53328528793629) (lf 1008913529384468508) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575601) (lf 9150539910550412492830) (lf 12953575601) (lf 12953575601)) (node (lf 17248821469) (lf 806241100255068180) (lf 17248821469) (lf 17248821469)) (node (lf 139104664527069) (lf 8117288053041151606810) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1368199) (lf 3260687) (lf 8117450194722365145136) (lf 1368199)) (node (lf 12483674274) (lf 1144021520219095098) (lf 12483674274) (lf 12483674274)) (node (lf 7315497029) (lf 1008922871206674476) (lf 7315497029) (lf 7315497029)) (node (lf 16040960235) (lf 882786900220870676) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080579607) (lf 3227975) (lf 2080579607) (lf 2080579607)) (node (lf 1482805) (lf 1117024662070427760) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248573974) (lf 8855473088855513284672) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7584194609) (lf 1062970467734618204) (lf 7584194609) (lf 7584194609))) (node (node (lf 10537361549) (lf 3424633) (lf 10537361549) (lf 10537361549)) (node (lf 16845889723) (lf 8412616103305648078876) (lf 16845889723) (lf 16845889723)) (node (lf 123709890928797) (lf 9372081028500401651824) (lf 123709890928797) (lf 123709890928797)) (node (lf 2040055) (lf 9445723835731228196878) (lf 2040055) (lf 2040055))) (node (node (lf 123705863954589) (lf 1035935127282958366) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602264933327044768) (lf 9372080983420424912926) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6778806341) (lf 1112496870838009888) (lf 6778806341) (lf 6778806341)) (node (lf 141304358887615) (lf 891797393983979546) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 221195) (lf 3244315) (lf 8191345257408394657840) (lf 221195)) (node (lf 11879702695) (lf 954873085252239432) (lf 11879702695) (lf 11879702695)) (node (lf 5302181903) (lf 1135039055815114796) (lf 5302181903) (lf 5302181903)) (node (lf 68727060930605) (lf 1062934183850901530) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10330428900450345598996) (lf 3375445) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93696104730989123072213014) (lf 8486511163792654336024) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430052505) (lf 9150611991234194735176) (lf 14430052505) (lf 14430052505)) (node (lf 140753663525040) (lf 8707529813608332689422) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 52229017165839) (lf 3408255) (lf 52229017165839) (lf 52229017165839)) (node (lf 138550948823196) (lf 9150611967044938924060) (lf 138550948823196) (lf 138550948823196)) (node (lf 105785658228184424664121374) (lf 107761535320115) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523833451) (lf 8707583860102396117012) (lf 8523833451) (lf 8523833451))) (node (node (lf 1351843) (lf 1116999921246863400) (lf 1351843) (lf 1351843)) (node (lf 954875284611965122) (lf 9297996775047603634216) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1099008066820260036) (lf 135800692539428) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 70927023743073) (lf 8117360113933724549152) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 5436219407) (lf 3457327) (lf 8707854102468317904964) (lf 5436219407)) (node (lf 8781505959783715618958) (lf 1035944475614822484) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 9298167915131978907694) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 990882087370981412) (lf 1957999) (lf 1957999))) (node (node (lf 1515673) (lf 3162463) (lf 1515673) (lf 1515673)) (node (lf 1515577) (lf 7379454319987958022172) (lf 1515577) (lf 1515577)) (node (lf 1117015867253129368) (lf 9298194957620464107604) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2056419) (lf 7231862345302922264590) (lf 2056419) (lf 2056419))) (node (node (lf 122606218076311) (lf 1035935126880305176) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114341567) (lf 9150341752166807830558) (lf 17114341567) (lf 17114341567)) (node (lf 70925010329681) (lf 129754385711212) (lf 70925010329681) (lf 70925010329681)) (node (lf 68727329366109) (lf 8117450179329202356244) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 125906229469349) (lf 878304193596047406) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453701) (lf 9298167911833444024360) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720617126) (lf 1112511166905303108) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 141304359002337) (lf 999887084515360800) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1597587) (lf 9482770504547611443392) (lf 8117450188125295378468) (lf 1597587)) (node (lf 1384489) (lf 1116999922052169780) (lf 1384489) (lf 1384489)) (node (lf 1695939) (lf 900822184887795756) (lf 1695939) (lf 1695939)) (node (lf 7583899689) (lf 882783601685987342) (lf 7583899689) (lf 7583899689))) (node (node (lf 83418980732527781374738436) (lf 3408193) (lf 1153052355081388112) (lf 83418980732527781374738436)) (node (lf 105564995961000) (lf 1144037463741677664) (lf 105564995961000) (lf 105564995961000)) (node (lf 16443482325) (lf 9150620990736868098106) (lf 16443482325) (lf 16443482325)) (node (lf 7584211053) (lf 108861047046214) (lf 7584211053) (lf 7584211053))) (node (node (lf 51129505521691) (lf 3260783) (lf 51129505521691) (lf 51129505521691)) (node (lf 9150449853405299277976) (lf 9150368772665060474908) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725987057749) (lf 8855473108646722584676) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114357) (lf 891790796914212878) (lf 16712114357) (lf 16712114357))) (node (node (lf 4362346527) (lf 1116999920441557020) (lf 4362346527) (lf 4362346527)) (node (lf 141300197744817) (lf 8855446048566051340318) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564941984) (lf 81369229582356) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872513900345131228) (lf 9445453626350655242266) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355835527) (lf 3440913) (lf 9445615768031868780592) (lf 13355835527)) (node (lf 128655344124066) (lf 1008911876090257472) (lf 128655344124066) (lf 128655344124066)) (node (lf 13758931085) (lf 1144030862041055276) (lf 13758931085) (lf 13758931085)) (node (lf 16040943843) (lf 999880490532716564) (lf 16040943843) (lf 16040943843))) (node (node (lf 10268893331) (lf 3162443) (lf 10268893331) (lf 10268893331)) (node (lf 11363716797751741530132) (lf 1135043458626453624) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14967038151) (lf 9298276011418640646208) (lf 14967038151) (lf 14967038151)) (node (lf 8657969233) (lf 1071978766501003358) (lf 8657969233) (lf 8657969233))) (node (node (lf 10805813397) (lf 3539321) (lf 10805813397) (lf 10805813397)) (node (lf 16980123835) (lf 9298059818845317169180) (lf 16980123835) (lf 16980123835)) (node (lf 9298167940976811344028) (lf 78074721787918) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2039929) (lf 5903651739295679725588) (lf 2039929) (lf 2039929))) (node (node (lf 106113677893785) (lf 1144021518340046878) (lf 106113677893785) (lf 106113677893785)) (node (lf 811075) (lf 963862685005742120) (lf 811075) (lf 811075)) (node (lf 7315693605) (lf 135800424103968) (lf 7315693605) (lf 7315693605)) (node (lf 9445881521099734106302) (lf 1071941381092147226) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13691486349) (lf 3391773) (lf 8707863098672456384560) (lf 13691486349)) (node (lf 97318524477583) (lf 1026930679290298440) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966972615) (lf 1144052852273938476) (lf 14966972615) (lf 14966972615)) (node (lf 110016382146554406048989228) (lf 882793497290637344) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10268893333) (lf 3539285) (lf 10268893333) (lf 10268893333)) (node (lf 1515671) (lf 9298239960631389061144) (lf 1515671) (lf 1515671)) (node (lf 15101239449) (lf 9371981927318366765128) (lf 15101239449) (lf 15101239449)) (node (lf 1007699) (lf 7231817309306648477710) (lf 1007699) (lf 1007699))) (node (node (lf 86441664369572614550798358) (lf 3309953) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592303) (lf 9150620974244193681436) (lf 4362592303) (lf 4362592303)) (node (lf 140202699612319) (lf 108861046964275) (lf 140202699612319) (lf 140202699612319)) (node (lf 16980599003) (lf 7231862348601457147924) (lf 16980599003) (lf 16980599003))) (node (node (lf 1351717) (lf 107214866432044) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 8855337967672552390696) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 1112497971423395888) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 70926889590881) (lf 9445525687243228184608) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1204243) (lf 3473717) (lf 9445732872617296904260) (lf 1204243)) (node (lf 3288719405) (lf 1144030866671910996) (lf 3288719405) (lf 3288719405)) (node (lf 14295916691) (lf 8855473078959908634670) (lf 14295916691) (lf 14295916691)) (node (lf 110621361578709332567834702) (lf 1153011673956614180) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 85231410240267290920763402) (lf 3342687) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639541) (lf 8486258964412544385052) (lf 8120639541) (lf 8120639541)) (node (lf 6241869851) (lf 9298276022413756923988) (lf 6241869851) (lf 6241869851)) (node (lf 1859763) (lf 8707601871202370748430) (lf 1859763) (lf 1859763))) (node (node (lf 122606218043535) (lf 1144021517937393688) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 1026907583170314270) (lf 12819226783) (lf 12819226783)) (node (lf 53332555735073) (lf 140749501988992) (lf 53332555735073) (lf 53332555735073)) (node (lf 14020088513050675347548) (lf 990873288056635412) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125356406513826) (lf 963877534318641198) (lf 125356406513826) (lf 125356406513826)) (node (lf 1477224663142154308) (lf 9371972902526925963304) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 6913040457) (lf 1112519962998456388) (lf 6913040457) (lf 6913040457)) (node (lf 141304358904033) (lf 8191345248612301635616) (lf 141304358904033) (lf 141304358904033)))))) (node (node (node (node (node (lf 155653) (lf 141304224751809) (lf 8781650066171335786528) (lf 155653)) (node (lf 6912598055) (lf 1116999921649516590) (lf 6912598055) (lf 6912598055)) (node (lf 647245) (lf 9150666016837537234984) (lf 647245) (lf 647245)) (node (lf 8121016393) (lf 135804584968272) (lf 8121016393) (lf 8121016393))) (node (node (lf 14161191059) (lf 3424567) (lf 1062958370958999622) (lf 14161191059)) (node (lf 35737416605737) (lf 1117010368419266646) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327672045637) (lf 7822284277342989189172) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192058063) (lf 999895883695505456) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 87421711769747) (lf 3228003) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639513) (lf 900805692213264412) (lf 8120639513) (lf 8120639513)) (node (lf 16846135515) (lf 8855473100950141190230) (lf 16846135515) (lf 16846135515)) (node (lf 8121131109) (lf 8191147080333092323342) (lf 8121131109) (lf 8121131109))) (node (node (lf 8191210140627843104910) (lf 878297595318222876) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 70922862469153) (lf 8412580075608140677150) (lf 70922862469153) (lf 70922862469153)) (node (lf 12987084341976450596896) (lf 1112497969141694478) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 16980599021) (lf 8191345242015231868948) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4630814725) (lf 3326211) (lf 999889283538616356) (lf 4630814725)) (node (lf 11879653543) (lf 954870335869190202) (lf 11879653543) (lf 11879653543)) (node (lf 1925339) (lf 900825483422728236) (lf 1925339) (lf 1925339)) (node (lf 13282196226605524254760) (lf 1062927586781134862) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 117110136316053) (lf 3178821) (lf 117110136316053) (lf 117110136316053)) (node (lf 131954281685160) (lf 1135032463510175844) (lf 131954281685160) (lf 131954281685160)) (node (lf 121510330671253) (lf 9371846814931498893376) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584211025) (lf 1153030365654286406) (lf 7584211025) (lf 7584211025))) (node (node (lf 1279072873855819796) (lf 3359091) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 1564859) (lf 8486340029205837201436) (lf 1564859) (lf 1564859)) (node (lf 68725718556701) (lf 9150666050922397696102) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443547829) (lf 9445624756539425865742) (lf 16443547829) (lf 16443547829))) (node (node (lf 4362346525) (lf 900827138461597726) (lf 4362346525) (lf 4362346525)) (node (lf 12953460897) (lf 9371972897029367824414) (lf 12953460897) (lf 12953460897)) (node (lf 15504023779) (lf 882803943590625306) (lf 15504023779) (lf 15504023779)) (node (lf 69826438225983) (lf 792718202181648410) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 13490266265) (lf 3375385) (lf 8781541988576371720240) (lf 13490266265)) (node (lf 61026184060967) (lf 1035935129564659776) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 1080989262411497516) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 738675010679635994) (lf 1941613) (lf 1941613))) (node (node (lf 14429642899) (lf 3342667) (lf 14429642899) (lf 14429642899)) (node (lf 12148056213) (lf 7084261376612771282968) (lf 12148056213) (lf 12148056213)) (node (lf 14430150857) (lf 9371900862525073948744) (lf 14430150857) (lf 14430150857)) (node (lf 132507192107185) (lf 5903624714399380570126) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10537312397) (lf 3416479) (lf 10537312397) (lf 10537312397)) (node (lf 16980123829) (lf 9371900838335818137628) (lf 16980123829) (lf 16980123829)) (node (lf 69825498701915) (lf 135800021942298) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249018041) (lf 6051252713483388846100) (lf 17249018041) (lf 17249018041))) (node (node (lf 1008894837821505688) (lf 900827139132686376) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1613893) (lf 7822203205952626606120) (lf 1613893) (lf 1613893)) (node (lf 130307497681093) (lf 1062947929088426016) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023841401) (lf 738678305187987488) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 95668115988614) (lf 3375401) (lf 8707755023276515573828) (lf 95668115988614)) (node (lf 11745419407) (lf 1135017070347386952) (lf 11745419407) (lf 11745419407)) (node (lf 16040714383) (lf 9298059828740921819182) (lf 16040714383) (lf 16040714383)) (node (lf 132507057823949) (lf 1062937482385784864) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10805780629) (lf 3539287) (lf 10805780629) (lf 10805780629)) (node (lf 1564839) (lf 8264852999531353325596) (lf 1564839) (lf 1564839)) (node (lf 15101141145) (lf 9372081006510169096264) (lf 15101141145) (lf 15101141145)) (node (lf 2007267) (lf 7305631307199385174030) (lf 2007267) (lf 2007267))) (node (node (lf 122606352326811) (lf 878304192119652376) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341883) (lf 9298275991627431346204) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161129118) (lf 12013633616) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9372081034554964132026) (lf 7305703368091958116372) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88253503491431971867082756) (lf 125357412614188) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768159698950) (lf 8486457129393218813992) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927751) (lf 1062947930162167856) (lf 7449927751) (lf 7449927751)) (node (lf 70926621089889) (lf 8707745996286051516448) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 548871) (lf 141303956250817) (lf 7305703376888051138596) (lf 548871)) (node (lf 15503532199) (lf 900827139937992756) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 9372062974519473537064) (lf 876623) (lf 876623)) (node (lf 7584129097) (lf 135805658841168) (lf 7584129097) (lf 7584129097))) (node (node (lf 7748434236364146507923) (lf 3391803) (lf 1062970465587003472) (lf 7748434236364146507923)) (node (lf 7583703085) (lf 1035951066443415619) (lf 7583703085) (lf 7583703085)) (node (lf 12544308438262509879316) (lf 9371846811632964010042) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9372026984762366017742) (lf 891820487754694724) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 837756402579759250) (lf 3178861) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622837) (lf 1080949679992438812) (lf 16711622837) (lf 16711622837)) (node (lf 14967070875) (lf 8855473106447699329120) (lf 14967070875) (lf 14967070875)) (node (lf 8389566549) (lf 7305793436785970806798) (lf 8389566549) (lf 8389566549))) (node (node (lf 18144022470681) (lf 900827138327379996) (lf 18144022470681) (lf 18144022470681)) (node (lf 11806492703664705503264) (lf 9371846796239801221150) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 17248821471) (lf 1112518859862933518) (lf 17248821471) (lf 17248821471)) (node (lf 141304224653533) (lf 7231844337501482516506) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 8781641061171104284708) (lf 4765048839)) (node (lf 12416589993) (lf 1080971125435793466) (lf 12416589993) (lf 12416589993)) (node (lf 6241787981) (lf 1135017065582231596) (lf 6241787981) (lf 6241787981)) (node (lf 8255283307) (lf 720657313635237908) (lf 8255283307) (lf 8255283307))) (node (node (lf 954862087519248530) (lf 3293509) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1532083) (lf 1117019164512288870) (lf 1532083) (lf 1532083)) (node (lf 52232641372183) (lf 9298167925027583557696) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129856716849) (lf 130851279847504) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 121506840682651) (lf 3252619) (lf 121506840682651) (lf 121506840682651)) (node (lf 2056379) (lf 7822320292945868685340) (lf 2056379) (lf 2056379)) (node (lf 105181121517887267174711324) (lf 9372081023002843512934) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1040503) (lf 8191345238716696985614) (lf 1040503) (lf 1040503))) (node (node (lf 53330676293657) (lf 1008913529518686238) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197695665) (lf 9150666011339979096094) (lf 141300197695665) (lf 141300197695665)) (node (lf 8634112179769926238370) (lf 806241101060374560) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358985967) (lf 8191237158922709663770) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 109962438312070) (lf 3522841) (lf 1062946276331094064) (lf 109962438312070)) (node (lf 11142112670088899641358) (lf 1135014321366990912) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465167) (lf 1117019159478976556) (lf 5436465167) (lf 5436465167)) (node (lf 68726792478765) (lf 84671791235098) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7895918115861830975622) (lf 3260753) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516153) (lf 8412580072309605793816) (lf 516153) (lf 516153)) (node (lf 16711950551) (lf 9371954905720602493000) (lf 16711950551) (lf 16711950551)) (node (lf 132507124990128) (lf 7305577264003856629774) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1302559) (lf 3539325) (lf 1302559) (lf 1302559)) (node (lf 138551351525556) (lf 9298167905236374257692) (lf 138551351525556) (lf 138551351525556)) (node (lf 69825364418591) (lf 135800693030948) (lf 69825364418591) (lf 69825364418591)) (node (lf 8389615723) (lf 720657309608706068) (lf 8389615723) (lf 8389615723))) (node (node (lf 1008911880453062808) (lf 1026927928699289640) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 97926681079912863791333380) (lf 7822257249148155150376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134706081079461) (lf 882795694904606756) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023808625) (lf 7231916398394055458848) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 927837191354310790) (lf 3457325) (lf 1062957271447371844) (lf 927837191354310790)) (node (lf 16040452239) (lf 963886881576763476) (lf 16040452239) (lf 16040452239)) (node (lf 7583965257) (lf 9150539919346505515054) (lf 7583965257) (lf 7583965257)) (node (lf 1135039063399416012) (lf 882795696313892900) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 12416393365) (lf 3277149) (lf 12416393365) (lf 12416393365)) (node (lf 2023591) (lf 756690502258327580) (lf 2023591) (lf 2023591)) (node (lf 1008923978503880856) (lf 9298185950421209350228) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2023651) (lf 8707583856803861233678) (lf 2023651) (lf 2023651))) (node (node (lf 122606352326799) (lf 963877532842246168) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575611) (lf 7379454321087469649950) (lf 12953575611) (lf 12953575611)) (node (lf 53332690051153) (lf 135804451127388) (lf 53332690051153) (lf 53332690051153)) (node (lf 68727732019293) (lf 8781442893991406600212) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 99517145063587) (lf 138551552344108) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466154191170060422) (lf 9371900844932887904296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720846534) (lf 1112497972765573188) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 116061638510494949099438144) (lf 8707755003485306273824) (lf 116061638510494949099438144) (lf 116061638510494949099438144))))) (node (node (node (node (lf 1335431) (lf 9482770506747171700928) (lf 8707655926492527198244) (lf 1335431)) (node (lf 15503581351) (lf 1026927929504596020) (lf 15503581351) (lf 15503581351)) (node (lf 1679555) (lf 1116988373152940076) (lf 1679555) (lf 1679555)) (node (lf 6778593321) (lf 720654015100354574) (lf 6778593321) (lf 6778593321))) (node (node (lf 46732801155093) (lf 3522875) (lf 1071978764487606352) (lf 46732801155093)) (node (lf 132503030849705) (lf 1117015865977405536) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295916693) (lf 8855446063959214129210) (lf 14295916693) (lf 14295916693)) (node (lf 9372026984762097385646) (lf 1062957273595084868) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 981886983952621714) (lf 3309933) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416524441) (lf 7822203199355556839452) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 9372026976508780085344) (lf 1810525) (lf 1810525)) (node (lf 16980582645) (lf 8707745986390446866446) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214846489) (lf 1026927927893983260) (lf 2214846489) (lf 2214846489)) (node (lf 12953575585) (lf 9298113863140357341214) (lf 12953575585) (lf 12953575585)) (node (lf 15101304993) (lf 1112485874916261908) (lf 15101304993) (lf 15101304993)) (node (lf 16980549869) (lf 8191075029336124031002) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1630343) (lf 3326223) (lf 8191237171017337569328) (lf 1630343)) (node (lf 15704899746) (lf 900827140743299136) (lf 15704899746) (lf 15704899746)) (node (lf 7315628109) (lf 1080980466318344236) (lf 7315628109) (lf 7315628109)) (node (lf 15906726115) (lf 891794099475628052) (lf 15906726115) (lf 15906726115))) (node (node (lf 5838675991) (lf 3293511) (lf 5838675991) (lf 5838675991)) (node (lf 31339638464533) (lf 1135039060579942512) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038163) (lf 9150666030031676768320) (lf 14967038163) (lf 14967038163)) (node (lf 70926084186193) (lf 1071977666989375580) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 121506572230797) (lf 3449251) (lf 121506572230797) (lf 121506572230797)) (node (lf 16845856923) (lf 8486403079600620503068) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218653) (lf 9372081032898448162936) (lf 139103322218653) (lf 139103322218653)) (node (lf 2089207) (lf 8781650056275731136526) (lf 2089207) (lf 2089207))) (node (node (lf 106113677910169) (lf 1080971123556745246) (lf 106113677910169) (lf 106113677910169)) (node (lf 565315) (lf 783718697226567720) (lf 565315) (lf 565315)) (node (lf 59930162520101) (lf 891811143248035872) (lf 59930162520101) (lf 59930162520101)) (node (lf 140204578824415) (lf 990876586591518746) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1278093) (lf 3277083) (lf 8707854091473201627184) (lf 1278093)) (node (lf 12819243183) (lf 963880284506996808) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 1144046255204073516) (lf 7449862223) (lf 7449862223)) (node (lf 68726792429613) (lf 1071941383105658906) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1261038683667218452) (lf 3391829) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1515699) (lf 8855446045267516456984) (lf 1515699) (lf 1515699)) (node (lf 16711868569) (lf 9371972920119112007752) (lf 16711868569) (lf 16711868569)) (node (lf 1007733) (lf 5903651735997144842254) (lf 1007733) (lf 1007733))) (node (node (lf 52228882915343) (lf 3441023) (lf 52228882915343) (lf 52228882915343)) (node (lf 138551351476380) (lf 9298185919634883772444) (lf 138551351476380) (lf 138551351476380)) (node (lf 105785658228184424395685918) (lf 107764153155652) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8523833403) (lf 8781370836397368541204) (lf 8523833403) (lf 8523833403))) (node (node (lf 15235063971) (lf 1135014319756378152) (lf 15235063971) (lf 15235063971)) (node (lf 1026932878649893058) (lf 8486367057400671240232) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1099008066820260004) (lf 882803945067020336) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70927023743041) (lf 8191147090228696973344) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 5436219425) (lf 3375413) (lf 9445723865418042146884) (lf 5436219425)) (node (lf 1450033) (lf 1080980471888609364) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 8855464071760653877294) (lf 6107619411) (lf 6107619411)) (node (lf 69826572574823) (lf 999889286625738788) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1269787) (lf 3211615) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 7822176177757792567324) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867118911640) (lf 9150666041026793046100) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2056403) (lf 738668409583337486) (lf 2056403) (lf 2056403))) (node (node (lf 105014032031887) (lf 1080971123154092056) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325103) (lf 900806791724892190) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 135805524869228) (lf 53332689952801) (lf 53332689952801)) (node (lf 14020102025499227619436) (lf 8707745989688981749780) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 98967322140834) (lf 878307492130979886) (lf 98967322140834) (lf 98967322140834)) (node (lf 4899528773) (lf 8486529186987256873000) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 1062957276212330564) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304359002305) (lf 1062937480238071840) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1597603) (lf 9482761497348356702400) (lf 8707745998485074772004) (lf 1597603)) (node (lf 3288670245) (lf 1135014320561684532) (lf 3288670245) (lf 3288670245)) (node (lf 1794255) (lf 954865381221548076) (lf 1794255) (lf 1794255)) (node (lf 8120770601) (lf 891790800940744718) (lf 8120770601) (lf 8120770601))) (node (node (lf 83418980840614172431630340) (lf 3440961) (lf 9445732885811436437596) (lf 83418980840614172431630340)) (node (lf 1080969475564880040) (lf 1035953271707844708) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14832803989) (lf 9150666026733141884986) (lf 14832803989) (lf 14832803989)) (node (lf 70926084202605) (lf 990900779068653638) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 51129237069845) (lf 3285391) (lf 51129237069845) (lf 51129237069845)) (node (lf 1531963) (lf 9297942725255005323292) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 9150621013826612281444) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549861) (lf 8117459183229922230286) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509830175) (lf 1135014318951071772) (lf 6509830175) (lf 6509830175)) (node (lf 141300197744801) (lf 9298167906335885885470) (lf 141300197744801) (lf 141300197744801)) (node (lf 1859683) (lf 135799618797588) (lf 1859683) (lf 1859683)) (node (lf 2089087) (lf 6493992588950267789338) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355901063) (lf 3490065) (lf 891809488611885104) (lf 13355901063)) (node (lf 59926672416805) (lf 1008913531800387648) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906611405) (lf 1117010363385823276) (lf 15906611405) (lf 15906611405)) (node (lf 16846282987) (lf 1062930885316018196) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671562903) (lf 3195211) (lf 10671562903) (lf 10671562903)) (node (lf 93091568007182266614972436) (lf 1144050657881211000) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967038103) (lf 9372062987713613070400) (lf 14967038103) (lf 14967038103)) (node (lf 8657969201) (lf 1153043559793819742) (lf 8657969201) (lf 8657969201))) (node (node (lf 121506840682645) (lf 3187075) (lf 121506840682645) (lf 121506840682645)) (node (lf 12550840477) (lf 9371846795140289593372) (lf 12550840477) (lf 12550840477)) (node (lf 9298167940976811278492) (lf 135799216635918) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658034745) (lf 6493947549655459119124) (lf 8658034745) (lf 8658034745))) (node (node (lf 123705863938201) (lf 107213658357800) (lf 123705863938201) (lf 123705863938201)) (node (lf 1614019) (lf 1035920280117411880) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 990879885126164512) (lf 7852564517) (lf 7852564517)) (node (lf 9445881521099733975230) (lf 1153006175592775706) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13691486349) (lf 3490077) (lf 9445732861622180626480) (lf 13691486349)) (node (lf 131403519221927) (lf 1035937872303685643) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714439) (lf 8855274920576303972398) (lf 16040714439) (lf 16040714439)) (node (lf 110016824881924623630434348) (lf 891800696545394720) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10268893333) (lf 3359063) (lf 10268893333) (lf 10268893333)) (node (lf 2023609) (lf 9372026936926361485336) (lf 2023609) (lf 2023609)) (node (lf 16711852233) (lf 9150666034429723279432) (lf 16711852233) (lf 16711852233)) (node (lf 679987) (lf 693632413309550606) (lf 679987) (lf 679987))) (node (node (lf 86441664369572614550765582) (lf 878287699444989976) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362592287) (lf 9298194926834138529820) (lf 4362592287) (lf 4362592287)) (node (lf 140202699579551) (lf 108863664783430) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980598971) (lf 738671708118220820) (lf 16980598971) (lf 16980598971))) (node (node (lf 29140078370853) (lf 107215269134380) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687899719) (lf 9150485872852442087464) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820014244) (lf 98418102501424) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 70926889590849) (lf 7305793446681575456800) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1812111379) (lf 3506485) (lf 8781713136357328388164) (lf 1812111379)) (node (lf 62125695688749) (lf 1008923977362178134) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 9298194936729743179822) (lf 14430134419) (lf 14430134419)) (node (lf 110620845065368920025317422) (lf 882802293383659568) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 85232590831888008332066826) (lf 3375457) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543145) (lf 8855193845887406506012) (lf 4362543145) (lf 4362543145)) (node (lf 8255168603) (lf 9372062998708729348180) (lf 8255168603) (lf 8255168603)) (node (lf 1728691) (lf 7231916388498450808846) (lf 1728691) (lf 1728691))) (node (node (lf 122608365592719) (lf 711654507528044572) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325167) (lf 1080950779504066590) (lf 17114325167) (lf 17114325167)) (node (lf 70925010313249) (lf 140754065391744) (lf 70925010313249) (lf 70925010313249)) (node (lf 14020102025498824900700) (lf 999880487445594132) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 125356406538405) (lf 1008913530592428078) (lf 125356406538405) (lf 125356406538405)) (node (lf 13490512069) (lf 8855473075661373751336) (lf 13490512069) (lf 13490512069)) (node (lf 6913040425) (lf 108863664291910) (lf 6913040425) (lf 6913040425)) (node (lf 141304358904001) (lf 8707854082677108604960) (lf 141304358904001) (lf 141304358904001)))))) (node (node (node (node (node (lf 90119) (lf 141304224686305) (lf 9445732852826087604256) (lf 90119)) (node (lf 11342766243) (lf 1135014320159031342) (lf 11342766243) (lf 11342766243)) (node (lf 745549) (lf 9298239969427482083368) (lf 745549) (lf 745549)) (node (lf 8121016361) (lf 129754385449040) (lf 8121016361) (lf 8121016361))) (node (node (lf 10403111059) (lf 3506487) (lf 1071965570347958342) (lf 10403111059)) (node (lf 3288703017) (lf 1135024766928781398) (lf 3288703017) (lf 3288703017)) (node (lf 51132995510293) (lf 9371846808334429126708) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192058031) (lf 1062946278478807088) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 102815008792731) (lf 3211625) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 954848888547016732) (lf 12953526453) (lf 12953526453)) (node (lf 14832853147) (lf 9150621006130030886998) (lf 14832853147) (lf 14832853147)) (node (lf 8121131093) (lf 8707655914397899292686) (lf 8121131093) (lf 8121131093))) (node (node (lf 8191210140627843072142) (lf 878300893853155356) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11806208975238511067168) (lf 8265042151815214858270) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 12987084341976316379168) (lf 135799216144398) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 16980599005) (lf 8707854076080038838292) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1062939679261327396) (lf 1105927)) (node (lf 101716705222821) (lf 963877535123947578) (lf 101716705222821) (lf 101716705222821)) (node (lf 1053962173398220994) (lf 1080969471201902636) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1925227) (lf 1071934786035892238) (lf 1925227) (lf 1925227))) (node (node (lf 810733705035423890) (lf 3195205) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 434227) (lf 1144039662764933220) (lf 434227) (lf 434227)) (node (lf 9003002017000365523092) (lf 8486511185782886891584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584210993) (lf 120955675050064) (lf 7584210993) (lf 7584210993))) (node (node (lf 88521223397525) (lf 3391859) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325083) (lf 8855274910680699322396) (lf 12819325083) (lf 12819325083)) (node (lf 105181121531399715726983244) (lf 9298240003512342544486) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16443416757) (lf 990869989521752078) (lf 16443416757) (lf 16443416757))) (node (node (lf 6509830173) (lf 954870333990141982) (lf 6509830173) (lf 6509830173)) (node (lf 17248559281) (lf 8855473070163815612446) (lf 17248559281) (lf 17248559281)) (node (lf 15772459235) (lf 135800021450778) (lf 15772459235) (lf 15772459235)) (node (lf 115457138711704186634747998) (lf 8707655920994969059354) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 11275534470) (lf 3408153) (lf 9445624775231123537968) (lf 11275534470)) (node (lf 61027123601455) (lf 1080969471201927232) (lf 61027123601455) (lf 61027123601455)) (node (lf 5436465223) (lf 1135032458745249836) (lf 5436465223) (lf 5436465223)) (node (lf 68727060930667) (lf 792718206208180250) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10671546503) (lf 3178833) (lf 10671546503) (lf 10671546503)) (node (lf 16443154597) (lf 1080947480969183256) (lf 16443154597) (lf 16443154597)) (node (lf 16711868629) (lf 9371909869724328706120) (lf 16711868629) (lf 16711868629)) (node (lf 141303419363505) (lf 6051198666989325418510) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 121506572181645) (lf 3441021) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980123805) (lf 8412724189696705167388) (lf 16980123805) (lf 16980123805)) (node (lf 69825498701911) (lf 98417029251104) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058410315284664) (lf 6493974571253223391252) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8265006124671624773784) (lf 954870334661230632) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 55531042054213) (lf 8486285992607378423848) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497681061) (lf 1112518861070893088) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023841393) (lf 8117306070738196004896) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 113260302033030) (lf 3457321) (lf 9445624786226239815748) (lf 113260302033030)) (node (lf 16040452263) (lf 1144024264971190283) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998018190) (lf 9371846805035894243374) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9298240007368016167116) (lf 1071944681640542240) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10805780629) (lf 3178845) (lf 10805780629) (lf 10805780629)) (node (lf 1564823) (lf 8412426952121298173980) (lf 1564823) (lf 1564823)) (node (lf 16711950489) (lf 8412724220483030745172) (lf 16711950489) (lf 16711950489)) (node (lf 2007251) (lf 720654011073822734) (lf 2007251) (lf 2007251))) (node (node (lf 88521357582479) (lf 878307490654584856) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228243487) (lf 9372062967922403770396) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918370892693662) (lf 9396215888) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2072701) (lf 792714903646765076) (lf 2072701) (lf 2072701))) (node (node (lf 88255274378863047984037892) (lf 126456924258348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489772093634) (lf 8855392010868080934952) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6912794663) (lf 1112519961656279088) (lf 6912794663) (lf 6912794663)) (node (lf 70926621089857) (lf 8781532972581023940640) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 548883) (lf 141303956119745) (lf 792723699739787300) (lf 548883)) (node (lf 11745419427) (lf 954870335466537012) (lf 11745419427) (lf 11745419427)) (node (lf 876635) (lf 9372080988917983051816) (lf 876635) (lf 876635)) (node (lf 7584129065) (lf 1153057309192093790) (lf 7584129065) (lf 7584129065))) (node (node (lf 1220629) (lf 3440955) (lf 1071977664975962192) (lf 1220629)) (node (lf 4362477609) (lf 1035951072684589152) (lf 4362477609) (lf 4362477609)) (node (lf 12544308434414017740820) (lf 8855392020763685584954) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9372026984762366017710) (lf 107761535418436) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 981871590655615122) (lf 3195245) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526441) (lf 1116978477548273692) (lf 12953526441) (lf 12953526441)) (node (lf 14698569883) (lf 9298194964217533874272) (lf 14698569883) (lf 14698569883)) (node (lf 8389566517) (lf 882783597659455502) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214846493) (lf 954870333855924252) (lf 2214846493) (lf 2214846493)) (node (lf 96718788228421268019740704) (lf 8265096195010743402526) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15101321377) (lf 806232304161914900) (lf 15101321377) (lf 15101321377)) (node (lf 17249050861) (lf 7305631313796454940698) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1171591) (lf 3162383) (lf 7305793455477668479024) (lf 1171591)) (node (lf 828759099802173604) (lf 1116999922454822970) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7315529805) (lf 1144024264971190316) (lf 7315529805) (lf 7315529805)) (node (lf 7449960547) (lf 738671712144752660) (lf 7449960547) (lf 7449960547))) (node (node (lf 954862087519273109) (lf 3162439) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1466531) (lf 1135033563021803622) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672278) (lf 9371954901322555981888) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8657969261) (lf 140746884644944) (lf 8657969261) (lf 8657969261))) (node (node (lf 10537361557) (lf 3375481) (lf 10537361557) (lf 10537361557)) (node (lf 16845856923) (lf 7896107269240841109532) (lf 16845856923) (lf 16845856923)) (node (lf 105181121531399715324264476) (lf 9298276037806919712880) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 974951) (lf 8707854072781503954958) (lf 974951) (lf 974951))) (node (node (lf 6510092321) (lf 1026907583170502686) (lf 6510092321) (lf 6510092321)) (node (lf 141300197695649) (lf 9298239963929923944478) (lf 141300197695649) (lf 141300197695649)) (node (lf 1876069) (lf 1112485875721568288) (lf 1876069) (lf 1876069)) (node (lf 141304358985951) (lf 8707745992987516633114) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 13423149208) (lf 3162395) (lf 1071953475720052784) (lf 13423149208)) (node (lf 11142328850567662002214) (lf 1144019866924638272) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6375989319) (lf 1135033558256893996) (lf 6375989319) (lf 6375989319)) (node (lf 68727060930661) (lf 990876589812842522) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1253401) (lf 3293521) (lf 1253401) (lf 1253401)) (node (lf 466967) (lf 8855337958876459368472) (lf 466967) (lf 466967)) (node (lf 15101255833) (lf 8486529204579442917448) (lf 15101255833) (lf 15101255833)) (node (lf 1153054011731837104) (lf 666610815545278478) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 18144022454287) (lf 3359103) (lf 18144022454287) (lf 18144022454287)) (node (lf 1135012671697354908) (lf 8486529180390187106332) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 105785658228184424664186958) (lf 98418102992944) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8389615707) (lf 8117288049742616723476) (lf 8389615707) (lf 8389615707))) (node (node (lf 1335331) (lf 1035935127954047016) (lf 1335331) (lf 1335331)) (node (lf 97926681115943859833552900) (lf 8855274917277769089064) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307497435301) (lf 1112496871106445348) (lf 130307497435301) (lf 130307497435301)) (node (lf 70927023808609) (lf 7305703374689027883040) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 3288604687) (lf 3506477) (lf 1071964470836330564) (lf 3288604687)) (node (lf 131403384938639) (lf 1008922877850550356) (lf 131403384938639) (lf 131403384938639)) (node (lf 7584096337) (lf 9298113871936450363438) (lf 7584096337) (lf 7584096337)) (node (lf 1135037413930598604) (lf 891802895568650276) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12416458905) (lf 3293533) (lf 12416458905) (lf 12416458905)) (node (lf 2023575) (lf 6420223628153316507676) (lf 2023575) (lf 2023575)) (node (lf 1117015867253227672) (lf 8855473099850629562452) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2023635) (lf 8781370833098833657870) (lf 2023635) (lf 2023635))) (node (node (lf 122608365609119) (lf 1008913529116033048) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575599) (lf 8486258965512056012830) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329693) (lf 122057804316766) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889558109) (lf 9445525680646158417940) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 125905424130211) (lf 139651063988268) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466157489704943750) (lf 8486511172588747358248) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720846502) (lf 107764152664132) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141304359002361) (lf 8781541979780278698016) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1597575) (lf 9482770506747171569856) (lf 8781442902787499622436) (lf 1597575)) (node (lf 15503515783) (lf 1035935128759353396) (lf 15503515783) (lf 15503515783)) (node (lf 1794253) (lf 1144009971319816236) (lf 1794253) (lf 1794253)) (node (lf 8121098313) (lf 738668413609869326) (lf 8121098313) (lf 8121098313))) (node (node (lf 46732801187861) (lf 3350935) (lf 1153043558988234832) (lf 46732801187861)) (node (lf 132504104607919) (lf 1135030264486920288) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510330785941) (lf 9371972912422530613306) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372022478413690945710) (lf 1071964472849842244) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1286173) (lf 3211631) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 8412499009715336232988) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057755) (lf 9298276029010826690656) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114405) (lf 8781532962685419290638) (lf 16712114405) (lf 16712114405))) (node (node (lf 35736342749209) (lf 1035935127148740636) (lf 35736342749209) (lf 35736342749209)) (node (lf 17248559295) (lf 8412724190796216795166) (lf 17248559295) (lf 17248559295)) (node (lf 141302345474209) (lf 882803943187972116) (lf 141302345474209) (lf 141302345474209)) (node (lf 16980549853) (lf 8707583863400931000346) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 10134610055) (lf 3375377) (lf 8707746005082144538672) (lf 10134610055)) (node (lf 15704998062) (lf 954870336271843392) (lf 15704998062) (lf 15704998062)) (node (lf 14832738501) (lf 1117009263874179116) (lf 14832738501) (lf 14832738501)) (node (lf 16846266603) (lf 81373256351764) (lf 16846266603) (lf 16846266603))) (node (node (lf 5838659603) (lf 3342663) (lf 5838659603) (lf 5838659603)) (node (lf 11363446580124630417428) (lf 1144046255204073483) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14430134471) (lf 9298239982621621616704) (lf 14430134471) (lf 14430134471)) (node (lf 70926084186161) (lf 1153042460282191964) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14832345243) (lf 3473785) (lf 14832345243) (lf 14832345243)) (node (lf 12953542837) (lf 8855337961075482624028) (lf 12953542837) (lf 12953542837)) (node (lf 9298167940976811344076) (lf 78074721230862) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2023655) (lf 9445732842930482954254) (lf 2023655) (lf 2023655))) (node (node (lf 123705863954585) (lf 1116999920575774750) (lf 123705863954585) (lf 123705863954585)) (node (lf 581699) (lf 837761893560320040) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1112497970349654048) (lf 7852630117) (lf 7852630117)) (node (lf 140203773386943) (lf 999883785980477466) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13691486349) (lf 3293467) (lf 8781641067768174051376) (lf 13691486349)) (node (lf 11879702671) (lf 1008916274136809539) (lf 11879702671) (lf 11879702671)) (node (lf 6375989263) (lf 1135043453861691436) (lf 6375989263) (lf 6375989263)) (node (lf 110016824881924623630630988) (lf 738678309214519328) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1261038684137005078) (lf 3424597) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1564857) (lf 8855464059666025971736) (lf 1564857) (lf 1564857)) (node (lf 15101239497) (lf 8855473093253559795784) (lf 15101239497) (lf 15101239497)) (node (lf 958547) (lf 6051225688587089690638) (lf 958547) (lf 958547))) (node (node (lf 52231030431759) (lf 3506559) (lf 52231030431759) (lf 52231030431759)) (node (lf 1564735) (lf 9371972895929856196636) (lf 1564735) (lf 1564735)) (node (lf 140202833862871) (lf 107761535737924) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114833147) (lf 9445453623052120358932) (lf 17114833147) (lf 17114833147))) (node (node (lf 1368227) (lf 1144021519011135528) (lf 1368227) (lf 1368227)) (node (lf 1026937276696404162) (lf 8412616109902717845544) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1062975421309026468) (lf 1112496871911751728) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 70927023611969) (lf 8707655924293503942688) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 149536802865166) (lf 3391797) (lf 8707863109667572662340) (lf 149536802865166)) (node (lf 26941189365801) (lf 1117009268907638868) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150867) (lf 9298185929530488422446) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574767) (lf 1062939681409040420) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 32437673631771) (lf 3277151) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639465) (lf 8264898035527627112476) (lf 3825639465) (lf 3825639465)) (node (lf 6376104027) (lf 9298239993616737894484) (lf 6376104027) (lf 6376104027)) (node (lf 2056371) (lf 8117306060842591354894) (lf 2056371) (lf 2056371))) (node (node (lf 122606218076303) (lf 1116999920173121560) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325087) (lf 954849988058644510) (lf 12819325087) (lf 12819325087)) (node (lf 70925010329633) (lf 130853897338990) (lf 70925010329633) (lf 70925010329633)) (node (lf 14020102025499227619420) (lf 9445615752638705991700) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 125355601207458) (lf 900827139535339566) (lf 125355601207458) (lf 125355601207458)) (node (lf 5436416071) (lf 8855464068462118993960) (lf 5436416071) (lf 5436416071)) (node (lf 7584145509) (lf 1112518863486812228) (lf 7584145509) (lf 7584145509)) (node (lf 141304358969585) (lf 1071944679627030560) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 106663500726406) (lf 3162371) (lf 891802891542118436) (lf 106663500726406)) (node (lf 3825541157) (lf 1144021519816441908) (lf 3825541157) (lf 3825541157)) (node (lf 1925327) (lf 1080966172666970156) (lf 1925327) (lf 1925327)) (node (lf 13282196226605658701896) (lf 78074721468430) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 83418980840616371454885892) (lf 3506497) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131953275027624) (lf 1080989262411497483) (lf 131953275027624) (lf 131953275027624)) (node (lf 16443416773) (lf 9298239979323086733370) (lf 16443416773) (lf 16443416773)) (node (lf 62129856946257) (lf 999907978323411014) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 51129505521685) (lf 3309935) (lf 51129505521685) (lf 51129505521685)) (node (lf 1414197357364863026) (lf 7084360458003596869660) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 68725987057741) (lf 9150666049822886068324) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980549845) (lf 8191246159524894654478) (lf 16980549845) (lf 16980549845))) (node (node (lf 53330676293663) (lf 1144021518205829148) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953526449) (lf 8855464062964560855070) (lf 12953526449) (lf 12953526449)) (node (lf 6913040483) (lf 806232304564568090) (lf 6913040483) (lf 6913040483)) (node (lf 70927023824991) (lf 7231862351899992031258) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 13356032135) (lf 3178773) (lf 8117459201921619902512) (lf 13356032135)) (node (lf 164933992316973) (lf 1026926274868174912) (lf 164933992316973) (lf 164933992316973)) (node (lf 14832738445) (lf 1026943867054456876) (lf 14832738445) (lf 14832738445)) (node (lf 1958123) (lf 1071938084570775572) (lf 1958123) (lf 1958123))) (node (node (lf 10268893319) (lf 3244363) (lf 10268893319) (lf 10268893319)) (node (lf 12416622757) (lf 1144052856904466556) (lf 12416622757) (lf 12416622757)) (node (lf 14430036119) (lf 9372081002112122585152) (lf 14430036119) (lf 14430036119)) (node (lf 7583965233) (lf 1071986463082397804) (lf 7583965233) (lf 7583965233))) (node (node (lf 10805813389) (lf 3219847) (lf 10805813389) (lf 10805813389)) (node (lf 16980074677) (lf 8412670146501176623132) (lf 16980074677) (lf 16980074677)) (node (lf 9298154428528259072156) (lf 98416223944724) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 13872528070710259515448) (lf 7231817312605183361044) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 123708011454621) (lf 878300894658461736) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630403) (lf 1080956277062205480) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 990890335050367008) (lf 6778560549) (lf 6778560549)) (node (lf 9445881518900173848766) (lf 8707854079378573721626) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1171471) (lf 3490079) (lf 8781713125362212110384) (lf 1171471)) (node (lf 105015240155279) (lf 1035937878545055816) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893165199) (lf 9150422825756193669166) (lf 13893165199) (lf 13893165199)) (node (lf 110016824881924623227781164) (lf 87970326118432) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10805780631) (lf 3408215) (lf 10805780631) (lf 10805780631)) (node (lf 1564851) (lf 6198817663272125448220) (lf 1564851) (lf 1564851)) (node (lf 14295834777) (lf 9298239987019668127816) (lf 14295834777) (lf 14295834777)) (node (lf 111830139851395718072385586) (lf 8707556835206096961550) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521357615255) (lf 878288798956634136) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523358271) (lf 9150666010240467468316) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161194702) (lf 108861047365702) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17114816747) (lf 8117306064141126238228) (lf 17114816747) (lf 17114816747))) (node (node (lf 55528357437477) (lf 109964249595948) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768226848834) (lf 9298059825442386935848) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892455) (lf 135801497845808) (lf 1892455) (lf 1892455)) (node (lf 70926889525345) (lf 882793493264105504) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 5570256915) (lf 3522869) (lf 9445795923012080205892) (lf 5570256915)) (node (lf 3288719401) (lf 1026938375871692886) (lf 3288719401) (lf 3288719401)) (node (lf 8043744303020015894674) (lf 9298239972726016966702) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110621361578709332567638062) (lf 891809492638416944) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 85232590957989897477251082) (lf 3490145) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543129) (lf 9150341751067296202780) (lf 4362543129) (lf 4362543129)) (node (lf 6376087579) (lf 9372081013107238862932) (lf 6376087579) (lf 6376087579)) (node (lf 9224480056518695862450) (lf 7305703364793423233038) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7010483411371519295630) (lf 878288799225069596) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325151) (lf 1116979577059901470) (lf 17114325151) (lf 17114325151)) (node (lf 70925010214945) (lf 806232303759261710) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224768237) (lf 1062930883168305172) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1368103) (lf 1026927929101942830) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 9150620980841263448104) (lf 13490512069) (lf 13490512069)) (node (lf 8121098343) (lf 135802974240838) (lf 8121098343) (lf 8121098343)) (node (lf 141304358772929) (lf 8781641058972081029152) (lf 141304358772929) (lf 141304358772929)))))))
set_option maxRecDepth 524288 in
private def p35744 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x394914c4010091482e282920aa44f074c00f5225845a08940b1922382be0bc290dc0e5240208b4112918b2436070a910c14d00c90eae0b091090392004c04383990756019490fc25b05e1247e47c891ea43b1e8433f426388ca098a90dd18b07320a4c178803700c947b607881cc886f10dc1de849923d948661d589118062244290bc39904c20a8a90ac2292339244601982f08c3f179430f458b88c214042c585608cb7244432d52138c7e484612c8234a1a30b4c36f90d11105483e01c826f00d148360b882f0a417140c37f5089a112113c228909491130b4c451888890a324fc4285209803202aa8ebc64123ad0f561de83d4a40f28f452887cf149523b6476891d1155481618e91b68ec31d843de520384d20bc2900c02f008d47fe2be852aa3fb09b431f8234909f0fc4024483f909e026c49e883ea3f703c40e551f98272039c0e251f783a608e28fac4770dfd47ce31f91a2924f249c36f51f18c7e1a4a8f7c3bd087647b620183d2a3d700540fb485f9202217a8f4c52923cf23a44644841925a21028f2c84f127a2292470c93511c1478e1e18641084d478632186410dfd45f6280917ca3bf00bc02551dd884e18ee31e863b0dfd4226492908708aa420a492c44b0892422246ac92511a9476e00d8426a3b3143408851d783b208ea8d0c591234147563db8564a3a71ec434951d187861bfa8e7c63f084d471609491c500ad47360178068a39715bc29551c9858602aa8e3c3af0395471620b810ea387039402451c183a607d28dfc02f237b09b403448e9927e23a28ddc26d237318fc88651b78c7e08ea8dac02f00cd050621f814100ad46ce39c87350ad146c639c87350abd46be20c8265235b075c11a51ab85c21bec2f7490b92160f328d4c1430399098e1318068a34f126c3a184ee90ab247442a51a58d8e1a4a8d1c1d3047546863d885648f031e043c586fea33f00d41ff83eaa33b074c0fb519b894202a28ccc13b0151465e48a88ee875f0e741d782f0a32b10548c9c2b1055e007a8c8c21b0099463e40e8689102d129621b84a507a5463621e8639084d462e0b3816b05e1245647c89148acf10ec02e45638ace10742b15189883e10942b051278e6a0de489347bd8e6a1ef28c3c40307ad46163a5872d0f8e19dc3d45183902a136440c51818b2a14f28bfc2db05ae06228bec58b0a7923164628410a2f7229c464517989ce0122487c93f121d45de89482baa2eb0dcc3fe83b286430aa407b832092a30aa4190494f92a2253a3a3c733062e1d1a8b9c4ff02aa03f28b8c2e70765229e49f88a6a2df23cc49e88c691432284451894ca2db03ac0244879926a21e28b5c0950575222e4a8888aa2d308342f8516791360e1a8b2c5690b35458e05c84730961458639a85570f7a0b9c2605131a2620aea8afc7330e8d44963999124a2bb03c40e3515b89221bfa8acc71d0cc61e6a8abc371076545560788048a2a71ccc18b9124a2a30df4348487f86b60e1a415c82b10fd0aee15382baa29f1cd43ab87b8a29b251446a514b9cba396c1f98e5ea29304747c65147a2820352413c827111a0c7a433c92310cd451644e8933926a24ca8a1c0d7228320a449c493790ce248c49b513f90ee24c289ec1dd1e89160642685811056240a0c2c49d015906060c082e7030944ee08e8e42a27320ac450513781e2011a424c935109144d6399871722560b643a351338e661c6c1868746a26344b40694925928a211a416c82d124a1b7a897c8dd108944b643b8846a25716942f85129913621de4a28876a24f1d8c3de4881905a220416950c985a6432442251258e2a1d1a891c6f705e144863ab86fea23f1c94165511d81e20132425c0cd05e120a6414884aa2370ab439a87630dfd0b2e15582caa23303ac026511786c244563a8831e91bb254446e51138eae1eea888c6392219443e2ca80e7027a0732886c1d30469442e04d88ab1087247442151098a0e043a883c6f30ba944161ad838f05a6432444c45dd8e6e08442d585ee8baf175c37285dca20732bc68a87e71a31440665a8d2f0f9634c287fc083021d43f639185d2a1f71ffc1b987bc875b04e402b439b875a0e6c17850f989760fa2485c8ad0c42208e411890aa1ef110402c4911922222a649688a889671cc42594147887e051c02b425184a243d61698871126a22121f5c3bf07d543ce21d8058a1e30c3c18a81caa1df243c49f890690e7248c43950ed841a17ca875c2150b4a17ba874c06700d2012c02480c906f60c5485a50e784b21a42872c91d11d9438e1da84330b8200941e650e18c66109a86fc0e5014d4376456886391f2218a86dc5090dfd4366286842683cf009410e85bf03cd435e025804921ab0c5411750d3895e1b7c46f90d1928a249a457c93d115d433e00a804aa19b1a8432d50cb85a621d4864c9511101431e114804aa1730dfc3ab90b8905f24f441750c581be0bc2861c93d109d4306428893f106142fe2dd865aa17b146c386877691ff240447f431f85520c7a85dc473095d42e639a85590fe61ef285bc4610d2942d639b820d05e142ce232806ca16307bc00f50af88760f52856c7350d1642ae10a85f4a15342a4692860f17fd42a62fb85fd1809429e2fb85fb19b9429610685eea1470bd4850c2a703c60ae2683c72f0e62341a62fc35906b6317a84fc2f50711) (ReplayFast.packedGroup 6 0x480a0f3d2b521ba079a998c5511182239a997c53d0a721c7c3ac86fea65b01f4984532b8ec60de43dd532986ee044a954c023255105de231817723694c9e288850f264b17142e586fea6470ff41e953218b82433298dc02f243e24fc98d531f8b1214da98ec17d00d505d6861930882e3095c032817102ea24fc178931b81d24802866c629219948b6017922ca61b0ef421c83d507a61714948930d242d4c6607980e305e14c5e364866ca62b13ec984857124af430c92b531388aa2212496c3e9125a0faa90fc067243e01a2988c02f22c5480e1329202a43f0dec90f530f805e431a947c571251d4c362888426a61707c400f530982a24c1e27f80fca393164c29b40ed81da472294dc4392535475622891d4a41b05d4906530588e612bc246914d11bd4c0e21c84a107a54c0691f83d4a5ff03a448852fd81da4bee06e82f0928b04c44a252f9807e0bc297bc08325eb1274979c0eb01514bc625a847ea5df18cc86c52ed83b216b294dc5cf25354bae11a823904124ba61ba8272a5cf110402e52e5861e08ba971c25304694b860f6801ea5bf029c39380a8a5bb05b423191b4a5b711948d5918b23694b6624e80aea5af16540e252d588a217941ef46358c6e18d437f52c5887a4b12969c1dd15e94b460ec85d8a59f1b243c6866ca59b184457f52cb84da08ea964c8bb11e94b1e1de8439084d4b16335866f0f1a1b42945c45125154b0e288833502254afe21c92bea58313840e652bf8b9e0f5295ec63904694aee28786fea57309b4888529b8c664a6a954c43125514ade22f8068a56b0fd495651bd88ca46f2959c40300914ac601781b102d6059c957c93f008d4ab62df83cca55703c494152a9890e0f2a953c81d10364a963ab87c0a5470de43b187c0a54316942f7529f8826107c335529d80ce00dc178529b8d8a19aa94cc85508214a5e0178229226d4a5612b9110a52713fc462885901f94a4631b8635242f124c24f86fea1771b14114829f242e0a9412e90c521754a3e27b8528a18b03bc862528b8b7e0fd4945528d915e2292945c3cd0bca229445783e2a513073c11c52878872172c337871f07b1037e1d8859105420a9412a893f01be05a4927526589424992942c293046949be937927ca5070ffc01a8048a5031ec42af527f88ca46fa93ec07d023a03f293dc2f1018f030c063801ea4f301f407e527781e216640e252758e46129a939c4350ee21adc32f4649890e008c21a8853218622a4473923d0c9214b2938c487004610d4326864b0a5a23b491e526fa3ca48f2936c0a924d7004c0245269914a13ec44250d988c24362933c7230ba9499620183d2a4c743040315261806a007a92fc4c907d120860e7831d0471040611a8237039e0c744108853020149762098056a4b703c402752599052035a92bc8e70a51495624083d2a4a724440235251884a1a32927c3b1039549361c5888d1135492e27b88c4a493189c121910ca48f13ec07f52458806013a921c89512b149060938944a47f17242e886fe92571434495523d890e0f3a91dc7170b4a175291cc7b1103148de06f893ea46b247c33e5233806a0ffc0255231a18613ec07e800f1109486627d920f80fa04028eac5e507c546861f1867d22e7247c45a51638452011a87cc399243143a60728046a177486402350a788ba0fa284fc4652369422620f823492b7117c01d806c928b020c05449438c52092433f493f844a08b4178493d88be00ec0334935806a0efc913490b876a242a496c02f21d124ae23091a0925311848ea49278e62458a492c05322e5248e22d90f887970ed41e543cf876a0f3a1e4c3b507910f361da83cc895f1cc425749098e6242ea39fc72b0e7d12c639884b08f571cb43d547a78e5a1e9a3d4c72d0f510f961db83e486470aa4191410380a6040a07dc05301f50406029810081ff014c07f43df876e0f7a1f1c3b707c524062fc90a681fb014c07e42b7854e0ada15cc2a705710af615382bc80c7014403143e1876e0f8246bc359213d228e8448447124922564518894909b228c42648bf926a22fa441c9351105225e49a88d68023225c0084859912e216241ac897106922ee49f88ba90c324fc43048e39202238a46cc90111b12176480885c907b240441e486d924621b2482c945124d23e64a28942911b25144464869928a21a242dc94510b523ce47c895a8b4724b42d14821925a2082461c92d121122ce49688b2910b24f4442481f927a207a460c93d11e51b7e49586de917f24a436f45a3920a168a208c8c1082122f645f8410917722f4208488791861042442c8bb08210b4e44382d291072214169482591060b4a008c825002120864108010903f207c0085187877a461a8c2c369230945a639b9168a2271cd4889512b8e6e44aa87dc73521f543ae39b90eaa1db1cdc87643ef877e0fba1f3c3bf07cd1ee639a87b88f831cd43e047bb8e6a1eea23fc3c108fd0f4e1de83d28f7f1cd43df408d856202322f8c7370be142ae39b90aa8beb1cdc2fa45ed8e6e17b2851c7112145429639b90a48bdf1cdc2f745f38e6e17ca1f6c3bf07d90fa61df83e88b5b0f0c2d643d9877a0f621ebc3bd07ad130639c84c0a357119490746f18de246aa252c3bd094948be40091529a0f1cac68350af877a42ba916c25700d124762a9891b11ef247447b522b806a)) (q (ReplayFast.packedGroup 6 0x4edc02d548b8076117ca4292b708020fac34386cca91301d47f2545b8076233ca2d891f081e19eaa42d06d1d2a521478a947780e251da9eec42d27b9521e01491d4a90b4d4474a5483883208e2a40c423003d46a607891a8a6d34da4238547f802a17741f5547d806a0faaa3dc5a50bd951e61198019022551dea338fe4a8eb033c2b581caa8e74734a38c41300b151be27d814f01fd51b608a8019046551ae017822d044a462c03251a9874a46a2a34c00901f9057e043815f021d519e09f8054a8cb0b140fa5463844607440fa54618102036c055545f8c72512aa2ec5cd0b8e1bfaa2dc45f119e231c48f88c10aa6153c0a684a900da0fbc12185df0d0151660d9893ca8af0ea41d286d0a0f3112c2249078a8ab112c21592a922f64dfaa29c2a906c62222a28c32b046d476e288832f23b54d4602c841326a107560fb81fd03aa0b1c37f544f89f6046c07e544d805e473499f93d8a7d312a49f4544b83a60cac11c4661887a1094330853ea893074c1195447879623b4293544580ce072c01b8039075d510e8659394873f1e3c3344227873e089c152538f8a024d9e21e9366a31b14048c642cf85f24e3a06cc0b91211034606c82cf01a151063a587a6a5f30bec39f403d807a4be2868c43b07a5321607584f4963f48240fd4acb83a607ea564c47309192b0658f8ac1012602446424ac195822b2404b8aca8b3f167c868543f8076117c1f451dba3b6044a9e8c45327a12c7e5608b1f012a2caaa1ec149015d50ee383873ea87314c438f879a9df715641bf87be9de750e477985b91df550e62df85bb1e2950de106804aa7ff1cac18280b311052f769ff8bdd0bfe2f62a0bc43308563aaa0c2c2ab05620612982c5492609197e052941684a3081412840bb817e02ec00f46598cb2102432f54359a7a01cc6b4542181e25082a19c26704d60bc2a18c143285f1e4429d542d843a2fdaa15d41f1a9d50a642a88cca84f10cc2dc83f9079950960398e16a8471b0c9c45141a282035aa10c1432785507e6b280731a71437674780731c3507ae1e690dd03d5507639c873309dd506e062801ea8331cdc39a8696a82f1c9c16554159c2201cc71b54139d0e38940398eaaa823075c117540f8186007aa06c74b272e1ddc47c8952a817126c905540990561b7aa03c54712114fd6014845300c54fc69fa93f0a80b1c3c15d877d10562532a01c60716b132663038c98a803222c4a053ff8c32180c66c53fd8c02185c30d8bfea7f7113477f53f9884a10749fbc7370e6a1a329fad3f527ee186c3068bf8a7ef4fd460286151a3d4fd630b861d0c222fda9f9c91100994fc69f893f319a2184c66e53f38c1e186466953f197b62f743058bd6a7df18a42258884a34b1ec48d253ed82564eda9f5c14d095215529f4c14d0ac14f9e0a681caa7cb00d48aa53e3914e4aa29f0c239046a0dd413382f0a7bf00d41f453dd89ee112445d454180520f8a29dc53b082e15029edc0490096082486a53d98092012c1049318a7af1e842a953d5887e01629e9c3a505414f4601483e0a79f0a5411a53cd87fe24b293ec4fb24f94f2e31c8238a79304fc02b53c791da14b29e2c59927870ea40e648f190b223c29e0c16f03954efe1e588ed0a514ef60b091b4a77710ac1e553b981d20b0405353b78832105c9dac32b02264ece00c8238a763012402580bd127d497692e91cca75f13fc93c53ad88ca01a29d5c32b022547b61d8859923d94ea623291cca74f00bc1314671a26607d2334c669083219c29d2c687042a17ba481c209045d161606b8585109a240a9d1c0b505f2034c422884711ba21dc25786d705754e8600f9193041e0bc23adc0b30332035a3acc7590eb6109a9cfc3690f5101ae138816b00d54e763ab87f30f354e6e3aa8950a7331c342928776a56f00ec95b53978e961ea29cac70d05fe45aa9c9c03507d2133c02447f18fe20df43449112a283450439f53918d061efa9c7c09501a54e369c68bdd17b217e45eb538da71a184c3038ccea71b33642fe8cd2a2df1124238916f0a9d4e2e3ee83010e7e45141c553898c6619b29c3c7570f79472e27b91caa70b14042308426917b0edc45e53838ada11c285bc7b1216d4e063d08d148f830dfc3e0537f8af21aa423853678b264d9a9bec47126f7145c32b537582524dd29bcc47f0c691976442890d0cb946268c4855f06fe1eea994d32921fd1b7636e84ae875704b41d553778922126c31a537582ca0712940c46125014dce2089371a1ca149a9b7c12702ca43fa0b6c46302da019a9b6c16503914dae1d882a491a320d44685369910a231a45ed1d50c5222f29b3c78d0a6d4d9623893639166232a9b0c4fb11754a4e03e9292a6bf232c23851dd877e47729aec01300994d6e2868186a1b318fc86c52cb8c7e4b2a9acd2c90aa14d2e11e934aa6af03ac90041e7804a079a9a5c62926964c829aac43b24c9487e90f935382f6019a9a8c25700b201a420c801504694d3e2858643084d4d36285850926494d2e48a8886a69300942e083cea68f254c3d448bd916622f29a2c4bf07d14d0e31986c326831ec4346533fa36a0dec8e6533d88c605f48da51dd88ba477299dc401125b117c01a892c924700d41df840112454ce621f813500ad4cde2188487255223b4947452f8ee215f4297533580c6090c11b533381e6) (ReplayFast.packedGroup 6 0x18a42f2867d122e246448788c3219a0a1c31055b1805e56be0e9810b80d2106c20f8463003e08ec03280c3021556b69d68e66ab57074c88681f503ee1904a8555a9a9f60f2231dc63b0d2d569e89f92f8ab4b18a432d55a3804a087448555a1889215d4238559f8aba205aac8c22b2b214c760e982c52936518c98e543d858a50f2abac3bf2afa4cea6edc45f2ae937666ec87370e720fc401783ed1bb60fd46ff5583922a4c8493f8e0c9bb71ce439b83f1005e0fb41f98db700ea376aac0c3f92b0149e608c9278a40b4814081427189f609c2859ce6500ea3a1a6ecd5831bb200bc8c983bf07ea37f26ecc3f32166376403a8db4a16700bc1df91928cbb18a4350865c84e3046c294417d84e205f4859559d8f6216342b2559ba4fe3ab29a5c3b52695564e0e99592ab334fbc4635597810e0452acac0751cfd564e1958232ab230b0c0fa455182a213fc2a8558f80a613fc94c932cab1b22344125589823e5622ac5c083025e029aac4c487251d561e2838110a6b313dc2b89358a63b0bc4901931caabf014caaf558586560d42ac1d5830826117c1fc80592b01042e1bb810b0305560e1f8944cab030fd474d557fa81614e43cb920aa81714f4a05853aaafb00bc8c9557b86e20a82abcc2ab055e07ea9a9c03726a540968119337204955de20b84250cd955d639b873900760fba330c43d0cd219843375573880255c6078956caadf097c0b58064aadb54bc027556ba552479493e4e0f8ada15e4707520181ca4802ab4c29528d5559e31c866aa9a7112c2238fee82f700dc0bd84bd01bb020406e80cca00f15b42bc9006a63754bc95b825f04b624f422f83bf005e534c900919301d24c6ca9c95658e6e0fbaa97c22d256e097c12d893d08be0efc9d3802f232654e41f787370bba54baab1c43d0cce109429b55238826548aab0c44b0d4a11c2aafc4ff1109557698880f3243d556e27d84f71f6d55660759201045a487e231802f243d555e27f815101fd555631c8257046d554e31c825728a1554615882ad022542762ba857f2139553e1158046aa9b04ac0b0950eaa9700bc8e1554983f60cfc337550f8c72543aaa3c2c51595551620b84250cdd550e00e81f4aa830afc0fe553f8826107c337553d8dc61bcc2ec529da3164a72a9dc4910a7d54e639c80c905e14b4631c82392a4e4b42a9bc33b047145f621e8799028645f290ec455243954d62f295338d4654c63d08d28aa5f00bca07893eaa5b1c742ec552b81d64c42a69c0db240149be011926ea463014c91854c7a29e534aa37c713298d22863ee88a0a7df10bc9f7539388024e4a9bfc44b26fd4a2e012928aa62b046c98a4649881e1922938c40f24e1250e3508942a1431c2c85053fd823651ba5eed3fd17b950862cb9420aa530c5c48152b5804a4ad2990c4332641168e1dd85a2a47b008c91e54b985f652e2a58c35f296115062298540a94b0d94a5254318b2e50c29a4c43326914e6e1b2939aa5e31424978492b82ca24aa90cc11d2431196e219865b0799549e31c91f6a5db1904976465f8616197aa92c7170e8d548e20f866caa431bfc16381faa93310f4a4c551f874a0a92a8ec3f523a9546e8bd83cca5ef04c497b551986de09caa8bc79929fd545631c866caa27090c888551189ee1542a87c32b27660432a86c56f27ad542e39285d2aa130964a28524181ca49028a8d1510d19541e2d290a4a233100488c550588724992a81c57b0a5154061ff83d4a64308f4990531f8a024c7aa7fc507026e14faa7ec42b08961a9495a94fba2f611c299bc11f266d53e6095832702c6043291bd4f9009248dc02554f9806600c4862893f009d53de19d8341038553ce0b294f2a9eb0c9412a8232a9e71434095810ea9e318e41928236a9df03948b154eda63201328aac02f22a953ae2f2890aa9d3095ca3554e78bca346aa72c3f321c5538e051801ea9c313dc29551d187824742996c1192659537e31f8236a3c70ef421391e30c86485aa6ec3b709ee113c44254db8ab21ef29b7c50d26dd4c4e27b9312a9b30fdc8ea469586ca1d5418f92430f511a3e34a841f0d1d535e041810ca9ab12f42b054d38f7e449c1b98350a9a309648dc54cf8ea21ddaa66c7110575532e08e8eb2a993152406c54c7812e147456454c5860a50eaa61c9330e7d5306381873ea97f03240c454bd89c2029aa56c0b501a51c2638494aca9771c3c15d48a186021c0c3a8838b11421dd2a5cc70905714be638492f8a96f08a40fb54b58ea22542a59c37d0f7d52c63e594af8e961eaaa56d14525f152ae414875aa95322644a787a88f071e0ca2e538b8e064e2aa53c7910a7952963aa87aaa9471b5c25754a18d8a4e22a4fc3090e4a07cc165549d8d921e3c33648658f56253c43254998f3219b2a45c1610252471402b80130826019a9ecc37b27b1521641a88faa183055449290c127e941de106822e80d7521481b86991bea37dc8369499291601cc03a8f151d2a3f94232802f235601ac9d4949d02824b7496d90c51f5e41cc83b8049008e1b4c27d842d0ada0fc418b830f08e216648c781cd11921d9c08b88e90a55522e22684471e2a522c832549d82c2427aa4dc2bf045607d2a4cd4850d99525e28393aaa92b1e5c37f548f8a0e04dca47549385e2480c1928232a92312fc2f582f0a91f0cac088548d8266))) (q (q (ReplayFast.packedGroup 6 0x2fc47fb90091f892fc602a8059188a10fc11e9025028a3d724a2c02f03a601648d78413082a4cfc8da91cd003e030c4a24ad9a4fe00bc231933d26a6473456c8ff70c521a846d08fc504ca251256cc463239a4d4c99e927f0d9a00bc1e28265128a4f6c2eb826508c64d4c01785b90d662a848c9920315b201141878ad7035232c256cc04712464c646e88dfd1c160094228820e928b2fc47ac8f3d008d24b6adf93ac8f13006403d92048cb703a4ad8417b826a05ec73881951bb2438c45689152642566a0bdc13502f610046b2892c84df086c310417b832a04d46ec8e9b02f63aa4227927f1d5a000c0758e370046083a0bdc1351d3635940ca802f1bb20f14231935300d2019c1bd95bf275a09bc0bd8eac841f17941074003889e10cc2f2820f0002000c01188bd1c6e13dc27f8ea71c9a12744a2417b88a2118c6b285e5041e008c71b817b2639083e2dc86a10c5210cc1e6865b121622b413b9234832b04d46ec8eab1c0e4cec0ca927f2132409c84283c50bae1b3410e85bf0d4e179468d90ed17ed06568428ff524fe426436686a70bca065484993d5211a4cdc7bf80eb26ae43b456c81a1028a2d620cace07005e0f142318177267a57248da91cd289a3ee40239357275a053427284d309be3dfc107956b0f12423209acdd92aea42cc09a81951eda444a8abc4fb27dd444e02a8059082610fc0998145236a3f4c7c58f47029a55aa82fd427115a2294454891f115e232c33d83df0a8e11c282dc047043643b44858ad900460342822d59908e140263148da09f3b22b448a86589edb1ae47b680f301c63e7493f900928e5405e02992929f3b3db4806802f01e6038c1348f9c9edb1ae401783c5008e405c2eb927f0d9a16e4a3982091eda08ba820d4fb21c5405e01780470456088c806826917e2074c02c8413082a503c8da500da39a107c8864c7598ea0a046585009805e0f142eb86cd0b722a848c992029f3b09945f84f6d861e3d96658828b18893d66104822b17e13cf618591c09bcb1704ad24bf197e20bc26f0c087003d368601285c1047a196a63dc2ab055e07e2566d1e52659065603a8acd18f6065435880eb18f610ac6f085b927aa368446488a721c60f340118f589bc303ac63d842b27aa368446488c7115e229ca13800100463d94a8e91bb1ed9364e27284df0a6d31ee2238449208106563588075159a10ac1e28c7b0bae16e40ca8da11192231c45388af21c60f3480680012a3a49fc80b4195805e011c0ca927f0d99065656b81ab035206546848cb1173e164c187915698f710ac9ea8da11192214445385b9079a0f2400280230902364ca388c7a9b270ac415580ab1b25368623895a10af6414a63dd1b5029a4cfc01780470456088c90695bf018657140558f69289e3cf2566c463239a2b3407986b11b42082463d822e9b432b348ef84df09a6139407580f308c646d40a691cd26a605dc6f28f9d266636846f0956b1b253e761e285d708c647349a9802f087e140429b855f24061fc48c985b91541379623191cd267a00bc1e2826527591e2621f850100ae14dc2af834922261d5c0fc87890ba647442d38426959b118c8e686b1159a112c223826d20892b3623191cd005e011c10491b5029a05dc21583c527aa31ec2eb822f061e16e456684711192214445390e3284e3e746f29010959b06bc0d58acc9bcb0014a274c7b805e57245f8d19500b104d685995751bb210ac5f888a51152430c45788cb18f63f5c7f686bf088e11c46f290030ada3ff421f814700ae3d4c08b81351f2e13fc03e80fd029a152484f92d5201137967f68dc5005e118c9a991cd1bca011cae48fcb0b7e568c2f2826d201137966e2933298f72fc445488cb085631ec8da909f08c601d482d905f0d4a568263dcbf11152232c2158c7b00ea416c2ba956124fe417a63dcbf11152232c215802f08c6473463d91bf0d9a43b403a90431bca417c9ec86a50bca558402281ab15b146fe23191be98f7118c8e6933d005e0994023931900ea37925f8cbf128e246d25f8c42b005e2fc46e28fd71fda1afc95a8fcb2b96402436685e52b9a43b45559227018656fc1b8837b19660a0463d55cda6ae3d4c95493d51ff9572e2158fed256a46ec7e54bf197e201d482155c988c64cf49a995bea61300949564bf1a4fe01d421592b5202a417c2f286a51bca1b34ae4905b0aea568446488c710a222bca8e800100120f345f8822b044643b49068cd71f4e011498481a115b12fc601791df008e13942748bf10c263442ae4cde5005e0f14231933d26a64734a2695bf008e4d5c9d684e91ed60854692802317fa184c1e655c7828a0152ae2c1ed003e570e20a8058a75b011c98c82ab055e1ba437d85d303f142ce9d690b2ab83036c04080a8ab7f08ac11182f0ab7b0cb411d55bb825e044aadcc0bd05e156c616180a6ab5b074ca3253adab5a1ac4aba8e7f088e39646ec93ad048609b474486290bca19f448b8919114e22ccad853ad805e56e49d68e88ab731ac4215806908c63a14ad088c9118e229c45795b1a84e0004a8e55adaaea10ac6ec86b92b6216e4ad680751cba395cad1826d0bca399aad6cdd90b721ae4215802f00ea397472b95a30bca56b2adbc5e519ad56d600f8081240556cea3d8cd6ab631ae4aba842b1bb201d472e84470b7256c4121826d1cce) (ReplayFast.packedGroup 6 0x4f5a330c7990cc148d62f2923511594bfe02592ff009d57761b98692abb7096c12f9318aba30974ae855d9874e0a92aebc2ab055e07d2aeac25507260a6a873c63f21cd574e11495acaba309841785497826e525a82bc2ab20ad46de12c91b6ab9f163494051f184b247c2ae6c3a70541572e15682af0475572612b93d2ab8b0e9414d55b18ae611c222dc16508b5459e43b9166ab4b073c90955a387e2496a050c8ab10860282acdc0150091566620890e50a59562e01a83ecab0f0b14a32801921bd560e19f8238aa9f090c9fa51a98b2a46a2934d2692551542606780a0a9c318a434e8656a92318a434d8656a8e701f440f54718c7e5422859c59521653e762e08f9d21c550f635a8470a85f0ec4150540f8452496a9ecc7330e6a206a9d6c16502560cac8ec538388ba207440c87450f6600f41f4949107d5158612c82a088b712ec22d8560a7031f040e3515b8936456a9a5c03b07d147fe3b891fea67b141c09b853ca6770b14ac55333a2f65582990c1d32406042a98ec57129c14b6e017820f25b54bc60a4853aa5270524a1752778b322062096c12d2b0d49be1d4812b038d489e2ca849d0a7548160e98143046a106429e51cd895203328e3c44f2abd46fe15d912d01a146ee3c0834ca35f0fd484344fd8c6213f44425197842a17ca8abc71d0bb53db62258f6ca22703ac6e450d381e654e2859c1430a75416e3218234a0af0c1c178503f8752072a7b2c4fb24dd041616080ae8007000c7b28104a04b1154aaf4003820a519c0014125805e0192001c1251d023aac082802f25ba03c48aa8ea908023a6c8de80031d5940266b588f124f93db6314867c8cb3465c32c4f6587e245526f2c69f1bc93d662b68e0fa55223b46b54d6f829a24f26b5c4fb090e04742944d038b32471a092c10528ce0492658d03f0bca415a63ac7390e6a158a092c3f902492b5e45d8916907717943104125824a3a1c93f8e890d3e0414215812524fe03c4017818b00be01dc41d884915ae10048aa4ad79cfe3a2474386cd0b72179482d492d88924e0a367c12d038911a6a7d92a8841f03bcaa74125824a083a1efc13b07420b040e684d7015d083e10783df0d72041496e83c50bae16e493f86cd125a334423486cf07520e543df8d6f1a46132c0dc8d030a9a2e7a367ccb118ea0a3c4818bf688d304141d083df041e16e41e285d70d7249fc3668f64841f00bc08280f1008e08ac111915507be1ae496e83c5041e04ec16280a7015e0ac425184d7038a07348c583a90dda35b43698e0f0b72174c684420f805e041407880470456455420083df0d720f1410784490d9e11a437e86e90df655f469f8d6b094e174c2dc848714e11b3e1e287390dc21bb437787331ada35042e984a709de121c2dc85990da633aa234c02f008e08ac11186b908560ed48c592db236a107420f84690ad611c446488c7114e2b5c09586cf0046509a56bc42b076a070c1ca82f102be074c11c833703f616bc1e680230d9f38e4715817b1c7d11a60e281cb067247da107d2dd1d3e111c10741258d9e04142ca851501e20f7c35c818b078a050c0e683a90bae1b4c2dc846915ae2d4404780d1024a216c4234f3d8e6613ca234c1050b2a03c40a181cd07420ea40e2816b0d9e0f7c35c92dd078a175c36985b919a234242008469041e15cc6be8d6f1af64b6a6b7c7bf08921ae42158d09153e348c2b985451cf64d2c761492d9cea402475d46cf87be1ae4367420fa5ba35c471d8e9f1ade008c96d820f1d751b3e017810501e2011c111859525ba0f140a18dc9038a07340b5816702c20ea436986cf0b7224b42b98a931a1255f48588f3d0dde0232496cd7d1af624b2367cd711ade24b21efc10507be39dc36792dd1d723acc2b6844908563d6471e922b1d424ad435f94fa9eb34b7475c8eb309ee15b4224842b090e4aa445588a921ca232c2948471022e532c3608e531d82058493b46cf820a165407892dd1d7235cc6ba8143038a07340b583a907423b0496d86c10ae63afc36787bf27010f7e08292dd1d7211246b98d75005e10ac35f80f122aa3d6402384011d66088c1158ea10ada462c96d847100ca3afc87686cd119e231c12185e5123e22bc5d386810a9a0f7a7acd2dd1d7235cc6ba802f0b2a03c48aa80470802088c1158ea123164b6c35f91b500ca072c75f90ed0d9a106c1b785e52b7e2e9c68681d30a92007c0628d049e7b00bc2ca80f1038a011c0b581672b7d3826040801e9bbf18a422888849bb318a422888ba9ba7121424190d29ba30dcc3df4dab892a36aa6e4c49d2879371e0a884ff0aa536ae04292f09b470204a494bf1a40608d20bdc05322ad04d62d783c8820b376409a817b1ad238246ef81051ba6438cac188ac820b1bbc177802f020905ee09a8dd9216605ec02c8413236a05345f84d958ad611c25f8d3d51bc601540a281331b2a55ac6d1417b8dde0bbc0178bf10d7205ec03a8dc90c5236846d5810583a6015402c8413082a46d400f8105028a02325f8c0751b8d05ee23287350e6e09b431f8696826b37641da813502f63a04826843324fe413c3148945201e438c4528bf120961154aaf948d1f492fc62318177236a3e940a690e3114a430c9ea904924fa2b6602a81451ecd065698c804682f704d46ec819502f649fc1e286cd15b225142eb85b90d66)) (q (ReplayFast.packedGroup 6 0x3ec73b8d731aea4c44aed900c81f74d4407d4f5988563d621d5c3f907ea42120b0c46326a5040e01783bf1bb6587c8c9931881f74e9c07d8e3f07564e9c08183f12ae258b2081d3a725ba3aec2228ebf005e438c45290c304ae01a4032841f029a058472a84ff00fa040c18e823687574e9c07d8d771d5a0eac1f8962d08be24f495b934b2ada096c12f90d287574e9c07d8e67088a3afc21990e31152232c35895a12aaa3aea07dc445282e0eac07d95732b010eae07d92dd076a00bc1d5862921c62294ab980f104ae01940b094e9255f00bc12b806502ce48b420f95cb0b8255bc012869f008e4abc10d94eb1ac153a675490251c990eae07d92dd088a3aac6b98e3d1aea3ae422593090d4a229445490c311965584b07892d0ad63b04759924f01e20eacb05814d1ca6045c9d740fb804a1114a74821b2a5e560407d8eab1d361704b00c5e50d36242a07dd4e92a5e5604116821b004a03ec94a85e50b7e581207dc44b29d254bcac08225045a11141da802f274e379434f862921c62294454922d04ae232c20f8065046e11c4ae5814d063a42249069617204a38ec861902500fa03ec0d38e62a9d353a41f891dea9d353a4aaac463245953a622283b529d2397c7548e371d561154314958f1c9a095c91694ef883e5142a74c445274e58746f2869f21c622a412b88cb05360e9cb0c4de59cca588475c4d45804a3792222c3c5005e43dc222956f29d23514a7792011a9a352c11682252aa9351622294e92c0235142159602ac0343dc9d38e791af25802b01d0f71ce235a4b00d3110452584c12d96009a8b53a422290f72ae603c4ac093111c5e35346a58e6f1ce2008c2f286a51a8a00bc222956f043608b4112956912164a742d7929eaaf738fc72a956b1d695556a35962f253953f691695552c0655eaa74c44521ee4e9c6a294fd1af235dca7454fd9a8a0894116844521ee03c4a7e842b2c4a35a46b2859528d6462c14981caa9fb11146a290f72a5e560410d802504ae18e4ae5946b2b9a35842df94fcac4f1bb42ec4d45805e44dc2224d439a8a350c178557b84ae4af2a99d5d71a951116222922ca9fb179448586a50d463aba94acd611aba487a844c0251ac23524a7e8d709c13214447a8552888b43dc1e2802f274e111422f8463211258c49ab9295045239e47388e571cea382421586a52b421b2414a88cf118e019448f88c1029a58e294ac3c521124d5c10d802f21ee58c4231845f088a4e9c0ed8e090d321b2414a8065029a58ec01296351d5a3a6c910c5bf29d538269ab8225045a00bc20d91931c12097cabd8064a113118c22f8413088a43dc01793a72b024a5410d82292442422473c8e711c5e39bc72b8e750d4a008c2f295a11216095c46788c70b5e019448f88c12ace05343649638a443117c9d3929521da118c22290f7005e10acb128ead1d361794a9986990d920a54910963aaa673aa475695230f1a3abc8a79532a113009494a821b21ee117cac08463274e42247568e9b2c5216fc2f2890b0d321a8ca91878d1d5d422684490f708be560423184450d321b24b1a5089a52a08a41e2929f2a461c742ec85a92111588e98c9310a52b095c87b845f2b02118c222802f274e019414f814d0d321b24b1d96372c4e4a5473896232c51589e87b845f2b02118c9d38e792c46589a94ad0f708be56042228463274e00bc032814d053e1a64364963b2c32231c46088cf123e58dc94a96399cde395c73a8e7b0bca15d43d09638ac77101c204842b1cbe3ab474d8ea91d5e17943d08577123b247433d5637ab021114b1b8e5f1d5a3a6c7548eaf261217943d08577115a229448f88c12c7319ec2078552ac6f1114b1ad6192c6723244539308ac0700640ec92092c0654fab18d31b2b0158be20d9193045208b414a8e08ac5b3ab41f98ea2ac5715ec2b68e62ac53397c71b8ea9266e3a9ab13ce671c7e3ad499b8ebaac4b10ac2188ea6ac474c3c988843d083a1e646c95621a6121a9445488cb2b41587e200956cac3b112c2248ebaac371aec761561988e25864ad0857f1d79586673495b11cc5585e0128e4b1c8639547288e4d29fb15d4a7e56158ada53f2b09c02f2ade4c44aeb90c4ac23095c14d560f8d7656c2927c0f10b32493ab06c7a10d5215cc2ca8d14ac170ec42cb81ccac13157440d52f582924bd2a7fc799087a53fc26b95fe9c13106c94f95230e3a176437685a91c120bc2b03c5930f1a2062ae6c6c92b995816352890aa413176439287232411580e19f8341014d58060178065036a0a6a844d22d04ae4222aecc6c92bb157fe3cc933cabfb0e9c3655495805e0194aaa837727611e1e3c39494a13b15ec84e51238afa422a375c6eb224557ee59b8b350bfe2ce224bc497010a02a2afccbdd19ba335c3038bdaa23300d488c55f7a6b6044aa84c8432a115796014928aaa1308a48f581fd22c60acca844163892211fa096c163064e04b2949c49d25254fb631c93ed2bca19aaac2c12b2b0951d695488ab21ca210c243956b00fa35ac0a69475013557d631c95e0abe747ac8b155f1a742084c1785479865651e2af2c6392bc957be09d95ed874a0732af5c84d01a557a60a88edcabcf109429f55e5865619b43ca92d0a89f053ca2755e384aa53c2af0c799087a19baaefc639015e0cfc11c801901514f5e22c84ff02aa) (q (ReplayFast.packedGroup 6 0xab48db42e385be0b8c15682b1021a4d6caa84dcb855a0aac3b387711b960e9c1a65261855e0ab49e54dad8452575a6c0c2af05620efc9304d4f9b0236b46a752b1805e2472957c70f299d36b6017891d1baa43dc0014d819b0201c46d65299800e00349f7509781060cbcadd483f907e49f2848d0910ae2425a94bc11f1d211116219844482c712dc0b15295a1da51ec2ee81f6a46b107429f522d846a08dc00c81d7064a02b405482c125f5487e27f92992aad486e21693dd119224b20b1c08b02c5462620f8589096a4622906c42b0af64ccc95451df8d92164c3c6843d2ac64ddc33351c7887a57fa8e1c42d26fd4656abb93669c13054499684ff1c114636150833b2a45434e04195baa1131dc4a704d3fa53249f20b8c507026e51e207dc0fb262203c40b84cc98c6a57820b8c0fb005e095cad740fb82e233249d380fb1bf642246bc4cc99a7e3324702c40322a9332669f908902e2381466495551ae133266ed8d61005e0fdc2f28d490e6e15d4201922d0092332420984db07a542260b886ed0dc243dc82fc43b20bd38160b890892aaa3812844cd3f02e2150c01782e905de48b412b841300ca060caa986ed0dc2417e2ea8df988060f5269fc17101f64d446ac417181f600bc9d381711a7e24746fc4de5a0be4cb269fcde5005e34fcab7825ea04b118c8c64d3f9bca00bc12b810b03b2100c69f4de5a74e03ec0b893511d2d05c60b8802f2326106c916491d877a464a0b8d35102e1096e217842d20e505c612d891d263603ec017817122da100c7464d3fa45a104c12b83d507a65254933491d805e55bc07291c32402486c49f946b25620a4c06e84cb039505c612d802f02e2218e201916c82e303ec72d825b263600bc9d381711c9245b4aac935707e23a4c87688630c5234fc74a486389fe3a3c2ba81510d4a1794228891d1d32218c222842d1d2a3a4436485931a19218e1db88632ac105c612d802f26ae08940b84d3f81d653f2431d1c7118d096e12d802f04ae51ac89b4445885e3a3a12fc403246d096e9a8886301f6111412d92b7204a3a3212dc0fb088a00bc12d825f2632230cb0f8e8c888b218c07d802f274e0f6c2288de50bca0fdc12b80690826118c2228e5b080610dc025804907a6398487684db2c563322222c02f00d2118c20f841d0826019435280fb274e4224222840300964ec41ea83d321da0ddc1bf85c5242e335c3318764888b00bc032814d00d2118c35280fb1c6611142038409085a3a4469f8e991d2624762ba87a11239422674a8eb9080615d4025804907a643b426d8cc8a0bf154480fc85911f5379607d8e8f1d56407c07d8de51d1d4096750901f880652526f2c02f04b6097c461c4031185111607d802f00d2118c74986a51cb611144648851265a392401794ef00d134fe20f8413259d218e431802f245a095c20f8065046e0ddc20193b093b30fdc41d48c3a6320122431c0fb0c523a3c225842f10c638cc72d822d2a5e48b412b921f1d1a107c74983b728a2563c72448638c8a4e9c12b96112bfa0a7a222d5a107ee3a32081c9d903c2279207dc0fb2a564d4408141e98a320f22081c0fb2c624e9c0818d771af203ec017825700ca07a49d38103005e39e42228ebf04ae01a42318ebb1d5a438c45488cb0866399c35895a083d34ac490d410381f64c6c2229631282e040c900821b03d2040c07d920126360f148d484450bae4e9c87692dd282e58c4431869f118635346a58e6f2ad217942dc8d1a918703ec072931b255d218e73b8ea11d723acc012961482071114a0b80fb2c624c6c9ab821b020607a67388eab0b723a6c0129600820703ec9ab822d04361114a0b96312636040c34f81e91a9a352c7378e57243e17942dc8e750c42568446188ca83d3555422580fb2c621114a0b869f21c622a44658471115a218c45285c1004a18a49ab8225045a086c98d83b5005e4e9c844962b245a095c085841f00ca073c1578237241a07a41bb961705660bc48129461093a3ac2081c0fb26ae08b422294172c6239dc6b98d75243e379207dd05f262203ec02a8059082634fc0d891b481f7417c98880fb203e040c9d38ead21a603c473350d381f6407c08193a71c7e008c2228ebf284e22a446586b1086635dc6bc905f2b42557475d505f81f6407c08193a726a239e280fc3f1261e477ca97900d87f20fd480f4103a6a2040c94b810301f638bc73892dd1cea115401184451cee18a4219869f2ae639bc2f2905e9233245c48c88a711660f3400091d482074d440814d3f805e016498793110826105c8ca8d3f00b2104c98891b5017a4cfc02a8133030534feaae84e52361040e07d8445282e40340818e711ad2359471b930f2622008c2dc83cd115a2454a4887672bb600bc0348413083a118c6c99628820703ec9a5825b04be040c6a08d3f2c4638ba081d34b04be096c1218445282e403407d802f0046434c2319353020648d498880471a9a352c49f52358d3e112c31480f3246a4a52869c02329d208a472b90d31ce953a634f804729d2509c45488cb2a6656846b89318a9d335246a39318a69703ec0178069083e4d2c8868e2ea69700bc2229417201a01a423192b701f6008c34f844b284e16e445688a91046232cb0c83a70536086c11486210bca39ba91ad235284d434e34f95a11192229ca13500d888a) (ReplayFast.packedGroup 6 0x14942908ce897b714ec6878cf316ba14740d38e6097b32f645fe85fb17b52f662fe861519ad2f5e5ec8bd70c06186c6674bd797b22f5c3008bf497b317dc307860d17b15846a0a8e30ac0b3a0c0398e20ac07437473e46a18d4240e434f90308d431ae4350906e96132c24588851b160d4b5e10592d6a08b222c2874827885e4112412c827104949160789244a4af10b427d89250ada495a323c317045d149e27b856d0862121c95488a5115622a4a6e90e51196149c323892ca45303c401a92288a5f10d429755b78c7a109aab4c771239552b62189106a7cb449c3474887910e4da44428915114a195c28d83c8a7530964a6f52d7840e007a963d1f7083201623afc75f0f7132162508c84a3570824139505b83a642bc82d923ea1eb1c9c0fd50e1a1ea0932232c46521c1441e08e9568a0c31e3429d4c7581e2496c116822518ea05bc0b495391e7a24fa63ac0f118ea072c87c80488ec3449c1bf8181030e1d840618112a0b318e411b50518dc6441a823c30529592ece5d78b830cee2eca7e5c60317f13dbe7b78fcb17ee17e45fe4fcb8c26181c68d4f6f8c3217fc3058bf49e173c2c7e585bf1fc93c2e2dc85bb1f8137a60a292e6892f41446f48f6f1d16580c24b8f0aa07705a40b795be9f5318cc23092c69b9710e49914497828a4b9c0018567207504f66e5849d027a1654ae08497098244cc2774de99d1637a47d4903b1fb704fc2b3445b8b1e143422d4deba4fa407ca884de99d1637a436890511f5240ec8f78403215e56ec83086a5208e51ec82c4de9a0a23ea481d8fdb1bd237ac0388f0b213f427c9d4802f23560dec46151c588ca513282cc3f72b6d3ea67d4905927aa3a2a82ec0f125ad3ea682891c520ba3a2c9f28fdb2906239c861932d291a3ea29f2d1c520ba15b4b0a960507e64f948235605a38a417474584f7090e10c4011961f277d47168e28fdb2c224aa445590e520a201c42bd8f0b1ad605dc7d451c5ac324144b028e8b0b1e03c493596171f5205948e256199d160fc42c780f12c31585624380232c2a587c745561589ee0fc42189614ac3f045c02a5619ac2e4dd47d45617aad6053409f81c4ac0b0fccb025615a77e15b4828520fa41e23c46b5561389364c7ab08c923208e0fcc828560b809e012c0199318ac0b248c823447988f611e4089560380e23a2ca338fdaac03053493e55ff8ea21dd4a008950a9df0824a7747798ef21b543be55fd85560c2417852a586e206e40c3439186fa4a921c6c36322290b361c882cd0719576e3fb9554a17b226c47c90bcabaf107420f8764a9fb2dfc62c854d1879440665d910129fa32e2addc03507fe4a0c02584c92a0e562a99fc3ff006a0132804c431201132ee3ce8cbaa11310d48444d6b886235aa707c4311c1d24b6216892ca00f15ec80348a186b222827b2c4311ec9250e22c89429a330c4c68c4d7f827e35fa994c08326510af638982bc8a1f0d9499f41638a1e058a12dc42b04b54f3695893cca8b71b241cf40dd8062037291ec431247936e648e8db89c0f35cc703410180a60402a1bc217286d31ee22a945a83ab31ec0ea48bd88a222f2997c425265d56d6200916ca4a3177c25487b1250211849284f6d8d3e3db26efc3b71bbd469623091a4a4ef0ec493b525faa020f5c209925eab5f43dc6cf559d82720152ac4d32307fe117492f928295cb053c5724085810a48faab9c68d22a21d82ab8c5c9242d55be0198031073555b618e952683d316e43148433076a243c45388bb03d25242ab4c02328e9558e072813b03855576a4391730cf94fa620b841327ea4fa49e8467d8d36179431484510cf9556619c8238aaab1a241be87baaaa7004c025555186de0dec0e5552fa9fa4404a95d4fd2a5d32ee65d910129fa54aa65dc7cd0faa1f1c65d553386f609caa97c7e11a6953f63f387d129f954ae3e687c5196d53f63ee8d32a9df0deca9c54eb9d1a00a470d54e980d639f411e8e6ca92b16e42df8e7692070a54481548388625622913c209075d425e2889096a21f443c09e8dcb068a489a320c3d507a61c8c320547988c21a5c34887b10da551ae01a83eb2a0e012aa30c6390c8319042ea53dd828a015a91cc59124714e9ea80926726454dfe4a687748b5708442d585f0a6b7074cada4d19901a457a15ec2f9012a0af2657ccaf26b632ac3ea8d18a6b71f4c3f58cbc995f1f9c3f287cd195d4d5e16281fa817f02f405f8066a6a7131c26e83e8959f2b3c26d8ccaa69701a41bd8066a67f1d5418f53338b9e07da98dc1f7061256fc4888de0a62310f43c69422a61f1184ace52d988fa031404652cb8b26529a8e9c91d1bdd437e01d845f07d5372e09e80e725b135ce6e292611ae53716a33891c9b7f49846fa4db585560ac486f4db188c2474a6d4c13f25cd367e07d80029aff0ab41558d7e9b1f04a402b4d7f874a0d2a6a3c2af055a4b2a48ecd4704ea247403a80731b6235fc93080029a9f0b8416f82af055a08cc11c863f04e524766a38075123a351c01780731afd351e98792fb00e2351c6a790f31b61353e98792fb00e2353c6a390f71b8a10bc6c08db51b5a36a4226805129ca0fcc45590e527aa571c6df80551b1e121c6e581171b3e103c296530f81f6353a6cfc3b527aa04cc6df92691b3d4bee15782ad1a724b3ea418058a56f128486851b7855e))))) (q (q (q (ReplayFast.packedGroup 6 0x3efc59654b7890e047c58353f190221b4a621cc43173a2bdc32a86131a2e147467d4c23a99e4e643a58c2296632cc41e38fbea6370dc41b781249a3b0aac1c98d1d05961b8449f960aa46b4fc485a8900a02b24cc4a394cea0232be41eb4fbf8c222d026d9d2bb202134761149434999f1d441909401299d31ce7c394cb1f7d31a6185871b01d60b2c39982ab286a44cc1cb95be989b56fca1a4af989d22be2621cb9d15ee184c6678b410a362d9257cc345068613946218b9d15f20e9402a918701f6081c68e4c4395f20e941a18055008203ec1ec4af981e22be25f9cbf318e614746374bf38a4a14846344af98686015457c84e50082081c1a28045230e2fcc5ce8e910006590cb1f4bf397e62bdc74885b91867000ca094bf3850e09fc2fe861317b730546928c4c95f31394020820706860d1407880551d062e745f98045230e100457b8c3303ee16ac2fe8af92c2a2f6a619d0150b72402a5f9c343068a2c240ef804515ed2f8e0019036973b2e7491a421397c6075c109823296132c245f98db318852fce292852118652bde5f98af70a42146c57a4bf397d62fcc28e8b00a5773acc11e8e72a1a7434c84b92ba97c7075ca40823895ef2f8c57b4db38a3a30e25ffc2c901460cdc1a282ab0e6e415c108847f29021d948e894e288ff108400f417f86e211fc0bf41d580e2385a020cdb30382136c1a2834319ce081c19b830b0082004c00c80a309ce133c27285930b120fa40ea8bf90222023437386f9059652dc0fb86d322d224025fcc371254a11fe07d83b283ab141c281808c808336cc2678db303aa11fc20a804088ff0d146d984db0686075429f842100831ccc37686e105da1cdc18580eb09ca0b2cac5804117fd07566d981c103aa0dcc18587ff17f20eca0eacdb30382136c1a2834319ce081c18581d50dca1c6c16384e50b2611fa5fccdb3068a0d0c26d84e52bce0cdc1558393127e433c11c447f855611fc1c98911127e0fa45fc85ed0b56484a23fc3b30da60b9411793f083ab0d141a18db309b6579c19b830b055611fc0ea80eb0595075637983c30df201040ea447fa41611fa6d9c343068a14ec32f8db303a3088c0e84db381e20d0c1a2853b0cbe029424884df1b661084283808d008250d26d9c343068a14ec05284df0922126426490a90cbe081c19b82ab0a7a104c20a855f2c52044c088801906e2061ca5b931b0006375c6f880751b6558a6046943525c31054020c04125c1515e0aa9008a86b47ac0254207868a0aac10394350cc20d0c973905728ae58666a48d5100ea35a2a2bc0fb1a9234f40388d68a86b54fc1d281b5072a43146d491b5279750d46a8466186de53c2103c345040e19a419b829720b10f667308ea700e23882103c20707b2074432f43d9868a19a418582e507b21b0cb0c43d985ca0c2c17682ab1222081c02583450cd2515c1a1866105ca0c2c17682ab122258a49738207066e0744075840105961b942f683d900324f2ab22ce5b023e38ca1ecc3d90cd24b34b25953f2c92580c59a8af92c8e5912b25c415084619bab24d3a100d1591e5ce8b8f0b7e395ab22d63f2c863a0a1ecc43907b1590e0378e20ac830444046561981e20eca103c207066e082411952cd838220441d9523596aa2cfc28d8b4686430d8c1904b4fa986251a4cac54b06d652ba0f6c30b045e010402281f303da2bec4ca86111336007a4cac995003d2bee4c6801e95f32be4b0c8b5295f32d3c57c85f915f52d3e3038613169d342e33b939e99af1c1c3868b6496af0c0ca1d4b45968a2cf41e38b569667342c5994af395e6335a575caeb00c22c6a685cd0b0c2a4b32685cb530c3a2be2676cff31faa01cc7754bff8be22fe2599cbff1665333e5a58b470c262bda480c901199d339e2099234973b2e7428e852119d92e7667385251a152e3e0c781a7171e14945ce563f9fa63fc40398ee8ac7b5814753563b803208ea5f1cbe30a4a2fcab1cc413082e1592b1bc1b506e2060ab1ac36f0426415a59ac1b51669301660287d90f8a2d8ab18c7db16c12d363ec8b4cac5f03ec59a562d9c4e01c473341d183a207dab14c80d2265579e20c95e681b3153406c5623883208da59ccb3d0f8a2ce297fc93f25fd2c5e5738061162d5886ac583e908ba1772afcc7330e6a204a602cb6116ca1f345b44b4d96ca1f945a64b31965a2cec28d8b3097bb3014afc8bdd0c0a18745fe5379a6f2500c57d85ff15f9500e30c9402a6f32bfc5af860316b54596336957726f12cd61b88cd895e72bcc302861d15f52bce579860716692c965918605164912961e984a50826105c8b2447f88fe1d9437f561f877a4e3633185d2a1531cd41b99056926f0c0c11089370e7d34961b78737042a415a602d5f917ba34943048c0499b357dc0bf4cd796722bfc3048b5a92032404b0f8cd90c16335a7e5c5af21523f2a68ecd1d0b72396c7478d1f80e2386a68ece6519a73aac0388e2497ff2bcc3098b3897f34e345facbf50bf618543088bfe97eb2fd4302860917f12fd65fa861d1a39333e6678cd31a36185c68e4cd38c0a180468f4ccf99a6333c2ff8cd0ac3f18343088d24ac332d6c2fe8afeabef57dc08654e38422538a854c6130c1627427e5c9d31566183c5514f6f9ede42a468f8fcb1a39585e292852114dd538e10b94e28073075c01c810aac2b) (ReplayFast.packedGroup 6 0x2526155830b066e0d0c052839710222c2c4a389411266222c592821b164e1d4430c8b8312922c6a593c7c309b602941a1834516ca2d5c5a14b259282253c155830b068a0cdc1a180a50f860e5c40887ff16162c945808b69216a0d943aa87a90cea2d72592c94111160aac1858337068602941cb88110ffe2c2c4368941129e0aac1858337068602943e1839710221ffc58590b509ca2c5c5ad8b6706ca19d49cb4b178c2e57ea585cb271652186457890b509ca2c9213bc397066e09dc39b8d2520ae0844119427784ee2d4440880a506864de24a4cd2526f121b62878b0284ef2c2c1cb83a70f860cdc58b8b4f16da1c3413b8751299e251c4a089491266222c4a7886d06422e3c144865316aa2dca5c7c7ff10221f0c0528b8f175a2d1c6984b8f8f862d4a5c1c361063d2dce58580410616447c0ed824084ef2d3c5b6870d162e2c2c3ff8811072e0e9c3e180a500820d0c19b830b16e61cdc692905703fe085c5ff911f03b6164c13b89371d063274973865320a909de144827718b92dce5b98c9b0c0632725b9c61919312db658b8811014a0cdc1a28b6d193e18646504b6d962e1ffc40887c316da222c4a78b71014a0d143ff8d35102218646994b71868a0d943aa8321273652943d480f50a8658dc5d98baf1a4a19d45d44b6d969e2c5c40887c3014a0d144978b571a5e139430d8ce296ab028c2c98de30426415a5a9c3030e7d2d3e58b881109b602941a28b4f19ee186467d4b458eaa222c4a78321273652945a28b94969f2c5c40884db014a0cdc5a78c910c32323a5a7cb1716161ffc40887c309b602943a88b4f19ea33f432987791282222c4a78321273652945a28b92969f1f0c1818703169e533a58bcb510ffe20443e184db014a0cdc1a28b1717d22fb45f38bcd17d60d94381940d0cea19dc5f28d2517892d461cb804106860cdca4f80a30b262d4258bc0a5066e0d1458b4b5180aa084c6b69056968f4e6ca528b4581ea150cb1b4b178ffe20443e184e50b1a2d1458b80f501ee58dc5b88b730c2e2db25a2cbcb17a2185c5e74b17962e30345f0861718112c5e9cd8755112a25349cc8c0b17be185c6034b0b8ffe20443e181c109b602940208343066e0d14075949f09ca164c0e88b0b08f203d458b8bb917822edc5a28bc2962f2c5c61b861918692c5e23c80f5162e307c6298c55168b2cc4a00939a962f11e407a8b4516622c5c30c8c20968b315c599c61d18592cc63868c22962f2504445861927363162585cb0f161a186457641d186860152052c04109d2074416280a509aa0cdc0518b0b2c460d143928d190e660cdc155916507a62c568eb85da96230dcc3de4b0b85560d1402087250e6634640e880a501460b1426a8b0906160dbcb1a93a096130ef41e1841522ca176a0e8c04109d20c2c0e8911e95ef0dcc3fc83b28143008c91e84870141197e72d92971c6511e659f8e4f1c72046473041d1a93e1ccc19b804b2c6a5122088ce491d220474719404182221384088865f008208a426f9434808303c4088865f03a22bdc1a18055014a1c9c020833709be50d4b0c905706e211e425383d5082e59049704479814a11e423d8b3f03d92be61b7944895ef0d0c088865f00aa0104741834300aa35b40e89057072a4c6cb218e6095cb046c5724207840e45247a442078236047c79f411181d601041a18b15230e015457b8e910b72081c5848343061603c402a804115ee38e48c38e911cc22be46348b15066e0d145888b0b0222063c5a98b550ca62d444088eb70f8a2d148549175044a2cca088cba115ce2e8c08c86531c9e2e7c08891d91022144487d8eb70f8a2e92588c19d034e2b9a585cb47031e2e5a103cb09068601540208af71ada2be410382ab06e22cc47418c4d25752c2607880410686015457b8e61230e2c545848b0b1622069c61f4b118686010457c8b1501e20c2c8c38af716122c2c02a8e6118d20aac0c78b7b06e22cc458b4b0980aa16e47484af795f20c2c0788c69068601548c38b15068a0aac57b8b0917061dc45888c2d1872311c1e39644970701548c38b83074e39a474c94b71c812e0e02a8b17072e4c6c7458e6900de38a258bd2cd24692bde1858b1515f20d0c1a28b1706e22cc457b86550ca6310c5ce4af795f20c2c0788b1716620dc4634834300aa461c58a8345171e38ac275873915ed2cc61858d1c962f2be418580f118d20d0c02a9187162a0d145988bf304ea2c5c715836f04f631dc13d8c6f18ca2c745c183c7031e396a715c275259a38ac3288cdf0c2234ba715c28d1a412c5e32a86530ee22c5c621d2cd19d614945a84b1786de0e5c98d8e691c52390408f8b1697e70c2c57c8b1501e2461c6348b31068601545f986550ca61dc4621839707263a2a621c343061601548c38af91a3a39f471892cd090e33aa5f9c34300aa0d1468e8b8f9cfa39647188487023e2d0a59fcb3f227638b259fc11f023638aa598c34300aa0d1415584eb173a1ce432a8af716620e4c49f8c42966339f472c8b8f16612bde143827b15ee2cfc1b7820920ad2cfe5f98b1c965b04747234b158082081c1a18345165a07048088b151612519c7594b15872a0e941a1834500aa35d47598e951c7a3a1c82b8487050e09ec57b820917e62c52596caf90082081c1a1918718d201547328eb31d2a38f4243811f167e)) (q (ReplayFast.packedGroup 6 0x136c05280410e4a0c2c13e80a307660dc41b982770b4a0a242ed84cf09490a2618581ed0382029413e80a30cc20eca13ec73717b9028e05182ab068a010439284db058a0e4c26790571612538c13b42138512139413e80a3066e084c1c9830b0382136c0f6817f058a0104392833720ae1bb42ec962307a50a260e0830b099e139413e84db03da05fc16280410e4a0cdc1d9917506e21294a788b1484fb0c2c0e081ed02fe056426d8343066e0d14155859d00aa139413e95e719ce16245fc95530096442401990a90d2e1b441c982890d2b350c6a481191a8109f623c827d0d0b1434aa981128b3b01042d284cf09ca50dc95085f10d0a4f7a1b2c3bd082a19b42ed42898726582a13ecbf9021b554c0864277814a2f720acc1ed038202941a1830b02b2063e692817f26f105661a1815915de063c2728b12831f0d0c052861d163505660ac80a506860cdc1a2827b031e2d945948aff06c2445c100889110e6093402f8aeb166a004c272804a831f0d1419b8343014a136c13b827d09ca063c4a4861d125e2cec591888b222d09f613b83450686029426d827d02b20cdc0f6827b16022bc44368b030ea222543e28695129a125c3398775053e19143654277868a0d0c0ac830b066e07b413d90a9099e1ffc0ff84e504ee2c045788adf06c2445c030889110e6093213bc72b0606187413b427d99ae1c0c5a1427784f62c8c5708b2f05520d8403080b921c1063e0c7861d1675063e30e8b3882b30d0c0ac80a5031e1394582418f961e1874576417f86de0a5c1d94159868a05645e08345014a315c2728b3282b309dc052827d051231440ac84cf18790566052830b03da0cdc610875102b2316439682a90a4a0704020818f06ca05fc9cd436588e61c34392888f112a225c45f894d091616743bd83c50c8a174a0c7c4a918b20d94a7e8b7f01ee0c8405c889310be063c0ad41598382133c3ff9175187a2dfc14b80b901ee0d8c190815918290a2619b8289176e18742728c1a851309f4386852504ee07b419b830b0ea20a245df8afd17861f1458593991282222c4a78b4695fb070426787ff22ea2eec5b58297017203dc1b18321176a0566449818f00c2217c0ac42898ea20aa4395870d0a4a0c0c14483630642223c44a894d299e1f1430e8afd2152133c0ff8883017213946144afd89ca30ba144c7510e1a14940f684db068a0c2c5928b2705122bf2593c895129a533c3e284e50c3a30ba592c1ed06161ffc30e84e516e92bf60e08c5517020dc41d98297182e0d844a8817f81ea05fa144c7510f8a0a249cc427d83da070426d80a5066e0d145dc8c37183a0c0c3a88b2518761f1457e827d2736046c08e8e692b8e3d5a13ec27d111d2c9626d8337183a0aa40528c370e5607b418590a9099e1ffc0ff8c3116ee0d8c19080b92b192bf626d8337183a029461b8703068a533c144c94704fb24cc4a4427789b60294593830b066e029426d81ed04fa09dc38682890ffe2bf43ec861916172edc6678b6a95fb1c34052833718421d445bf8321112a2534a6786af0ef51ffe0e0855917f10a2638680a5066e0a246108c590f8e0d94a0686770cea2f6a144c7d916622504445894f0c322f0c5db874b168e0c845b5427d814a0d145e0861918ad09de2928b2683db2c6413b81ed1616149457e87ff074e1f0c0e084db014a0cdc593865304fa0a245928bcd0c323242592cb410e0633f4592939b19e222346928953230a31b25a0d5ff06ca33f430c8bec8513046c08e8e591fae37a47a3427d851209f45f68bcd178a349434a867517c92c9e5dc8619186d2c961b286752736490c9cb4b1d82363522585cafd0ffe0e5c3e184db066e0d1418582ab1616324c67f8b1d17d642d467986750d292c761a284db0f8607b4585833719261ffc67f8b45125e02944a48cfa96172bf40528337068a2c2c6508b190c322f4a58cc041162f03aca4f4b0b95fa1ffc1cb87c3014a0d145858d350e0e2c5c82b87371a5a03ac05283451a6a316c020830b223e527c0ed8c0f0512080c49b4b17814a0d1469a8041162e527c30c8c0e962f0cdc051821296172bf40f687ff10220e5c1d387c3161624bc34a80a5068a19dc33a8b1716ae320c6928d2a962f0d0c1a2830b162e31f4600820920ae313c14680551aa12c5e1558d25216a2f22585c88b129e2dc257ec1ed04ee1ffc40887c309b6029419b834516162bf4497888b129e2c5c2928d3316e2327a58bccf9191e1d549cd94a5064203d42a1963717212c2e697852519e92bf60f682770ffe20441cb87c309b60cdc1a2830b05562bf45858d25162e149467784e50c0a330258bc8111a4e13943028cde96172c5c2928c0718fe34cc64f90b51616349a58bcbe718d633e464790b519de2c2e33c869495fb0d1426d87c312930c0c272873f0e0e1c0c30e8cc283db1ffc40883970f8602941a18337068a0c2c1558b0b12922d7c5b08b630e06411449781ed16321a5433c8b59216a2d4c57e41ed86860e9c40880a512922d7c0208d2528062bf4a4f8209014607b24a4c2ab06160d0c0528397102225245878619162e2bb24a4c94905560c2c1a283370686029426d87c3072e20443ff8b0b164a2d945b48b1d125e2c9c5808b17a16a139458b4b1d8eaa0d94445894f17061ea458e86751a4a2d72592c7510ca61dd466b87031681) (q (ReplayFast.packedGroup 6 0x33346708ce50e1e30bc32988951776319c59e8339191a1d443ba894710f20ae40ed81dd2a522f8244ac70f0ca62eec59e8339191a445c3a8889526fd2eee29094050122025c56884e119892ee61ad8388976f54943344bb58a0214f25d9c40300992ebe38c8b00975b1cc416988e30965056e07b815a97530be4a5d4ba58a4a3d0a5d1c0970126258a5d0ce331cb604647244b9f8e5e081403d4b9d8e6e08541784b958d1a08543494b938806248c7464b918806386a5c7c7b10d8e4a04268881a970710e41e94b818b5617c41e1801e96ff02f4b1b4b77a0e616ec80d4b758f1a10f436491df0cda55dc2e6863509224d9a5b9c7391e792dc61048af896db344468987dd19512dae2cb94a696d310042f4947c96cf08749104b65a81655fc248878696bb18e4a4c43e78e721cdc1f34b5b812e0aea5abc7db0a364aba5aac315062e13ca5a9c78f28452d469a68fa8969f15e47074b4d884610543364b4b8f2a19b25a4c01700952d1eae18e14968b1e54b254b43962e1bfa3cac7850f2a47425a0c1d704ca4af259dc57727ad254688694110469056e1b1895102b6217e42f88928e9b04aca8745a18e161d342d086de962718a45894887876a10b44434659886a1dc432c95689673100c59ac58f18e92cce3a88320966348fca904b2f846a08dc0ec832d242d2ca60398eec964f48648f2923c964b56b404095be962f190c19691f68bd718e421c952703a6173caa44183a696060a1f5cb171f2100fe01f85eb07d52c8e21691e908e12c5e7218b1721e63e3258bcb171f1656bc591491389ee10d493987710ade4dc44894b2380e63b5258bcf91162e0fe47c690f31c852c5e72190f31f2203ec76a8e4321ee3e5c3588b171f1216ec2178b231e7611340288f8d076a4c2445688a5115224544658471164a016402a843f022e3e4c938937b11092c967c880fb1daa390c87b8f97085e1ac42268b171f123e3498488a9119611c42eb85bb1a8a3e6402c8c45087e1b1c7c985791f352c8eae38e42963700d4ada4b17962e390a58cc0350802431a58bc2291f2203ec76a844d21ee3e5c8798059085e3e3421f8f932b8e3cec01186b107f2509c45288a9105e22bc4658471125a15ac2bc8f951f36248c1d38f8f05362c5612193e89627112c34f937d27dd2c3e31986c529312c2e19b829a96130a9c1ae90cb15e52c1629080970eed1fbe3f79386960744b48b54b018626457a57fc70708e6241257ec37b24f52be61bd95b895e71c3c15c4af1857a44b41674aefa5ae013236dc6d50db61232576c0b501ad03662a6836b01b252bc4abc8e312ad0c3638d830d0595032e065941a95d702ec0204ae18166066416740d5816a035244bc0b508e60254258912f01a91dde38682bb10fa20ac46c894d091a1b6c3bb475f8ebe453c3364873a1862492378c6730f861a8c3d0914f19c234a430286091a621d1c6044661889a112c71342af8c52116446241d1855e0ab4967866124c2381c0e88673112208cc37d86e90d3616e444b85d90de2346c2f2887283a322440e880a48cc302948db80a51c16198448e4adf87e6149a4a4cd811bf9225e6d680a49123063c05247ff89ba135c40e418f831e43cc6b246958f4238220c7d0f310e6063c6b986450df61ba482f818f1ae6191411986fb0dd2352c2ea86b107ee16ec2018cd0831f11fc48e40a5814a37746b98645031d129665d952f197d063e0c7942a84af06e40334233a4c208cc25286cc8467498434a8dad1c0e359448e82ad05560e943ff834d10021b1c37886e90df617541578d770466090c14a825717ea34e4aae88739b0235723ffc3a50ffd07460e88d5490db35cc6fe47ff8dee1ba415682ab069a0d2c0a1879a8d2b0abc15692ce8d0b00a4a6c46619afe35da2cec5712a2112966a38d4e88ff08a492240a38146507a185c60515450a266cf92b11bdd07b620190ae83a335fc8e9418f9b3e4ac46ea40a59b8a3772051cd9f2562355204ec55d06fe03243de86f5098101ee1b380b3110101060788040808700cc0254041814602940208343066e0d140c781d103da010c03d81f3058a1f0c392801b082a10849658393022611e4144898f133626744c4898119ae2d5c28d901480f707440c783a72c320d141a180410146063c1d381d103da0b1402181f1003e01ec2d780cf056611fc1f884df080614ec185809d2c050c2e18581ed00860aac990447f808207b402181f30095010e18581ed058a01040f981d1031e0e5c05180a506860cdc1a282ab0026010c01789112bee1cdc23f8af284ef01c470c418f83da0cdc57c830b04ee0d0c0f68055031e0b140208b19014616bc19b8345019e0acc155847f2bee01ecaa983f109be100c29d865f013b58941098023079a22ac421809d090e0f6223fc4790a76137c025960b00661a521c9c3c1077a105429e84a68513264c985427d84fa2d2c5a68b4884fb09f45b287df16bd04360f8872505564c2ca40847f021909f63f29630831f0c2c58c80a50686063c0f68337289109de07d931b0765084e7168e1100e238da0f6c041061603ac88f4159a8c208da086c76523a1028e0208b1706160d0c0e081ed0426028c02a815904ee11e42728337021a1a145fc410d89ca0d0c19b810c84ef0c2c10980a30686010488f834509b60cdcaf391f68147139416281ed0382) (ReplayFast.packedGroup 6 0x7460393cf04a5303e6078aae84a7301c1198423003a005c11a94f504a6065260ac9c30fba274a607caad0fba2912606d31922c5302e51a8a630fba2992603c27503a22d2a600c421082a1384273853697db2fb455a8ab30fba29225fccbf9152a2a5c3ec8a9297ff26744cc87d913352fe65fc8ab50fca2aea5fcc7df0fb62aca5fbca5914ca1f7c5304bf397e61f543f38abc97eb2fd43ea87e1157d2fd655c87cb15692fce52887cd14952fb65f68a4d0fb2292a5f6c7e70fc22aea5f5c7e715292fa618782ba97cf005c0244be58bfe180c4e94bdb89ca25d21d6d5c3075a2f6c5f0cbdf1c5203ec24b80751cd12f7e0388e6897bb2a844e6861915450eb61d683bd2b863a621d6c41500b20efc7528bdb08560eb424b801d002e44dc07d82291c5239ec014928b24263b0a5a5c423082a2d2a5edd5c31d5d2f660398e2897a7150c2604bd1a98a0c1405a9142875b10541de801708360efc5e8907120ce3a6435f83f700e605046c78057075a3c6483a8fb1022e3ddc033816d00fa053483d9307285224b25e8c017226e10545e9821b002e106c1df842b07f21afc0398bd91afa3a946bd8e2900ce4d2c0b395bf17a200942df890b0bca46f47614bd9882a4f225e9d3c91d5d2f4620a80591cf52f3e38e85d2977f118c28595b6977702d418291470e7d2ee616d917087b33a9c73083d900ea03ec7414b9d9c9a38dc08e8ea6971b32a41408c708c8310643204b7182ca47623c1c49d087a36ac3c1931e81170ac4045945c96a300a4a8e4b3d886213dc2b79446965b1124ad84b03ac4a3aa47538e3709ee15bc243944695c31124b074ad18d76125a534c431288d299e5ca912b0d192536284945c8c37186c5df86011779186e30d8609189513ae39984ea92972d4421c83d492832f646688bf70c12346a3d9c2e50f6617ba493c035042e17c246ad63b02252256135863f064a08ea446c4032c15203e22891a0900b0c545b8477d8a8e253c46e94af05a2501a3bdcb2d1d051de604a8ba88eef0c3c14c91748e871f143a5939883232d6c0c8916684f309e417a90a322522ee236dc1d32935196e0398047005e38522d0c7170ba5161e718811f1d0514ee50387dd1409148eac880190cb51356381938b0e7e0b448a1448f806237821c5d1770599035623980d511aa123a18cc1ab01ad030638187db0e7d01ee03d80c116010aee1b782930765030615d880f199a2034670880519ca1f0c0608c8706862cf461785210ca61de44a588ff08de161a060c0c115a20be444a42bb901e333406081ab15a1064e17c80e181221c3c89840c1818206d45c681bb167a139c66684d509c203846638cc50082532464388df229a51ba060c4e7199a0aec643834300822cf405e80c1171a158c66385490326138466283450a3a14ec7fd42bb87162f8417b831909ce333427084d5198a331c38982bb10fa2364a378ac9167a146c1a38ce487170e2c03d8b0087170c644028ce50e1e1f0c03d844f19c2139c66684d509c2331c66284730a36123446c894b0efa194c617431989c2331404b8b3d068e331404b8b3d0e26139c18c82f707162f82227c80d0e8d0e2e6728cc5199a146c1898339185e32343a8838b19aa19543bd89411116445c633836f05260ecc4068ce10cd211bc146904c871730bc6728cc5199a146c03d8d192a4a33841d3846f0ca60a34826919520910c6603d88951601067e05a82ce80f71c6466287150e82067c18c807b19490c6638d8c87033e2b4417c8719198a02543a082a70e2e335438a8ce516064e5443a887d1056237446c844f099a333428d87e30eed067e3a0871b190e1c6466284e709aa333466385a1171a532447291390a46329417a835d0632067c1c545238e32331438d8c870b422e3438a8ce50e82139c666851b09aa331c3808bd1260a025c59e94c911be22345e7852318cd16863a087430e2e335438d8c870e32331438a8ce50dd202f42d086db194a0dc40da83b3124e0bdc5f090b50532336c2fb8ce0924f428461746db8e3233142d0871b190e1c5c66a90a3185d168605e84d5198e11cc38a8ce509ce333428d87430e2e335438d8c870e021ba4399887510fa20ac44588d9129a51bc2458b3d0db616846338b9d16e2336c2fe8be08db71d0438d8c870e2a33941b88377194a323418c92ae8b431d0438b8cd50e2a33942918ca5063216e43bc452386722eea03dcbcf18ce1c6c64382a70e2e3354672870d15a2025417c82bb10ea21f441588dd105223644a6807b089e1334666851b0db61dec32a8c2e889f2b44386848114ce29a466384ed0e6211cc05a890909622b242b585a1089e13dc2a98523259101ee46e871b190e0be415386e5173e2b8466d8ccd099a331c398892700f60f6c0ff85f0960744cc6438bd106ba065c5818cc50e3213642638747199a331c5f0854905f230bc0ee8285070e227443c88e129460ae2581d133190e0be43898b03059d2f4605980b915a213546634bcfa266321c399836f06262c0437486e50e321c5c6628bcf17c20a4c10483b305e208bc862818b0162076c5788ad0979f335430785fd19c24e9466d43198632139c8928ccd0fc633925e6c1a505992f2e1ac9114979344e45e048278896209a5e2c0b515e12f0e38882b897830a041ad838e9777445c6464895874e1f0c407880d100a)))) (q (q (ReplayFast.packedGroup 6 0x26145d083ad07860f045208b77046633345268535147a338c4e1922f14961f3c52887350f0d338e5d08a41199a293412983bd16ee01ac11989e503be26141e183c119c61e1c0818dce99e30df434491aa999b2e8412983bd16ee333403549e596ee261400e89e51742290412983bd00d607ec671c349149a333632a89dc990f29041e1801d077e07e48b485f914892dde5d08c87149127964c28ba1084627945bb833d23ed2dde52683ad084600740fa952514962fb43e28a5119b644324f2c423068247da0efc98503be108c5d089e519de29324f2cba104a60eb41de89e50bae29045bb877100d629242fb860f183527964f283ad04a61d9c5d08bed14961f145288c37148a181c60a82290da532fe00e81fa93cb108c00e8ccd0bf7007460b81fa83bf26140ef85fa93a3005c273804683bf0eb43f08253084600746788ce303be0c5c4e889030469274666a89e91542333c32a8cbf1431077e1298cd5077a27944e889e9154219540ef901c93cb094c66a83ad077a01ac3b8901b13ca333c32a8103139927961de901b04a601ac66a85bb13c933c6129801d19e20b1c0fb4cf1884600746719525199a07ea671c3ad0fba1d9c5d08423003a2fb46718c568bf7108c2fd898519df0074673c341047117ee2fd8ce5875a2aec3e88abf17422fb4211801d19c708d466dc423003a55543b1823899af005c20d806700d21a2477d4cd587860ef466a45fb803a17ec60b913303f517ee4c2825307860ef466785fb19ab1c5c2ed4ccf88460074666c33d047117ee6628aa513da2e8412983ad08460ef400e8a1d03c64074328834d156a08d41968c672bb62abc55f87d7152e138c2fd4cc584a6108c00e87150f361d7411c4cbf877a01ac80e81e313d126165d08253075a262c65f8985133633143f187d7133a267c38a87570f3533166628987130a266c4c984e700361364054873305561c6c8e88b17061933164c98985133632fc5d0898b04a60ef41e0801b05660bd4662895d014e33344ce8715094e1e6c9ce898f0eba267c389916b1312411443a4ccd856626144cd8cbf1742262c12983ad07860ef41e087670fc21f2c4cc899f069e01ac88d87710e323dcc04a898e998b2614273899a930b2e844c583ad002e106c3ee87e90fa21f9c4ce8993133e26643f890b900da2614662897e968f066c0308b46998b10541de805700c2386a65fcba113160eb41e183c1197e33144cd87d10fce267c4cc8735198d33165d0898b197e0eb41e183c10e6633144c987eb1332331e1198786998b2e844c58cbf0e660f0c1de83c10b2a330e8e98786997f0eb421084150a7a267429f87dd09b2266a652cab315721f1455a4ca188421c641c94c9f8fbe264a64ecd970f0d326e1d6801b014e02b40e084e117f132661b795dc9927193c4f24c91882a015a647c9eb0fb227a263fc0f7031a0faa578c0b315e131f6211801d2ab12e861298ba10da6108c00e8c7e9743108c00e953708460074aac83ad18fa2fe4210801b1742044c0878c87156a2acc3e28ab9191b15648934c87ab86094c1d683bd0d5e3a525d0c3ad18fa2ffc5fc95c319060cdc5d04c838846007411c4ba1877a320c08885951741320e00d80a709b602b263ecb010e2e0c4c89291332b86094c1d68423077a00740fd8c8318fa08d414b94e898fb570c1de8c7d156a2a841de86551d29320e8998b010e2e00740fd8313224a094c1d683bd13da27946418c7d13d1320e58087190626449412983ad084210541de801700d61dc45bb853709ce138c0244c7f852e08d261bc3c3077e30da63ec6af0d7641b263bc9d514ca18545524c759542195455a4bdd9f962f72163c3c3077a00742eb85d3058e07d2603c3c3077e0b6418785f1180d31be6378c7515361f1454b4c758f9e1f6c55f4c6f95762af43e48a9484af005c20d825698db0cdc11c4c6b84e608d2634c0b30325319e1e183bf0d0e42aa081c10303ba077c50a4c6598ba2afc3eb8a9698bb1f8c3e58a9a987f30fc55d87e9152d316e27084dd0099316626b8a7498af2af43e58aba98a30eb461f87dd0f963bec55e4c4f875a293452587c50fb6294477d8a3c989b108c00e9536988f27441878a4898871f6c51e4c3f8fba1f8c54a4c3d92ee1f744b34c3b8eca51745a24c398846007411a4c378d0617b261ac3c3077e2ac48b489d698370f0c1df8a4522d2270a5f2c3c3077e2a748b489cc8f2b2ab43058a9c84a70eb41298be50c8a0ef45a68dbf0f292f96211841b27ee306a501cbe514062aca618c7350eae4742617ca4b183b17e45204af385ea2bca2fdcaa50bf62992185cc1d0616296a60ec5fb183927d652985fb14e1035650a8a7112e229fc17c809501a9094e12989f5077a108c00e823504da43dcb014c2d94c629943e28a6a93eb094c368453b8a7627d2614c3bd077e40e42f2902e982b30544ea4c2389ca011a338c3c3077a007433887170bb1308600b85fb0bf217f44e289d3183f13a40234c1d8bf2298a60dc3bf078617b41de8ded1bf617943518aaa982f0074899952503e9301e5598aab1407181c4e84347940628143ec8a0685ab0b54374915e84a70eb421183bd0836094c1a38dfb0d8a4fda1a3c3bd077e37b439a873305de1cdc210841b003617945568ab10f8a1f443d08aaf148a37cc1d2833b068e58bc8d942538846) (ReplayFast.packedGroup 6 0x23c1d687dd07020f0c1e08bed187e315c61b8c0f0e5e128c26d84c3223625dc5428a2f05fe068c05a82a906b2034c422888b11022ccc10289b70a761a2462841df86fe536a0c9c117075a1f741c08421082a006c29f80ad015244cc5f68c3f18ae29dc61b8525181e045c20a83bf09ca133c6058a8507ba015c74e40d5822e0eb43ee8421082a077c06a81930a7e29dc2928c911c71064e1d68c3f0fba14d432f84c31436136c5428977034602d40c94727878e2a2a16acaa1078e29d206ac1df2266045c06a806b077e0b54271872707ea0fe47bc42d585aa44cc08b876901aa0eb43f183812c2e0d3c399806b075a0f0c1e08c6522361c5c54585b9168a3e1a393c3ad0fc629645068a5309ce0bd4a5d84cd12d221f452a81a31052067a0efc1df22660eb43ee838100d630fc29a865f14ee024c61e87270e4a2a8c1e384e518151c9e62b811707020f0c1e0911b06a1197e1de83c10e4e129a29ac117075a30fc1c08421082a0ef41df853f0b2a136c26b89771816068c02b914a83bf045c1d687e303be03540c284e704a7284c04b8a6e83bf1f741c08c3f1436024404b8c3d09b629da0c2cba3141e02444b540d589b23282035c3ad077a094c5d080d5022e077c0c2865f0e521eec3b487eb0fde2fd40358535157e1dc47b984d911b514d612981df075a1eec3f7853501aa045c39487690cbe1f2c50e8aa505ea26144bc81a30122533443e885d13ca03d4090498583be0eb40c287bb1742139c3f547ef81aa045c0ef87bb0e521da432f81851742094c1d683bd14a2293450587c7149201ac3b88f730122025c4b384e1146d1fae6328a51149a1f2451e47bb830a077c3998ba104a60eb41e183c10f761fac3f7878691a714cc52887d314911fbe1198533197d1fae3dd81df0e660f0c1de83c1198616543ddccc503bd1ca632f81df01aa045c00d94bd0159061639481df01aa045c12983ad084210541de87150eae30c43cd82ab05be08cc6fa87ef030a16240e88d970a721adc2708a19012225d23b4c421082a14f426c853e8e53035432f811717420d5232fd13303bd14c62988ab50fd62a5a298c7e10fc62a4a245c7211861077e64180d5022e2e8412983ad0036077c5f983790916315c3ae833f287202b44c28a7714362acc04b87690e51122e1d68ba103be0de45f980d5022e094c1de801b1496292452887c5149a1d7419f9439141602b451b8531012e45646438a41091627721bcc8d3240d077e5d083ad07860f0488d912703be0de461f8a4b188629321bcc0d5022e108420a83bd00360cfc38f80ad0a72017408894f30cbd077e1e083c322361d8c06a811704a610541de801b199e0de419f94390f2e02b40ef4379884600743b183790f7648445d08253075a1b4c5f64ce589b6259a667c4210036044c646810e98af315c3ee87d1157d16d639a875704664742298c3ad04a62e8406a8cbf0b6a29443e78a3d0a6228dc04b8768997f0ef41198df51492327635b81d08b6b1cd42da4985875a0f0c1de83c10fd21f443f389850e3e129c29888d315261cd43ab823322b526164c280d5022e10541de81df01aa045c62ec42100364eaa4f2c3bd022e10540ef498581aa108420a81170a720f0c1de83c100361e5c3b488db0e6a42e488d8787021e08cc6d289b501ee28b246dca7b012e287a3b4c3c3077a0f046cc8c9c8e5329dc12980d5022e0ef400e801b0f3645643908aa3143602b404b81fb13d6122e0f18f5a83bf015c08840d5891603544f28ba104a60eb421183c3077a077c2e986e30e3a2fb43948c572aaa4432394c253077a0eb424581df0786174c38e89e50fba33920efc1df197e03522d0c3c3077a542a29ac3c3077a1682299c7690fd61f5454d448b81aa077c2fd40d581aa077e667898481ab2e8412983ad077a0354245853517da01ac0ef8abb0caa27aa0efc48b01aa16bc29a898503be0eb44f28c3f0a661ca45d083c307821f743e88abf22360d3229ac48b13ca077c4c283ad0a6a236c5f5cc0117d62a4a600c7eb0fd22aca46dc3ad13ca122c4c281df0a6a234c39a83c30782331a469c8d315361f4454a48d38fd21f5c55e471193961fa44e9448b8e22122a415c9cb0fae275a3b4cab90fae2a4a388c73303be26141e183bd0782050c66145b587860f043c3448b81aa16bc2da8a1d0ed231dc38889e505ea077c28a898511a614cc53c84cd150e11cc24588db105630048b5897891a7108420a85370e321d1a3b4c1df0842105426e84e30a6d16d606a89e503be261412983ad084210542da876911a6317429b85fd0c2a30dc26e8a5e91a7086c4e847698e161f8c3f083bd14322a4c26682a703c214cc541901d1b9a2bcc53a84730ed221d42d8882c8b6b035438589e5075a1f8c3f081df0a2a26142da8a19152613342998a8314ea11cc24588db10564e5427389748b6b035438589e5075a1f8c0ef8515130a094c1de806b0ed233cc4df89cb054e14cc26689c713921cc4239848b11a6236c416882b0b6a2bca679c421082a1d1c38c853719c7138c5bbc4e717cd03564f281df130a094c1d680d507860ef429a8b7722ae333654587e915452dde1e183c10e66335454587eb198e2a8206ac9e503be26141d68b77154a28543ee87e30e1e2a8c5458533099a139c06a4b7784a60ef42eb49e584a60ef44f285d703be)) (q (ReplayFast.packedGroup 6 0x26e44ce80b30126034c19b88451462222c3aa83208e5b01b4526853106861cb41d680d50f3a06b4652806d149a14c4183817f18de043438d8421082a005c20d801b0a7e166c265856906e20cdc0348cd88e5b0eb406a879d035a32940368a4d0a620c1c637810d09ca08cc17382ef17720a64929410d8e3629e40368a4d0a620eb406a879d00d60f0c1de8017003630b41e38aa50e4a0d0c396804105de176419b810c8e5b005c00d80a9293e013238dc79d075a035438d8c6e8a6303541d6879d18de14c453c871b89ae14d600b84db009114c62988a1d00da29341d680d50f3a06b46528c6f0e5a14d438d472d8a622abc06a8abb0c0e275238dc06d149a0eb406a879d035a32941198c6f084610841e0830f053208bc0ed871b0da60ecc174836d18751c6e0c581b9038226e457889788a6b108c20d85350532082434b86d08a6b0b9416c801d002e086414b92cd008d14c606a8abb075a1e7463783c3002e0efc8b489d50c3a308c53241ad8f9a1f1c55d40d58f3a0eb40d680d50a62136438d85b30e5a287403583bf099a138c2738a8714ca25e41e382f9154a44d429a8aae8b670aac2d9472d875a1f1c06a853109b21c6c03583bf1432133427184e7150629844ba82d505f244d429a8aaa8e3729e43e38a748a6314c43e387c9152514c655a87d3152d03563ce83ad0842105420d801b0a62035427484e309ba25e42688a97226629e429b8a870abe28740558547016a025417c89091f0a23942be95ea81ab19c429880d514c914c63388233035a1e741d687c90a622a2c2d984e70ce2285427184d914e225c417c8a5b099a29fc38d8be50a6b0f7444b45318e960eb43e4872d00d61c2c29a84e909c613744b784d1226629bc53e8531142514d61d687c9035a005c29a8b7714de138438c844f889e013238dc017232114d63a583ad0f921cb403583c70a6a29622d9c7330846108438d859fa3a20cdc3b2453580d60f1c38584e7226613344b48a0d14aa14c623982fd854e16fc2d99409057906b63ce806d00d60eb43f584d9146e064e33884e314820f1c51a406d80d60eb41c0806d0f3a1f2c3f58c5709c613643388a6514f20f1c552406d8702064c03681ad05fa2d22101cbed040608046078c670a750bf655d83ad18160f0c1df9169059f181460741ad80da064c55d83010e560eb461f838117da2afc61b84e50996135c6078979150e29e405a84730352035c42288dd096224242a185e7224e28c415483591101064e338806d00d60eb45528193035a14c20c9c06d154a01ac0c98a97035b138c53283c709b229e20c9c06d157e30dc557872f2266287415382f501aa299426e8a7903261d1c26884e90dc62a1c4bc95db016a06b450382cf06b608148644193954a17f44ea40d5954a01ac1f883c714f21c643a38c7680db0eb43f180d5032601b417e8c650a62555437187470f750bf603680d5032601ac26c86710a6a138c63387ef099a0df434495551df61efc37187490ec6150c27387470b3e1ca41ae8769138e29cc4b58a6d05fa28923b4c3c7139a2a744b88a7f14560bf617e8203016a0f741548bac8b3f27145298a5b12d229545118a5f05fa080c38680b50e6211cc15483590b3d14d633883ad0fc201ac16a853480db03540c9806b00da1da426c885f1306138c4e8c6710fdd260e1d687e100d63bec2718671130629844e28a5b0d0617f452f498385aa1a0c4c183c7130b27343048a9c930727d4539485f80d6549427187ef03be1b8c3a347ef94d62a9c1e38a7a8ed30eb43f1806b07860efc63289fd013a0d6c53e87310ed25494899874722d22a2c5098719151e0a9c17a8a6f040a0f1c52c84e912de02d4a214769875a14c43dd8c6480db03540c983ad0fc601b4632853113fa26b43b487bb8f761f763388a8a8f77272c61b85fd151d1da61ad83ad0fc601ac1e183bf2a4a44cc3a391691516284c38c8a8f054e0bd4537872f040a0f1c52c84e90f7625ba036c0d5032601ac1e183bf09c601b4338964b09b21da4899916909ce1f7432a83ab13ee269452f8a0d12d21cbc10282f503c602cc58447dd94e227fc4d88a9d142a25c41ad872f040a0a9c17a87bba72a02cc865476981aa27440c94671aa4a19c229ac4e314c101b606a898301aa064c2718535002e17d40258017083601b4035952509b21ca45a389ff078e27e2394c9b1078e269a2fac017083601b44fb8b47134914d606a819309c6005c0de8048899f212406b41a387860efc52f91691389064e1d687dd0702266c5f68c57032628bc0cbc7632aaa30e20c9c193075a0e043ee8197187a0eb40d183ad18ae0e0466d8bec834730fc0de89b70702005c20d853b00da2d1a0cbc75105520e041d687dd187e315c2678193136e0d745f682ff032e02cc0d18883063f05743418689181e081429d415d83fe0eb45f683c3077e17d46078205040614ec60a837d29660a542a1827300be057442f831e899f0eb45f683c3077e1cbc3988c0f150a1a0c2fa855705ca1efa0d1c3ad0fba064c4db835d111e44520c9c3ad18ae30fc1c08bed0fba0efc1bf81b318a232342ac809d27221a245178a85181e341c29d8c5f055208140c9897705fe02d4441888f296a03d466b818083270eb41c08bed187e315c2ac837f017a335c0c340d581aa045c00d8193034644cca5e41a38326) (q (ReplayFast.packedGroup 6 0x1ac20a801d030a592c0fb80592266525450a41858eee44cc50f410381ee035400b83f1020606143bb804a830b19c4119873301ee0174035842308421fbc50f87190b3d040e1f880f701aa19c402e806b020612041e387ef0eee30dc4c2410387e203dc06a867100ba01ac08184e10fde29c43bb8c37138e17f4539410381ee035402e818505660fc4338806b003a0efc38c87ef0eee07e44e38103201906161f880f7002e113a07bc06d0376080c51e81b512ce03dc0d58184840706ec036819389b228dc0c9806a837701b452583ad01aa017452880f714161c3c5f682fb0fb628f40dd8203181630dc167423b82aa0faa101c4cb0b3628e428a84e509ae259c51b809522d62b2446c887c837701b41d68a4b0fb628f407b8a0b05f61c3c153805d14a2150c2ab85591472268c05c823b14421d440dd89670406302c129890904a1094e0368a4b05f6237c43b916b04a3135c51b420380da292c15382fb0476288405c872b075a094447294530406181460d4251817201ac1fa84b2847702e40368a4b0e560eb45f6805d14a20f0c1e0876322364cacaaa86830a76303c1b3820505a6238c2fc890914821c8c51b41bb80da017452883ad14961f6c51e8557147215644d180b90a8603dc50582fb0e562fb415384db146e242446f88e515fe514c61b85e3181d03de899806d075a2fb402e8a5101ee1c9461b8c2f181d03de39a82ab23a22fb45258c37181e30bc1de953d03e6181c60a40d581aa44cc03680d501ee06d40c58184836b19c4520806b09c228dc1e384e9146906165058671148201ac4b38185146e0f1c51a84d1147216fc5e241858ce2290438c84dd0e8e28d430a89c281ef03542108415003606d426c81bf038214fc054818501ee1bdc2c790fa830b105402b84d9084214fc02e85b314f6267c50f8525012e38e207bc395037e006c26c81c103720c4c3998017099a033417881ff030a06ec89980f68377006c26c80a9082a015c4b28a251312024c2928e38830b108c00e93e1265503de00d80a90842043c0c289a112c6261c50780f701262e920c2c2a9003602a420a80570476061471c852512d6269c53682f901662ea41b181ba84770aa44c7897f12ba26441b182f901661de40ddc731219506d60dd81b483bf108420a81430a7906ee06a83a52b8619c4b25805d0846108420a801d04720cdc19c81970bf614f44cf8a9b13de287c553852103c636ca0dac4230842105400e8239067214f40da41b793c61f7c4f441b5884600746368423082a19b4ae183ad00ba038406a801b06a617ec64d912719aa3284a7981b50fbe27a44cc8aa12c2e195463941b59526264c1298a8b2c2e193c7c3415d8842106c0b494d481c32ae43ef8a9a81ab03841d280d482470a6402340d581c20eb406a87db00ba01b41e183bd17da294451e8123189e077c34186c50dc6303c2e98c1c824701b406a83ad0fb628f40918967036a28843a882a9060a017452880e104ea1cac0c589a301660d8c0db815d06c602cc15483050e560b4c41481ba836f2fb433986890d0614ec607806104a106d602e806d04762942091c3ad01aa1f6c0368a3d00ba2944070818b084600740db81bd0246484499540e1875a03543ed805d00da03845288a3d036a08ee2c7912681af1cac18280d7108a237436e8880836b0eb406a87db00da038451e805d14a22fb4395818b077e288415481b5189e02740db86890d0628e44b3853b181e02d41828361040a496416941b580da038451083ad01aa1f6c51e818b1346048c0de81b512cd06ee18280d6836b02cc18287510e5606d442280d6836b02cc1b182a900ba01b452883ad17da22040ae86890d0614ec5cf8c0e824701b44d18a210ea20eb43ed8a3d13160c8407b888f112621740918525146e33941b182a900ba01b452883ad17da02cc18f93fe81c30eb406a87db08460074070823900ba0eb40da81bf133e065c5ff41b58672264a070c3ad01aa017464180e118de065c5fc40e183820cdc0dc8c39075a1f640c581b501c226ea0dac1c1022e006c19b80a704ae105402b81ad143225d4048961081c325ec18280b312f6038450f41ad86e6095c0e080170d1209cc1048046821b03dc0308e1281ab01b4211801d149631b40368a4b143608ec06a810d12ee2ea40488c7d1335056e391866e821b0eb45fc8a9500da292c02e8abd0842105400d81b5037626dc087899b0a7a015c2908197145e03dc72740d5875a01b4525805d157a286c11d8bf90846007443a888b01aa25dc0da81bb136e266c5998a2f0ec6555411a40d580ba2af41df80d5016602d44db809d1509035643e882914360be40c580d680bb01b41d6879d01aa31bc0d68ca5021a1f14525815b1436017411dc18b037207040df89b712ee31a44cd405d875a1f1450d823b00ba320a11dc70f04ea0a5c14c89eb140a274c10082f703ba0ae443d8867044101761b68a1b082a007400d83b306720c3c18889eb00ba266c4e981f512ee029c0ee80911c5d056e06a806d075a04343e28a4b0f3a06b46528c6f08460074183815b02fe0cdc11d415b875a1f140c581b9038206fc4db8977133602cc0ad8337145d056e3a5832101ee056c449854d10ba2a140918525098629da086c3ad01aa1e74637806d149a2aec298871b14f204342728979060a1cb40c581b9037e) (ReplayFast.packedGroup 6 0x8cc10d830f101a20443fe94ef153630d455e8a890e061814535804512f60c140d584d9816a4502266c2092a65123677e83f31e010eae03683c1077e0324260858d2b3d03561d580d508df108c00e93ce80db01b403d8a4c889f01ec02e8abe87570354211841507860ef41df916908de0eac11484d9084610541de85ff0bee113c55143ab81aa08a421180d5003a4a1406a83df075611bc21184150cce0db402c83bf078645a410d84cd091a13a426e8275003652545528971148213f40d4830d2332399227ec07b0f8625c45388a41142a1c340d482ff0a4111be1d580d5084610542378ab307be199c55085b90b7e08a402c8e7687bf108c20a83c3077a1c5c1ef446f877e0f0c06a91691556108c20a83bd0bf22a84114844e87570efc1e180d522d2108c20a83bd045211bc55583ab156617e42278aa08757035411483ab09f9148604a838a89fb108c20a8667077a1482237c0d50452108c20a83bd08de17fc2fb84fd0756199c290c05906da3a5227ec06b084610541de8aa3293a175a237c0d5077e0f0c8b48229084610541de846f09b3113c3ca446f81aa0efc1e191690452086c266848d155e108c20a83ab0cce2f9432783bd20da138c2378a8e899b180430b860d155a0eac5f2448d94be17fc2fb8a630756296a1efc66d0ba50db61b689ed192627a21b6cc750ca619445524215802e307c02541f787860ef4380870b0e06176c55140d581aa108420a801703ee012c02384e509be364c4e589c70a3601641ef41f78846105400e821506da07dc0fa866d0b410db610a80d500f61b241b685a12a850f7e00b913707b10db61ef821581aa01ec1e183bd002e0efc15182150d8e1b242f685d7153a181c3048aa3183e296a10ac0d500f60a8c2118415077a08541b6844f8cda175a1b6caa10c062a7210ac3c3077e17c410a829e8547108c1e1841b077e184c2fe86150c1e0db47e58aab0be217b410a86930ff20a8a1b6c3c3002e0efc36385ed14be307c55640d587860efc4ea836d154a17f43078aaf156a17b436380d487bf00740fb436d86da2aec211841507860ef438b83df0ba64c5c60b43df86da2aec1d5c71707860ef42ec436d87be0db41de801d07561b242d081f50bad0f7e02e8abf13aa0eac61b8607155d0eae4ea861915690db64ea861315490866281821886cf15ac46943638ff6335a1a9c63927690d1e3e4877c8643050c5b5431f8e262d6a051c0a303a10c4e220866e84cb00d4b10403984ca00e217ec40319090bde21a956883771f540dd415d8b1e057216ac7c913290b4e22e8b68807f117401f407b8ece01ea167c29519e10aeeae5922c852f0474a3a4263a7b24e0a12bc053243d094e218926884a3140ca9d42198dea4622101c431277d07e6201930c83c7106499741bb8d3254aa0dbc6a513b106561fc920c831b16a4904418588aa13f20bfc43523fd048e1fc91ae82070edc6ec40f781ce0f7a070cdad2175035603d806d149a017455f827503a2035412c829e81ab0dcc39a801d002e0a5c14c86830432005c0ca407b81ee0eb403d80e101aa2fe40818311003a05fc2118234820703dc06a83ad00f603845fc81b718dd038607084e5020603dc06a805d003a006c0c281bb12f6048c4f78c8306da0cdc19c83b3143e267c053830f012206344eb81f52279061608180f701aa005c0c2810301ee01744dd812306e24fc402e80f701aa0ecc18789d705b201ec55e8423082a0efc337912b0c0e2ac2091c017024506ee08180f701aa06de00b81858eee011a081c0e100f603dc06a805d075a005c08181850fb206dc0dd8a19066e0d0c5168bff199e13944ba8c7f136a3bec2ac82630ec106ee0c280e1075a1f645ed818501c20eb402e807b0206132c3ec8a83036e1cd4035827503a203dc5a587030e560f0c1de80b5037621d443e88dd11b2135c53a8473012a242424685430ed62c4417e86e30ba62a820ddc77918b106de1d687d901ee017403d810306e6035460383b2830b108c20a866d082a016400b8185083601a403d83ad068e2acc02e810301ee108c1e183bf0d5e1a8c7128ebf00c21a444db85f10ab20bac952418580f60eb402e810301ee0f0c1df90ad155a06141498a02830b01ec07b83ad00ba040c1b980d507660efc1e190ad155a0c3c50140e180f603840c28ab314c601ac1d68423082a0efc647866d0ca60eaa0c2c0e1002e012c07b80d5075a01b43ec8a61030a108c00e82bb0469061630e8c4682072af43ec8ab881c301ec07b80d500ba0eb41e183bf16921ddc8b48abd185a1814558407b80f6138c5bb807b81ee2ebc1d6807b02062fdc06a80f7062601740708af70e6609d40e88b4b0842105400e8537030a3354a9294650bf61c5c21083c30782006c88d83430226324423c8c9f1331061603583ad05aa1f7c3938a6e820713a426e83ad00f6040c8998a130fbe2862081c2b301aa03dc18983ad00ba01ec0708af70e6609d40e88b4b0842105400d85370156040c537896f152602540c28771036e17ec66a8f6103c62a2a0c2c6af1f0d040e38787df14ea25d428d8779012a21f446c84d115922a0a03dc0f701aa01741d68421082a106c00d8103030a0acc0dd8a9b00f613a426e897b09a214dc53d80ab012a157c28d8f4f0aee3e120ddc0170eee012c00b8c1e830b03dc06a867100ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f0c2a38a3d12de0d7c17f8aed1052227c1c7828b13c50af61de8ced1fc6000c87b8e62834703040ad879d00f6035439988170b32105402c961880af03040ad879d00f60f0c1df91690436035420a801700ae0b741768733045e205c02482bd03e60164b0c81bd06a9015e11983c3077e45a40ad80c10436035400b841b05a2068c02b86730cf21b344fb820917ce201486a806704e606c61ba952680af005c024815b0182035411983c3077e45a41688a3506be01ec3e193970f3a108c20a801708360b5418580690d2e27dc784904f00c201c44d28fd91d1206c402b430b92b244e403d87c3046620144d2819b05990b5614589de85a30ef400b804903420fd41fb80db206203c45228fdf03360a044d988051401068600b83bf0092106c0d083f901e240f47f4806f289a3c6a0d0c3bd077e418c817807501e23f7206dc01700920ef41fa83f70bca40c483780f1238a3f7c0378f0e8183030403d8c3901aa005c024836f2b860c3c4818209102220341e183bf22d208cc2118421082a0ea48fb832b2c320ce4178853d0342036c23c42bd86162f9452f8611155906864cd89970c0a2632060c3bf008a01ec408880d061e056c1e191690466035400b841b057a01a4033934b0412240ca7781db09de06841688aad018225ca168c30f00f620344088045002e106c15e823300d2019ca77890303b613bc0d0815b0f860b444bb8a850a8e02d418c894f11ba0b54a2043198356211447e831901a2160c17c808f0a2a197c50d42d181aa0c3c03d880d1022011400b841b057a4d2c119806900ce53bc48181db09de06840ad82090f8603044b6854705a224bc97c85f912c607cc4b842d18e9601ec3e1894f11ba1eaca2082d105ab179425940c180f620443e18233084206ac18280c1125e24e44a788290632034405882d1011e0bc49cb86e10ce60e4c36683392a4d068603d87c3152a25bc53e8703060a1cfc498893910ee20a457681a113260d0c15c8a12857b0ef41df804500f62044406830f02b61d2c3e183c322d208cc06a82bd151e2a544b78703060a1cfc497894f0a4a27f4104836f04e619cc361939706d617e44d68a8b29de43f427742bd877e011403d880d02b61d2c3e183c322d20f0415e8aad12e606ac18280c1125e24e44a7882906322bb405882d115022f4c3d542bd808a01ec406830f02b61d2c3e1823301aa148415e82d50a4a26dc50284cd29de19cc2988a84857b011403d880d12ee06ac187815b0e961e7406a89551092034404782bd0b3e1c0438782cb14350af64aa884901a2023c06a8423082a076c15e8a1b293e2a8c02c89eb0cde1954a0942bd92aa21244a98877057a0be453b8aed098a2a122cfc3bf00f6254c47c830f0f860f0c8b484230836240c34b853b8d9a19143ba4521861e14ec0d585208a7701ec3e183c3077a14ec4aa893325f217e44b1897103e61c942ec453b8e9601ec3e182d512be14944b084cd29de19cc4b685318a8e1e9a292c679273d14863a5807b0f860f041df8305018224bc49c894f10520c6457680b105a21eac9cb85430ce619e426089fb05e70824a8c415b80f61f0c10d83c1077e056c40688110ffa2af454d8c3505e61484022897b060a030449c882911fe0c6457680b1151213142608a7b0a86146c2c145218c0a29aa179c21b186a06ac179897a82b701ec1e183bf22d2086c0ad85210fee1fec2ac80450a4a306c5258605146914960d78a8f152a181452c45218436294461a81af03522a6c4bd880b157a0bce302804514d5056e0ad83c3077e45a406a82f314a21484292853100f608cc1e183c10b32205c39983170e822d0c4814531882a016472c452594a20a2c4f74521843630d421180170836282434b82810a4a29ac0248c2907f21482292ca0900f61f0c022897b05fe14945e08abd113a13444248aed15110bce03d87c30fee1fec16782f3008a14c45258967147a1c0c182873f127220a4576875b14720eac4d1453180f61f0c2928a95140a25dc140835b05fe0e3c44e884915da1d6c54283ab136d149603d87c306021c0c39f893b22722f0426a896085e70b3c03d87fb0fee0f0c1df916901aa005c024807b0f860bcc2928aad148a280454783011782451406045258a4a181452545258c0a2a54502846b050214860788fd085e701ec3e18a3513ee298c140835b06021c0c1c794c31139056e03d823301aa005c20d806900ce14840ad82f30a4a1cd440280488a4b106c00b806700d2086c1df8c3514d64f6c024822b100a53bc544915507ba36da179c21b05e6294461a8a6b035e2a6c405860515790bce20d801700ce01a411987350ff620142ac415b81aa148420d801700d20824033807b008a14943fb87fb0d120eac27786cd0c8a056ca93822f05e614c42ac853b14722a144508a268ab315640d481ab147915664b381af12dd14ee576896712ca22844bb453180f61f0c422884d111624eca608a4b179628ba0adc423082a0f0c1e0815b22351496022807b0f8629444bd81a905fe149440584cb157a2a2426cc70309b11496528841b002e01a4022897b05fe06a410d8c350e5e08249a5807b0466108420a83c307820efc40b8a9b0e660c5c26e874109a24a74178853714f61bfc54480b10e1a146c2398749063236f47f588450bc220b2290c41b002e01a4033807b0f86) (ReplayFast.packedGroup 6 0x181c54e40c9808a005c023804b09ca108420d84d30abe13a426f806d082a472405e8a95150a146c0d18eb0817b011400b8047009613940228017008e03c454b80bd149a06bc02289d5051e01b400b8047009603542108415077a3f3426f91c901d629e47e984871e8d02f602289d500da1f0c00b804700f6203455d80c9017a010450e92f9126221dca5c81dd13d903260d6806d00f61ff454b8abf0192005c06a84210836019c2b289b9033a33b20d6c3a900db011400b804700f60354036844f062203c48ba40c98a86152c2a389b901922a1a0d0c51f0a2e22ea0cbd03d0bca413a0b6cc33206d05760018f0882b7000c73e40db8d3e3a2203dc07b008a2f740228423082a19b416340d79406273c5558619155902fe21180170836006c1df8b9517021a3203dc045042901768b480d6808b30e40cb836f01b6076c0ae815b0c8a017403d87c30412011406a842307860ef420d83bf06da0f7c0b681a114322acca5c88770ba643f453389310dc21ba453a95bf2a32531405f89748343108c20d83bf0d661ac434d8a67209d05b61b681db07860efc856864500f61f0c1e183bd21fa0684329816d13cd068650c8ab314ea0beca5c913f2875065e06d81db02ba056c02e807b0f8630e402283c3077e0db41ef8815215a065c3298a4914322accad38af2832f279c4f4816d8bfe27aa086c359249a2f2a06dc0db1872082406a92e481b730e410480d50c8e017403d8045103a056c32281f702ba1f0c1de8017021a0c5402485d70996135c06d410d9872082406a822e81b7036c327810c82bb056c022842307860db40f9872506c9056e0228423082a19b420a805902da05741848355008a017403d8317103a03541de80170836504c03380030366056a0aecc39041203540ae416d9872082406a830f02da0576ae1815c82db01145a6415d877a504c0018df71c0e0ef400b841b00ce000c8c5815ba06e5224836410d94820a4427e40db95662a0c4ba8a19057a29d204ac0951566035e04a8aab0bf22a8204ac7950bee17fc551405d808a2ad402e828d13d9017604a80451872082421183c308360efc02e85f10d1901761df83c3187242b4557837d01aa0744022841b084602549fb8ab5041201740368be9061e0bc4117815d162e2c4202ec1d107860f043d686ff0e82017204acc3907860efc8558aaf008a2ad404a83df00b9025661c83c3077e42ac5578045156a17dc552405d8bfe2aea02bc06f1cbd011602b80db008a015c06d81a1150e017404a8abb07860efc8b48aaf016a0c1406b806d149a1f0c0d4810d140e1a240ad854305a1056e211801d254608e2086c1a9060a1cbc10282811782441444e86d91266056a06bc05d00ae03543fe87772b86035c1b181bf037206b42c7899d199e26e45039127021a28c206bc05d0eee062c1b987fd061e015c06d81a1150e025455d80b5019e1cd41e183bf22d22abc119801709de077c16a854302ba05b40cb82f1059e28c40ff8a0706c2035a16ac7fd060a02d439783bd07822c446e891270dc61a2451884a7140e0aa41b0808f040a4324823409589c6137427487f7152e29e44bc806d22662c040d58a1d0dc6025458885432745017602b81a1150e036c11983c307822afc02e87c305aa29341af82ed15761ccc27184dd09d21d0454b8a7912f21bfc2a380b50e9224244ab87aa85db293455f805d0f861cec180881709ae139453c8979298a02d40d4914285ab015c55f805d03422a1c06d8811101a2a5c55d82d5008b01144bc42d58a8e01743e181ab060a0b4657680b5108a213446e893b095e1b5c0ad41a181b6015c26984d1099613144bc8abb152e29e40d581a1143a0b4463783ad298a205c49c882901a2024c1a1899c85a3015c06d84d312f2134455d8305098a29e42658a9705a21f0c3fe94c5075624e4a5589b885a3015c06d84d10996134c4bc84c514f22a5c0d581a1143a0efc036809d0eee0d0c0e241a195761c1c1828095237d036e02b8a6507860efc8b48aaf046603541688a9708d606841ee8a870e72036a0d0c3bf1bfe0682168c05714ca0f0c1df9169155e005c02484e70c0a2aea15ec095177503261e083bf019213020d1cabd0a8e2a520adc3050e7d030638787031435015e03d83c30466108c21083c10836056c3ce80c100ae01140d182bd0316166440b81cb039a0c5c26e874109a21bfc2af876506ee041c17680b10e9601ec3e182d112da29f451c8a6d05fe0d7c85e838f05162782168c2d105aa52c44aa884911c224244b582ff15d90bb600b841b0dd60624104806885ab01ec3e18a3d146e146c1a388fd0b050af61df8057008a03040ad807b078645a406a82bd1016132c26b82d506160bb451c430b8e9601ec3e1835f035225dc18087030e7e24bc498894f11f24e5c339853a85db01ec3e1821b1836292c4b38a370e062eec04780951416527c61742d580f61f0c16a82ed1496259c5e88a3685db0d7c18582ed271625da185c07b0f8629dc4b5830109b10bb6239835f00f61f0c17f80b515da2114426894f11ba24ec9cb84b1298a179455642d580f61f0c4b68a8514720bfc26a42bd877a0efc02b80450182056c3ce807b078645a406a8421082a106c40b855909ba134429b855f057a0b445408a7d14da146cb1f8fe11fd6000c2f286c321ee399a168c55900f6)) (q (ReplayFast.packedGroup 6 0x2b414887c301820cfc51740c186be1d543d4895922720d245e6899a817b01ec02287f31006201c06080bd1559030603d80450fe6201c06080bd1555030602283c3077a182c30c8be50e3a1e3c2e940ad808a01ec403806d1492200c52586190bfe306a03dc19d00da01ec02283c30782041c66381a3015a01b452480c1193a381a0d1c07b0f320112056c19d00da041c03d804507860f04056838503a21e1a056c0ad033a01b4083807b008a0f0c1e0878700f6050c6dc40ad80da02b40d18db9035a07320d1c04500f6108420a85390e3e01b40ce8017186203041bc922f18b5067603d80450f220eb2056c1a5035e264a03dc41500b201ea04bca7714e617e4538407b815a01141e183bf0346025c10d807b0e3a1c540d983ad0d8e06720d9c21b00da01141bc87f1053501ee04b81a3046602b40228c31036601b41d6807b06f106ce022821b07860ef41df86c70d9220042e9819d8bda0a8c0ce4097834608cc056806d008a0f0c1de83bf012e30c423789c310560eb436386c90ba617b40d989cc812f01b402283c3077e1c7438a8097138645a46178a44812f011439087150e0206d40d180ad035e025c50d89bf0fd20c0439f829512762f244f84097836a06bc02287150e3e1c04056827503be025c211801d03464f3c056409785ea271c4c08711012e0e2a0efc0450682011438a871d036a068c05681df138228ac51782950fd2276c13c89f283bf0bd41ac81b5035e02b413a8387113a21e402287150e3a1b840d1823307860f043c083ad0fd2333485189ea836b01b40228423003a28f40da81a519ce264a0dac06d147a068c056804503ee284c0ef87010e3a1c5454581b503c2272a0dac29513c627f41ad81b483c3184c54a41df80da28f417a823304ea01146188a9b06be0e1c44e887903fe077c1d68379245e19c44e58a8b03c22f0a0ffc66313c6428c54541f7834608cc056806d008a1c8461881ff0d9207da0ffc1a3046601143908c3100da02b40ef81f7842a0eb20efc3c3077a0efc36388010ba617b454a8a8b0bf22a3a0dac2f504ea0f0c1de8387113a21e485182b91516076ca9641a3815a09d4036804507860f040e880c1075a4f643c040d587860efc68587a913e219cc33a90ab142d0306036804501aa03045f58a3d14961f9452440d586ce14cc51e40ad815a035402240d785160a444f440d5884633ba056c04501aa1e2c06b806d015a15640e68db9008a30c406a83c30782068c4cf87810842106c39c91b11b86151c4c841a381aa01b40568559039a36e402281a31b822c7462e83ea83470f0c1e0878081af035c06ac06d015a15640e68db9008a0eb406a8a3d034606d46188533245e272c1478e588347011438f87150e42077a06ac3ad00da02b40e68559008a006c0ff81a30152035438a872103ee0de206ac7d700da041c6dc8045186208144cf8a7b11b60352102c423082a0f0c1e0841b055630c437f91db08f2267a0d1c1ff075a02b402283bd0782006c38f84a7034644cc05341ff875a01b405681cd0ab201141de83c1003607fc10284a7014e0aac6188215a2660de2102c9671316006c0548a370a3a024c7a741ff80da262c022801b0e3e1c8496f8ac1146e035628e8f4e815b01b4022801b01aa1c7c3c587150e420eb41bc80ad03be07dc4c58a371416069c28e809701e23d3a0fbc01b015a30043f487f114ee266c50d8a050a3a025c1408f6883bf01b41bc8045147a264c5378a951426069418087e7063e2a4c43b87f1113627f4140887e81ab035406b83ad00d606d427084e914de29641e387dc836b01b451e804506f22a5461887e704662a4a06bc04507860ef41e0878f01461e0439b8733151e2a542fc85d31515035602283c30782035c06a806d008a0eb40da8379149630c43f28233149106d603681b481af01140d780d7075a01ac3eb81a309c213a40d68c3113a106b60788db8834701b40228c010b6a0de2083c7330e6a0de206bc04507860f0406ac78f01461e0407896188193000c74740c18e2a30c205fc3c30782035c5ee8737017a1c7489040bd87860efc05f85ec80f7086c10a406d989a01162108415002e0354022807b0096011c03687c3017a139426f91c909d203c407184d3018227244e589d3138e146c0ef89cb138606bc7e9828b1379030602280170096011c27484df09ca01b403d80c1102e30dc0648a770c0e29ca064c07b008a005c023804b09ca13a403680c1102e30dc07884df084210548e480bd01aa041c0d6851b0192181c52241078182011400b804701e2012c27484df00da108420a91c909ca02f406a8a951496146c064c28f034503060228017008e012c26980e309d2139405e806d0f8601ec3fe8041018207dc08395c30191041e210841b0abe0c0c39f892f1262222c47c810703fe28441a38a1e820f108420d855f14fa2a6c06c89ad16fe03d49cd87431452041c4c941ff960a2d5c0ff8a27067226420ffc8dd29920d1c4dd8a33133e041c5bf41f7808a005c023804b09ca108420d84d300da01ec3fe855f01c6010427484df082a472405e87c314de29b453b8a7b141e151c97c892f129e529451295c306723ac4b0b898e83bf1ff402089d7137e0d1c49792f8836730844e741ad80f6011400b804700961394274806d102e30dc3038a8e834706bc7e9419d9546) (q (ReplayFast.packedGroup 6 0x2dd45ef420d8d4a08a46a4891d165a398c07587832be5081600882291a920fcc48e8e61040a1b1414f826101d6458c92980152b21081607d8e150452352448e8e670d0a22cc46591c317be1b2407582a52ade458a0f0c017005e074c888959126b506d607d8e15005210ac9454107803202045f840d79cb201cc70a4011a1e600440f080d703fe3f0a06bc01103c2015409983eb27aa3fac7ee95c71e96121c1da90f71fda17049a48b27114a0c740bd93a91fdd00468798010803b10bc35890be802306d401483b700a2078408390f727aa571c02a805901ae045c099841907d608140ff801d1fc23f047a484fb004201f408082591fce0abc42c8011104248620ffc05504524b1c19e91c0803b0fcc02a813307d6016420c811721ee4f5406b95c700520edc028820d09f607fc108807d03be149c011956b255204042b58061114a096441788af27d20072108c3b72b8e015409983eb07e64f5402c90f701ae045c10681ff123a3d146c88f5529ca4ea49098259114a0c741928339003200540eb90c3115e491c14d931927a205348e6893e841b0fcc20c8029076e11340288f4f1f8e01f401194e5114a22a441790c3115e207c4658925039e3fec11a921304863ffc9f4869f1b2908167f28ffd1ea60fcc0ef956b255215ac2b68061114a400c41788af27d107fe27d844d00a21a7c3148253110e17047a241f78d8e439a0dac1e104ea041c7728077107a227c87993d51dc60fcc87b8eed088e0edc13a8ee92b8e015402c8ec5022e04cc20b92a907d6229402981b504a6077c0bd85270f860e9c938856b1dde3bac1668b8f184907860fb90f303c107de0838fcf00e63b920f0c10703c207dc9ea81e100e63f341f980512c7e571c7a392a90a4e22947ea882f115e523402c83eb03be55ac2b5806127d107de03990f71fad07869ea8ee321ee3bb41f98447076e58fca46805500b20fac0a2841700a606d4762852704a655ac7758629029a4c3c77741df87e6383a0decb17247d06d67718ec51de20fcc5a741b3890e14a2083d35124fe43cc08341a989ee15b42954107820e191400194d31fba3f9c0d493d51fc106a61db81a9035b52341f541a98c5210bc02984fb118a216402c8055082605148da96011e91041e87990f7020d06960128b668347005c812419fac5639820cec42d1cc1064e03e810083231ec4533410780063f9206bc42d085e3ff206ad56b07d5034e9ab94650183083489540bf8a22477205ec72323e902d681a80031e0902b672f8e5b1cb201cc6cf8e14812f005c1088217003d025638b849f07ad024e7188e47220e3a0a03dc03508ba10041f4406d843e220a035c36921c101761d4881c808b1ce4275401da12a3cd40389004803704ec186401780da017411980ad075a01ec022801b002e138c26b8a770fa229ec85c87f106c630c44d389f90e3a2d1c2c7914f0d06025a00bc07b002e45e400d806d00ba02b41d6807b008a007453b87d114f642e43f88363017a269c4fc80bf09e1007629a807a8037120403680ad00d60eb403d8093016a139c04a801b0fde1f4453183c71545006e049804500f602d4273806d00ba08cc00e8017003642e43f88c310e021c840608a63134a27dc2fa8a0d06020d7414081bd03222bea060c07b00ba0d8c02287f121721204056806b016a025403683c70e5227fc05fc0f1168d0256022871d012902f6056807b008a0f041df875722c102d65f3809380da01ec27184cb09ca024c17f830112ed024e036805d015a0eb403d8045012602d438e80bd154625c453f82a703521f440cf8aa7108a42e43f889b113fe30dc5cf8a9c816b01b402e80ad075a01141e183bd016a1f449c68aa2817b1c743908a14816b0174119804518620254553409380da017411980ad075a01141e18017077e011c8b480bd01261f442fc8ab10916285a049c045143625dc04980b4817b02b403585bf00da02fc2fc8a85017a25da05fc06d150225cc05ec1a91789024e0498349133502d6036805d0466011450d8a8512ee1c840d480b51862034c55e882906be227c4f5828b070d01b602e806d015a01ec0c9804507860ef405e871d271902f65258c2f1482184c60d409580ba01141e1961e80bb01b404a8a49008a02f404a8ab300ba02b41d687d1157230c406b81d080bb0f0c1df86e90e3a017405f4095817a02b41d6806d008a0f0c1df86bd17e6074461880bf0e3a45a404a40bd99c601ea056c04500f6201c40180bd015a1c842ef83c3077a280c04a81f30bb102b606080bd00f601143f98807015a17fc55c40ad808a01ec40380ad01ae035408380ad06be0304180807b008a201c3e1819d145a068c384838e834706941a08998833b03042ff80bc820f030405e807b008a201c08340d5815a0d7c06080bd0bbe01ec0228803100e1f0c3aa81a31432067406a41a387860ef446b889d012a21e438e85d903b652e20cec9592272235c083c5ff1431030605e80ad00f601143f98803100e1f0c5598abd052219d41af80c11436041c51787552952235a083c0ad00f6011440180c10fe62af405e8807156619d4148841b0846177c346875d055a286c17a835f0f86108c20a83c3077a0f044f58389113a226443c894f21461ea455186d50e3a0ae437f81db1bce52742ed40c180f601143f98803157a02f44038ab30cea) (ReplayFast.packedGroup 6 0x147e5eb89408a3b4c9c0b04305890e0fd421893c725510b3e16783051299145e172912b22a1144658b9216821f18dc8ad408b8116043a285c2292b891426162813b014d13f624983d286bf4e3c280835f08c6124431a816089d7128407580ae89d310f4a8b44e7858a074c31f91f70db64434a31832528660bd44888b250176032c06644e58c661b0c346408583a62c5caa38085003d13863b985b70cad137e36284d98452547a26ace291afa4b6a269c0c1124e2eca268c745103504d6162813b014e02bc00c8481026a4d5a262c42b085a3a4225ed3e311610de631b83788967046c27d817e812f025c5c04247848e1e9434044218c7253c409d8235003200540eb93b9084112c631c94508323123c31985790af6004470283c11c5211843618190895f045c24785c508062e0c21c92650c8a35cc69e8e11242e047c08e80111c2603c4197851124d6044a24fce1b25ba3a4a247c4391bf1122e74184371cf911e67108473886e386a237d18725da485a10fc0fb1c4d01ae0db867d0cf600b4015821f00d5119621e86330d8a0964ab392bd29424c4438e85ab03b20a9a074c0e909ae48da1cfc6c3073d113e2c99060854f09649d482a727c90e66362825924264ea415085ab07320ec4873868f08c21d8c3de442781e24aca211c5791c511086862884a883703ec77c441581f63bda199c14316c9097e13a889104bd0566199815887bf140c29b43c784d20f0e0b581248783381471143bf8f3252821dec1d3005e01549638109003d0eb6495849687572f8c78342a38c7e0a8a1d3c57b00210e8e07d8ec6872718fc12c91a4871f47ac89b438b874a441a1c4c00507990e1e20b84130f6e05bc2b4436788c20d9a1bcc50b02c10dde36390b686db0054018963503e90dae31f944a86cf142c31e8160802f074c36d9593002e480a1b2c507026e0d4a1b1c50108c605821b0d3770a6d0d7e3c9961286bb090ca2840db8d72036a1adc32b28d90d660758083025e466a1a3d4df047209ac1338343a632566a19ec4bd01b90ce676b8d9f1f3d0c7e78a80fb206d0c6679c8d9f20f908de230823706150c5623093f923610a9e23082a706150416220956681d3570417880e902090c461368234861711849fb90db02c10c0e18e832b2432392215dc05326c1092e1fc92ac80c3045c05440118022018472e422188061ec498796390a16142498041b588060c2a085c32f2bad0186008824b1cca1ac4110810b01f638541fb81b5088e10dc2018e6129a218fc12c8e570b760aec73486c7234a318c0308b8b28e2060215dc2590c7e10bc6a4891d0af21dc423888c911d2243c32b840f0a5651c4597811705762cfa125c91d002206d408583110443004408580fb1c2a00a402883f7036a09d42238e670bca521c35288b1116a22cc487891f1046232c18a8e570452074c8ce93330b5e399430f81b7085e18a4aae88bd04020c0cab094910cf6092c3a782210f9e151443243158022042c07d8e1507ee399ca4388b3119622c448786a50bca01440da8447076e10dc201819d1cc255848e18e69062a39942dd86290342195a18ac4390d9256cc1ea43118806352421c86c517060f5439184930b8a1bfc3c29388861b0cb411c430b894203ac8c3804f24d607cc0554017802e123a182c017177d031e00b80c685f7005c57742f5802e2bf2176c0172be10b5600b8aea8197005c06542d1802e4b5a05dc01701750b3e00b8464858f005c97742bd802e55f215cc017239d0ab600b90d88557005c8c942a7802e1d62151c01727090a3e00b93a0846f005c9a74227802e42c20b0c017084d007e00b801e8217004406b810b002206d46a4891d213d042e00880d702c200440da8d49123a00bc0e98039021609a4461401d847a18a435c83f70bca00742dd821d21de188210ac32504d208da0b0c01101ae00bc0da8e670bca396472b821d007217cc10a80d70072396435f8d49123a2ef45fe865b051609ec3688bd5178e0e8c8ba881124062be46018bef02c22dbc2a58e62842b435495941b5836a00448a58215044e534410a82270452396c3228d9f1c2a399caae824323822c2ca244227842a396c3228d9f1c2a00a4028842f088e0edc72b94e5004a229445488cb044e399c358847128e2096490983eb0032073c40f807d1c5a0a3c73483a70d8e0a82147c57925ea3982113c6451b3e385472b8029085e4a2a10ac64501590846114820d844e0a7c130825d2632494a102d007200106d6008914b1cb63994215821101f638540da843d0f325284733820504520834aec8e2d1cd2521c3528023116222cc45388cb27762cb4240931f1cc508160088e5b042206d421e87992942399c07d8e15005210ac9458e56836b08440088e5b0856452c2238e61036a395c11482052bb238b473492a90af222a435d935e836b004473081b51cce085435d82799cd2094e12c95cc842b06d473386330d8a03ec70a842b088e4c2445288a9115e232c2a0892d08e2177c731857908c24d0473442118022452c1088e571a92247410a80d7002e00bc0e98b170db618e4990801f042f5784044945c842b396c06b802f1cc2352448e86db28be078499083eb1c5a05840cf81de8423084493f80d68423396c72c842b1cce1ab40d2420d802210ac07d8e15040a35241f9891d1cce1a1445988cb041a)))) (q (q (ReplayFast.packedGroup 6 0x100486f419da4fe43dc0ce4253806a10042a2419d833a148c130892308ba14d412983988a6b14d470f44d588621352239cb1b1d91067687b84730a7e148c0ce8923078a4c4425744738a7e11cc0ce4545807e435a29fc523124614fc0ce826100e210ac72b8e63004a0fe412588a911962b849888e688a7f01c42a2419d8a46248c1308523033a14fc70a8e211c460fe499b8b1b042514fe0ce853f1c350676038819c84f34c2473a419d8a46248c1308e570a8a0984012819d01ae0fe41258e631152232c57082788a7f14fc29145458a4609842a2453f806a14fa2a2c0351cb614fe21c95888a7b02040ab453380e23872291d0f704c2020474d90f71c3a1396038801084c343dc13044df81e2100c1639245256600cc018822f09822d5226ad23d11da06ca257ce171c36388c7148465804a16fc21583f92a362b82211c243063a41621dfc6bf15a10e7e0398e2287331b149d4912723e109869148260870f1b142b0426181020e640ab4211a2561a3a0abce9b1c3a01cc73f40a78892113478f4081a4fe02041ed80a721ee08440ab86c51b5a08a414f82a504c209746b481eb845207aa108c0a7010243dc1ed86451ae6004403885591a7a1b1410841eb86da3032053c08107b60e1c0f580a707b609d40e88464870f02041ed801100e20e1c87b8558870f0f6c3228d7308ca029e04083db21ee029c0ab92130b561b1412c93a9231a439a163c40309262e0a053d0f701020f6c00880a700e21562053c0a701020f6c00880710c8a35cc22386330d8a43dc26283f71c360f6470b8d3d261215ec45288a91182232c2908e2928b61e3caec95cd2a4608b4060868d2ba21e743d88e23266e13dc2a9854f0426053429940a781020f6c00880710c8a35cc87b80a70ab10a9e932821283d743dc0abc5350ab1029e36284390c660964909928729420a842d581d9054e1fd43474081814e4ae405390f70c66020421e8b0f279650acaf087990286171c2e6920b2301037641a8062811704ac043c0f12789020605390f709be50ac2579603279607ac70f963d010e020471b4087814e43dc0f584df1d02544c1ed84af0916121c9548023115a2294479882f218622bc9fa8541029a177c0458eaf0d7a021c726956d2431021e1ed80a721ee07ac257848b27a212a409580dd1d520b1ca7983870026021c2af40dd8a82179c2f093d1017205346b18d670ade2cf42a6815709561dac3b780f10dbe070c44483810e7a1fb2045c0a703d643dc257839f0d861e3c1d495772a460374272812b0f5a022a0f5c0a7257207aa1d6d17b15c107ae3228d73088e12bc05390f70c660fdc0f5843d077e57843cc814329324f2cb0185af0b8e173434c842b241614f429f856b090256a20f5c0a70c8a35cc25790f709be4f2c0f58081858a04ec07285090a46518c057808124d60bc426b8395039907aeb019605098a0fdc22381eb00e6505421192a9025622a407888cb278a148426a41eb888e38c495485451152391c465812b0a420eb40f5455fab7e44da101c4870046080a257c5eb014f0c4405340f7a402552c07b822e814f0f6c1cc80a68917560474740e9827603a219ec169067910863709626865f2444044801e8323009c21340dd9c9a3a3c75383f52c4a441a053d0f701ba10e493280dd014e111ca1593cb07b60cbc70c83f70d7e10840c888c911d210b421c84030abe0f4c71184810ada13dc2578528832310b4496819108e1108619780dd078a11e2197c0dd014e50ac9e580731c62122c2af851500e650ac9e58421022e1dec21c80f10806123c1e9926b0b8a4c9c089832f242d10861fb8073088e0f6c2108e848917029c03980dd078a122a2afc403129510862b684f7087203c4201924525660f4c93582d100621204249864709822c8c27986bb0b32125a06ec0a7088e580c21583f30842039409d80dd2c0a157c70b92b51152232c29093c51c51157e1f9842b088e01cc73580250496229445488af119615040f585210bbe11849a184968a4315e435d84708843029c1f9842b01ba58142108e171c32108c95a86bf1152232c9d6855e88430fcc21580731cd638c42a280250496391c454812b11964eb40f5ce8515c203c49e2849681bb0fcc215843d22fa037470b8e23256a22a44658b5315c238a206ec14307e610ac0398e6b1d0a009412588a911962b8424b80f10b2a4f0a053c0a728564f2c319843901e2100c247959b07a617141869216814f1594a1593cb07b618ccb0196251d02387cb1e8e712b0216fc0129309114a20bc45793d109521084053827b01ba4fd2053c13b01ca087401285bf03ce07ac0e782b3046a029c040926b01ee50ca210c82f005201441db8e370a42090c9fa814d0e9a3934593807d063a4a2440f40dd829a558c21080dd074250ca2b2d17d028650ac9e580f10b2a41748e381cd22fe0e540c482eb045e494a14bc42d07e60a5a2afc92d1c45156670c8e1f0a8f01d4008442387e610acb1e8e111c26008c14b81df0752108a2a2c42b07e6441c0ef83a90af2125a29dd00f00de3f1229ccf6700de3d3229ac0571d010c4631991bd002a0c42299c4a901b908ee0a9823a86a704ac1a945318ade3aba278d13309e1034e2d580d28a4f0b1458f428f85d60b64019808d051d1496041801e8a4338dc75394511c9a2e740c9c4fb0325) (ReplayFast.packedGroup 6 0x1f0c32293d3296608fc62a40b18f8609d40e8808d010202c475d8e931cea3ac4012829282fb4a8ca599058816305f404087c304ea074404684c506a61e8435493d3016252cc6a684210b7e348a0becd59016302043e1827503a2023426283530f421aa40c58645074a4f4ca8f817d296634c462a8cb901e20c04af18add047e24fc43580b1099d0d4e74b8e79004a0b5e1fc83ad04950a4e1fc824b22f6470a0e0c45902aa4f5ca428062831b070c0c6834a82fb05f48a9951e831b0cac8bf417d9b5206340be41bba452137a0c6c4392a2905f60468081094a4f2c0f984d9037637441d0839512220b5c0e081bf037205f41a9950f0cd22e740c690e905264af21a9c081011a12940f984d90376374416b81bf02fa4f2c1d0839512220b94abb83530c721dec71890e905262542172c073095d0b5e04081f30b4214c42b985791d6106ee252808103761efc3dc82e505ae1bcca9e85ef045e3dba26cc08d094a020433487170bb2457c2d485a705b20b5c63544a581020e94334953d0f7206ec38b85da811b023404084d92a4e44441ba91ab067e47021dfccaf094a0efc3f487d71a610efe2528caf19721f3c65a41f3877e07ca270cca319ba1f4467044c5ac4a131474743b3887a1094282850328ba199a0bec17d16bd07ce35186bd209d07c635d8471118e22bc8ea8e88832f06c48d5410f8f7e1ee416b86e322bd02360468da909b24f2a046c6690b8e0234a4c8143021e579a046c081011a065c1499110832f02341d083950abd023626c86690b9a0204046874703e6088c1a6932b03764ba4270408d9b520ecc26c8081114619a42e685cf0b5e13cc17382d70362457c28b84e103764a8c3dc875f298e0d3437a8429025607c4046801f004e055cb0182831c62568c01183cd114a22a445788cb07c6065c1b98cb08a2f04ecac344f389e603bc2af44f38cd217348af949b002a44da270c283092d0ece33485c72a4602042f190a50ad10cbe04490c5065d0e1e20e9572836710c40d94373885a1482189c0571c3d091e22a8246862310d4270430d885a540a0f0c2bd03c1092e215824a817b1ce405e405780e6015a183c2bd25b50bee22f853e85e7190c186409588060252149c29305e50bae24e92f085bb572c59742d58a861bc2167c7311ba50ac61588b24855f1a7c4134211810251e20fec081258907ae3958afe833b00cc17d418980a20aba0bec73b1809029e053908308ae3c6a069c0c7031103162798901018a025a040c645010216cc43680d30f1e43dc0ce92b9010216cc0ab81fd08c205f432280810b6621b4069819d0c661b1464c93f7045207ac1a286910b5607d20fec0810b66055c0be8645010216cc43680d3033a08a4108834503f908460ce82290d8a05f432280810b6621b40698211270e0d140fa85ab0d1e35840f5425d81e20c4a11bc4612076163ca6a89292b7d05f687b819d257202042d9838702ad03865b982f50395034e2d9863301a6118407086c30f62299c33440e18c6608dc337819d046e528407080d304ba00bc96e82cf02fa0b741d9425d8b66148a11bc0e101a6067412e823705aa00bc96e817d0bf20eca16ac5b304ba08dc040844102ad09760ce80e101a616cc2ff87350f6e1ed4a2e825d238209740f8830705aa494a11bc6c50cd1038618882eb0d8a18cc07082368627163c81d81ca85d70384334423786260baa070c19d257216cc04080e10d8a43dc0ab40e1833a17342e380d308c216cc31993f714ce145c3da945d046e097407042378c66110411b40e181c20a9413b40e1a1ee02042d9819d01a6118431993f701c2055a1b7c0111fd10846172837306de08422afc911226d0cbe25c80cc84bb08ac0f7832f2b7d034e069855f033a02042d9942308820972301d3190e8a4fca300c0f109e514f674f8e9b1d3a13dc8b742eb8b6614f2020c2eb05b2088ca31804124a511f623e80ca8bff18cc209866514cd034e87b80d3033a16cc040825da572055a069c5b3033a18cc362929b2942548c334843d27ee173428b8a670f7a449c37a822901c2166c2ff82a503d6034c34841eb833a09740f540d38b8e16ac2f881f505d6010426084ef01a649d22ffd13316020d322edcb010bb5032e06584c08beb14d475745e3806a100488e4205840a178c2fa91231fe517f611d95e91dcd17ee2fd8f131fc6053c7d645fb84763b8c0a88eda8653117401a828d080200fca7642bf8f0a0ca41a640ef84560afc1d080ef0635168668885a11a2517e618795408bef117401f83e70079081610290911ff117d62bb856f1fe1178e2bf90070ae63fea2edd525054916de2b68ebc8b6b16d42b78579209516d68298573209100f601e934505e116ce87b92290abe55d413b45a18f8a34522cfd22904ed160e5b685831a2e1f9c65645838fc21f7c3ec8caa8ad31004a3e453597b2125a148c4a3015d0a3639c956485070a0c146828b04f63182141c28318260a04613428385220a0c60842778a6a035e06b807504ed1576a9c94bf0aba2e522b2c37f06f61a4a298cea70a623aa22b1c7b10b22206a252ccaf220634443e88ca8837732ec252910103761f6465e455fa9a20672102d09d0409156618e8b268a9f16fc26a4545823e135229fc03b21be132c1f7439982de1edc2b141a9885a06a20c1c4a90a9d019e0c1806684c3)) (q (ReplayFast.packedGroup 6 0x54a48d640958b4a1bec07885130656475ca94804d26ba00cca7c8603070e09ca022c0c12452461c20183d30832030407880950b92134c189804509da0a1c0ce80e1037a359488691f70db612e419282ec81c303c427a84ed01e230ac30d822b03de549406583a90dfa03841414095a30e100c06080f1062613b427a80950baa1be42d480ca8627166475740c1a1e60302172c5bb28590a260c08b7c81830a2406041bd9ad235940de827e85134f3418940c18626100c14482c705120304201821f05ca0d5e1ea835388260b9a172c4371d5a1acc2d7947b1d4e10d417285c905f735a428840c185f60c4a021d12b0182010a17dc40307a6104c14482e7ac325132172c27f0c5243344868e9b0bca2aa4a6e42c7ac324712154d32307ae104c91d919e850f006423e427f847a39c210fc21f04fe0a1c05a8e8500e2519c7ea428784fe43cc742427f843e09fc03982a928ce0a1a154c21f04fe3f6c03983c0844f00d426492d9044e4cfa14ec4c309922b52149d27521ea129a143ce930006388a13fc21f04fe01d4676427f8006087c13f80751fc509fe10f93cd0a8d09162c99292843f087c8798ea884830394284421f843e519c754421fa09641ac0018f2900de3fca102c23d188907ce3c281be83d710e4a8095bb1b9506ee2f581ba837f0b1c992848e837343cc082ce6700e2087a046ceb5023a395203bd0f700ee3aa40468077020a01d47424135887a1e64a4c957706c1023687b80771d5201dc0468104821f45ec91e4105806e01dc731408d80e203ec711407796ba01dc04680370f86166c09a8081037204143d08577021e1f0c04081f2820b15dc040908f1d5a13dc0408de91f02047c08284d4837315dc3e1903120de1aac1c287a106a504d601b87c30b3602342bb8077010204d40dc87a121ee3ab20dcc7c306a634541c0914f2966160c5db829c826b43dc09a419ba91a17f209ac0770d460b92046c03700ee2d743e1859b040a02047fb87a1011a05f468a408d81021a8c7fb407780ee01d409a87a1006e023403b86c10ae61f0c040819b27aa166a0cdc4410f86066a09ac03700ee04d40c1d575002104d604080731ddd023603b8037010201d43608011026a396c215808d1ccd04d613a80d680ef2d7403b40f79c3601c472d40778ae600dc3e180810b3604d403b81b901f603dc0c1816a81ef10ac04080f71fb106e62b987c301f639f481c84410f42066e3af8d1483071e84087cd1506a61efc1bf819b173501de2b987c3021e1e8403b4135806e0204354813501f605ae87b8e88826b1aa4087d0f72c59041e78b80711fcd03de008808d811a0fe4596408d88be00ec3d084490ae6231c0c18c7b1182090c2ef895b27d60fba03bcd151ba2453c0878582806f2d74046954d006e0a4c01b808d1b523ac47288e930af257245a08077020e03dc71d410783be40246b78e9e80ef2d0431c82151b5235c43228d73218a00bc5a08639042a549c0e99111041e0bd494e94f72a4501a620d9012806f2d7403b8069026a02349f68da91ad21f0c2988d650d561e840408639042a1efc62a8d15037e2d8c5ce816b168218e410a90c5074206e41788107253a00dc06695230986577a0dfc1bf02d70a2c65c407780d20eb403b40b995ae487203bcda91d0101a609a87a1011a1f0c04085730d5201dc03481eb0f7e4a8c3dc94b305ce0d5c0b586f50e92256c2608595017107ae1cf80688307117c01d86a90ae611543d088cf118e31ec48f88c10bbe48741f7840f030501a604687c301020c0403440b98f860d4c64a8c71173634041c182a9048a1cc405c882480d30a1c2158077026a1aa42b987a1011a020468a8069048243dc0f542418d521e84215845507e62cb4467891f2a6a1794876868104fe30220f5c6a90f4215cc68a80f115ba10ac0348ab7076a062c6ad8e9d2b02338429e94552436138c26b80d10c5e18c46988cf903d6211a034c4550076117c17d824100d2177c238824307e21a0449e83e91236053425488f70aa90a1e04687c301020c04143839fac1a04d2143c08d0f8602041808077026a1aa42b987a1011a34543d08275010236a41cf83b3168231541458287197230241d0822e87673a3494a9534873f117ca2c8b1b277a04445b1407780ee119404695c91b5239f2120cc7b0bbe0bea03bc135011a020435486450f42017c0c587c3005e01dc3df914f2a464d2a03bcc55048201dc41e886e86031efca5983c2826b04d40408da91d5904d60408da9026a119474b41359b5219146b98081026a10f43cc81431cf235e41cf41358102023418086c1076636a473c8eb5085636a48aa80f107e22cb446488a7255204d471f43b39b523a5a1d6c0fb01190e7e1d99180860302346d4808101f63a22058c8a70269023604680b1052736a475440b19b522d740468e1f05260e7c180808d01621f0c0408ea70a620eb49f68e4c875b092435587a10f8605540e09009004e38dc09d94c719022ec426690e8873f02c40468e8086030234172c0811d5904162d78104811b36a4058808d073e3a12046c7c30c8a35cc04682e506010d4e68a8dd119510c0618080b108ca39f2180c7c30c8a35cc0468e1701621f0c3228d73011a01cc7354293ac0602c66d480b1087a1e640a19577230102c60c58275016202047548ead0f421a8c03c883910d2) (q (ReplayFast.packedGroup 6 0x581a026c59901e219141c18167009a0ea43c7881d0e8a077c6df960303962d048c541df898a56047538e4d220e38da0b3c59901020ea4095878f10324a8c1a8415dab023ab474d8e1f1d4e38dc954928d290d05062f28b58809b1e3cafc4045809a011410f849702ba05047eb90f3209a01c41d54141828243cc8269055206e059c914904282cf15b40b38fa703be3dac09c808682cf04a4043415d808a013474341318262059a02ec15124f1013602e90f30099017610f8045092e013414e805d02ba0abc16f957500e215d478184012672164c0c08ed902a22e6c2368b8685bf4f547e9415d855e1124217801105be000c8179033076e051c7b1802f26723e8cac7862902b90b7e15780110aea01c478193390b26060476c81510d622e6a157d3d5209105768de903881e701c477e405d85be55d410f8045053a0b7c172856d09ee074424b80f300e23bf46c18b1b00ba3b240ca815c81e707446d78fcd1dc20ed4028805d1fb20fe4157405d806a100402480f308ba01ec16985f7272612dc1cb805c85cb13dc7e890310ae22c6c7b3811f0b72135216fc21f09ee013402282df0ada0b94001902f076e49fc81c948d1f46014c13182ae85cb0a7416f8011043e013402280711dfa3bfc24693372b8e3b2216fc29d009a011410f903100063f4478081530ae252347d2900915b10a76022849701b60132131c3f707f240ba06dc13f010d0136022821f0652013472c85751aa2074406b80031cfa4f3473f80d7005e100c95982e7238a012c067841301b60f541e9950709b62b3c14e8d0d07ba3402026c21f0652011424b82632556074473e80031c32014401a8d510752166420082e501b63a2431483872862013416f9352870f39f41da8e8307f2486a131c045092e098ca108e8284c70ca410f8045092e39fc2b6838704c639f21c3c0031c32014456f83831c61098e2cc84030d62098a1c1c0e502764f121c0c0e702760732194c0451d010b7e209841d06410a26add950081ab1cdc1f6404581aa4f5402241e3858a00bc0e986db003e518c6d14109ab7e0ca2056c41f25d501160f1810901aa011403a80ad037a3a6212dc0731dc5078e06a93d5008a3a3c084c10927aa0352084c1090006035c08480d50006508429a419ba2ba52fc16f81e30ac9042608480d500064f5413b4167a1fe4ca4ae08186821303540a08eaf037a0356022821f01aa042483f907320da15b412d844900ea01cc7f28e951e2a522c7d7802f1bee41b470392290b32419489b83f70d7e11c4464885102ce3dd493e9219029a0c7409290f104124b1c11741678b3203c409c91f924ba07340b392268213000c06a819b02120a0e03a8b288337000c06a8f2b021201bc7fa4109a8ce000ca0980d581aa0424022838100ea01cc00895751dc5042606a800302120e0403a963e8213035410f86b90ada0a0c001807500e6519c0088401163600d40248ec5019e121c1fc8acf19810356141804501aa0424a33819b1e1e00bc02c8055082604cc8da806703a6031a0cdc06f1fbd042680c823d0bae1acc2dd8c4481ab0a0c00180d51e4e01bca338ff081ab000c141821f07020a2406a819b0b7201bc49a92c700aa04241c140d58702000c141821f033601bc1b783f52b8e52347a685fd01a90a261c0821f00060a0c1c386b305110e1e001806f0a761704a4683838bfa0fac02a8f65028a3d321c0d46705050c4e9ee95ad09ce1064975419b8d663b9c2b8948d0336060476e811b20122ba40a28ece85133bd411e948d03360a22141c3130d720a0c022821f07023a647488d591d1a15b427b83b700ea580c008859907062a4418383f7055e3a5a1c1ce6d24fe007474b438186261ae410f8283076a000c03980a302ae035c9e585352c7a0fcc2b684f7125a23242cc88a71522539495482af1c2e0d86a0a84e71c4d0c4e1418045043e0c4c0018ea704ee0d8475384f71d36387c01480511d5e11142cc80f1091622f4756863f03a6443411c826b06560ea406981ca86c339c413f800304ee3abc2eb848b0d6616642e08cd11a123e743b3851b07521ffc6754313808a3a3a141c0450182000c2cf40c1aaea580a022c0c1008a151c7ed80c1050601140628546818343cc06042fba232541c8cf40c185060302172c035214e0b4c25b805c850743cc02282830a8e0a0c02293cd01ad0a0e0228e0505060b861e2807308f10a0e10f80451c0a4aac201856d0d72055c29a859904c70fdc665419f8aea067a115c92d23ce06a2022d0f3008907be01a847b08ee099400f41bd8b2e050c1d4804d258250c2022c0451d55032e2099322818b3814a0940c1a79a504a02ec78104c501163598044809b165c3c8805c808b03047ed80c12452100c06080f11c0a01141898b73009a03141ea84192af250d475781d305ba08e497582fb075207ec2d6868b067e460a062c0c101e201342e484031c0a01141898b731a9e144204ac4351d4d013620180950c820304078804506262dcc24980c50c02032c37d81d925da038402682e5006640ac2f988950c0503865aa90768197100c5b980cb009a249c28f40cb96aa08bc17081d7041256f490b40c5898e130401880c4812b100c32080450182499c82884371c0a0c4c20185a90926032c30086fb07a203c45b9809523c6119c44a80e127e61d1475740e18c8e) (ReplayFast.packedGroup 6 0x163c02880f1009a1f0c22280d11aca35a47478e9b08a6049c28081430242024413f81d30db604b485992050922554414782f5038904b60e981430b1e03c43cb812d23ee560c19d91c12076071a096c63f04324782048c0d11c6e034c74d8453009a01442228e8f024e050c35b858f01e21f0c09687672166126c24881cd0742457c048827c825b050c71b86b701e204f40e64127876a38dc35b8ea70ee2121c09393ad1c9a2e7427d92712b31049e7538e370b1e03c40938e4d173a13ec182412782ca04ac09e81c68243163c07881650d9d034602686b701a6163c2a180f10316023c09085151b9209fc5638c410b020342090c0d326de0134222858f00a2110c6b48e4d1d1e3a9c74d84fb076a1dc4229829d1d5a19741c0827f072a0ac412040d380be504c093812100be03c402686b7025a38dc7538595028641740e6917f06e2034c09e87672166126c248815f012335a46b291e1158e024460c833723ee0b2a0afc6b71619034e13f81d301a504b602686b7088a049c090812b025a1d9c71b8e8f1d4e3a6c01185950a0e417499e90b3029a1064240848b07962294417832b2a9e2352096c12b01e238dc6b28d691d4e1654283812d039a057c185813d008209fa09ecc53068a2b1c58680911831049e090804d0f863a9c078813c8243017ca09804d02421dc428a805f1c6e580c011848b1605048602681210d6e3aaa090c05f2826145402f80f1009a1f0c0908127022e0a44b018ea90a6209ec12082c5055e49ac057879b0b72135c3798bcf1a1109ee3b8827f1ce217047ce891307e212049364127aab61dc428a84c500a2017cb0181571c9a3aa48e5815511ce20bc8618ddf27ea491c756824304f60c748f986590b8239c2090c771011e145407887c3031603d4920812709460adc5b08adb01a2211c42d8120856f425c3cd41bd8bae09fc0de8c44855f023c078818b055e076c1628eab0ee22b6c64580d105f2211c43b82b6855f175c75587711a4206f62dc8e8e809b519c02641678b7218a4443404d855e013496e8535055e059c3228d73009a0ae402692dd2c064f2c0de8591055e059c04080f1124609ce0ab8e1900523a2421586451ae64a2c7359111032e554413982d924a506f602682af02ce19146b981bd0573100c21c83d50b8a2e0c2c880f116e6485c3d7877f102620643a2839d12224aca140ce270bca229445783e3004e44440cb804684170fcc491815682cf013496e941305fe059c02692dd055e38c49e584970b220294078892302ae0ae473e8403248a4acc1058031075e340c12e8281045d0ae696e8e19005211342c8802307e6509c45288af29b20f8c1f092511d110a063a2960916a9059e02692dd2826013496e93cb055e14d4039942b0d720c840788923080649149598e1d24d60b4401883f7075e340c651825d029a0a0411782b902cd0ca627d807d24fa4864296809b013e0e3417c888f10921d6a190c2af009a4b7429a81bd809a0abc19092dd037a5812190c2af009a4b7429a804d12460abc17f92dd00e6580ca0a815700464eb41d482971c250c2e1d0839505e10bf62c782fd226613aa17fc2af009a4b7417f8534855f519c02682af22fa01347578591055e35a46b2878f075220643d781bf009a3abc15784c50b224b74078892306160c5670f8e9b00523a3c0408ead1ad235949458e712222074c0cb95512b22494a185c9231d1e020496e815c85ff0ea42c8838085cb0ea42c882df82ca04ac0e442af85be0abc24b81bd20910abe16f82af009a248c96e8eab1c3e3a6c7538ead049210dc245955c85bf3abc157804d0b1e248c07892dd010e0b7c826904f207a3c0421a83b702764eb41d48f671f4a13ec0c4885927ce49f216fc2af009a163c49180f125ba4eb41d48eab1c3e3a6c7568e4d086a18a4014845304920edc15d883127ce018a157c04d08c2248c31f82af1d5d0ae63a28562855f1ec41d482af0d1a48e42d58ce6855f18fc2c7831508c2248c3d88db107521a345ca915d0ac617c40b487450df650ca14ec46105720d9c31f833d0b1e0c54078813b1b6a0a4418581d9046a50cc1d082c122ba0a741aa429185920a4214ec55b09a21e6a101c56d09ee0fcc101404d808a36a402641bb83d6119a0b3cc63099a2e2a086c56d2ac10136022804d1c0a17d4032c599037501360328497009a10048aa8bd91d5d01960328044812718e420080f1009e566c97540658b3202041d4878f103a20643a092a325a219a2026c093092e0114322804d1ae6020445186bf1d32560475e8ec31afa3a9421581a50bca39ec29a9155005e0c0489b820f21da088c694918b00ca2e9c265854d1a09024e2cc804d008a0204078818b07521e3c0b388192546024c14e9035207240cc352856d15aa344c6548c9505fe043214ec0f102ce0ea42cc8e8d1d2e3a4c74886bf0bca15b468691971719024e022804d0f1e16641d4808110324a8c0788167098a0a74131838306a204ac049429d8f1e16641d4808110324a8c078816707060d440959581053a38d474e8e9f1eb2392a14ec1cb029a1f0437985ed0d7e55ec2f28cb30516312a032c0650486465c6868ba70a961524340917325a9087e356842b1ada58140d281e11ce50136022804d1d5d077e0e29559039501360788081009a059e21e859906420ea40a185052702))))) (q (q (q (ReplayFast.packedGroup 6 0x34496e8003010200dcb0e802f098a08cc34c80f10b320e0c069820f226e086c8768223011a036495488ad114a22a441188af119624b474f8d710bca4b548c586230952340c39d83c703a613bc197829281b31f0c96e82330d32350471a8e3b231617942b684f7125a04940e581c51732233c46382431012045c48f88af0d02343c59180d925a902367518d791d7638fc8c5820324de0232069c0d302264aa445488cb125a39d40268e9e822738d40268e2e81a73aec73c892d004a45ec12540d1a1ba00dcb0280c7098a00dca0a8073003a1a641fc92a91152232c4968e2301a202043308e2701e2248c70e804d0502385a068c0b10d9a24ac70983a9295903262bc85b6818f04ec072801d278a02c201bd467006d0316024804f006608ba01bc01d006e1f0c058c6d301021b4201bc0371d1d02462f286230c424b548ea8705095a002c01686df03ca0ad44444037806e020407884c5003a08cc34c8091005e55d47578d691d5a3a6c2cc804d1ce2083c89b8223231640fa04ec6e10dde129ca0e4093a316242ca2281cb0b5e2024a9f4091806e03c4757859901220204049409181021314048404d87ea069201bc01d0d9a48a401b8eaf01e2007411985991ad2074c31f86db2372077c13382f4806f3abc262801d0d3216647558e9b09163a3c738827f0b7236847ce90e3043a079c3138767115a073c41183a90c4a1cec8c78234803b00dc04e801d010207aa01bc09d003a01344918036814b22bc0c894d8813b027470280a4813b007405280f10806027492240a5803a36a400e804d006e163c07880b125ba02940409603279609ca058c0c5014a3a0204ed59b01020272052c0a51c0a007405284391b5250ac9e5863903e619b2052c01d009a00dc8be801d009a00dc96e8081014a01cc06390f7098a580c0ab96051c4e082c06491c3282a232407280b0818f00746d480c681930fcca2a40c7814a01cc02686c1003a00dc96e8081098a580c0ab8e171c4e082c0d240a5803a013401b92dd014a43dca1593cb010244440e981970362526c2af40a5814a03166d4801c814b0074026803725ba0204262960302ae39c470f95e51d59027631c92ea81230c540ae401d803a3f6c04880c50039024600e8fdb003a10dc04e804d01221dc47414091803a3814914804d01220274063815701e20fdc92280a527964acc01895bf036a38c4019840324d6566c35a87c3061653e412e877b0b6a337c6658b3722a60d2427081fb0ba24e72063ce81013b0324026801d1c0a02743b882e0813b007407892b3006200cc0488e05009a1adc3e1809d1a9e031a064c04d012200743e18e05013a007407892b3006200cc702804d0d6e353c06387711d4d031e62993cb05160c2c65b409d962e0274370879a813b074c6a78b170f361b9c3728b30812300747ed801d086e0074955801d009a027435a80911d0639fc2bc8771014a354407892b3006600c418584032b3649147028641045e0fdc11c83091996337c1a0858f031903060aa927d11e206a204ece810123024400e8e05284a0074078823d2506027205cc44d0892388a04ec04d0d6e007404884031c0a0272056c44d1c3902760ab83f71855024600e84371d4e00740789283009a1adc13f801d086e1dc404a8e05012202742b5858f015a045c095955b0a56387c7268ea911ce01f443940ad8b1e007407892b30066100c9359245009a1f0c702813d038608bc184917f06564b0c1a781132872105c1e9409d803a03c49598033248a01343e18403045e43c418b8b55074202741df4091809a1f0c00e8e37080603c4250813b015202bc17e828709e10076a33801d02da007473e80911b3e00740568e19089a3544026842f014a0fe49148e7f005202e4a1380231c62444c741857909ce07c205cc01d015a024402686b51b3e38649148e7f07f203c42268d51085e029445288a9105e22bc46593d10a82521c596847106e612a42ef8e891d0a15ac741858b073214042308237029a494c1c793f5234e090c2e985a70d2102b600e8e7d003a39ac2e080250122367c70c844d009a1ad421785d707f2509c16b8cd1114a22a47428401105e22bc465858f1cfe0dcc2a094871d06177c744850108c218fc0b08b150421028e217844707e653eca724041a86646e200ec01d1d2a30cc00ec0410122013400e80f11ab21b043e180731c36127c01792dd060e55d40238e9721da0c0474685e52a610076048804100e6386c0178e6d237a030474b801d1d1901069148d9f012210bc0269581015a028c03993cb02ae111c2dc81d3008258143b883731192243c4539491247a0d82056c6c10b72175c03982051c2d0246a3380911d0101062ca814301e241740e680c7072a01041854091a8ce02440648e1e8123017ca0980911246014402f804d088a1adc0688d651ad23a3c75483b508ae034c2ca81430242393427f80ad0ece42cc24881271d5a092431480b8824f050c2ca8401124600d422e90a705a600fc0cd84bf061502b6491804d0d6e100401a80f1024e09fc49a81d30bc64b641f4807b0159049e7548e4d09fe38dc6b2865d027a3ab40e3845d214e18fc8bf85650ab9048620080f124d6525a069cea908ae3a3c1da8e370d6e111402887c30a623a9ca2b8771090e13dc72693730c4e512c0de40d19636024602f941301a6) (ReplayFast.packedGroup 6 0x3ec065801d002201d48798e88810b002c07d801d256200bc04290f72c3218e45a0821511850216065800b01f6007400880a500ea4ac4017803921e6586474381130d3e021400b858702961b342f981408227002c07d802f0806435a052c0cb001643cc07d801d2b2a0042005c00b014a3f6c75a80a50016044c0ac8fdb1c41056600e818f1fb635b40ac8fdb003a3acc0d28e730a16090c1fb955c834b3f6c759869f1ada00740c783a503ca5574a4385e50b76090c45a829b104609ba089c0a51fb6032c0058e9c814b002c87983d88017002c089801d1b5202943228d731af20566201930303cd044e052800b0372071a085c639250e123c0df825f04aa0562052c0cb0016042c0ef81f1003a19146b98439085a029431c949d02262ce40d240a58196002c08581df03e2029446341f1887207c49328ecc83e300746c286451ae6023c0f3c3a50806123c0df925b03ce097a0efc10b0016077c00e90f3087218e4af1949d089610b407785791afa097a0efc10b001643cc0658d6103bd079ea4f82be83bf0074af1825e838f43dc13b410b8196002c008807121ee0e9c09d8e1d0bca0fdc1db842d21ee558446488e90872042c20782a7078a047c1868b9124a9042e21690f72ac2233c48f88c91a7a112c3228d730cf60aec3ce8e13018306fc0fc87850215002e06080cb0016004400e8fdb1af2077a060c0c10196002c00881c7003a36340efc0f10806077c12f41c7803a43cc225842d1d4203bc0c7856d16723ae2060d0f30196002c00880c11c3a0edc34f8629003a063c06585e507ee100c92d8b3521da388c52e921a818343cc060414387e22cd2060c0c10196002c008802900a200740c7842d028615b42358091038e13ec45e41c796723942048c01d0117022c0484143889610b407740c1a1e6032c0058011003a11fc00880c1078a063c0e38d6103ca16ec0a141c78ada3a7c5c981c6828700441d28d5f1ab61a7c314844b04ea10b423888c9118e243c18890890cae3a943b3876d0126392c15d83bb07721b7c89c82cd148e28ec51f87fb0b2251ec5278e9f148619e40a141e587e248dc07881dfab3653d20e3cb351d3d071672593ad1d3d024e1d29584801710b4065818b0af6002c03a827700e2159c0498f071e123bfc31483b70226232415d81331db1002e0c581b921e6002c34f8cd2801743cc22582750af610b406580711a7634dc70e8cd30c5217941fb81131192233c46388cb121e247c45783111eda19eca6c92d506d2002c016929908ea093427c8871117e16c42d140cb87fe4a0c0de946b2b76032a0e1c5dd25c64a820dec03507fe497a0dad3cd21e6035a0d8c63f04da08442d591fc8153125405441a9aa8a14da0d2c56d0af23cda01dc5070075067673984871c5d066ea939111233a2b2c5a083752bf9065e2bf943c8323488c0e5418d887a061e364878d2a2905b6358877106e6103432b415f82524db2086c10d1d3d0576afe835482af01f40aa80fd203e4f5a0a1c82f089a13fc0aa929900c504d63648593026904f6951834c8187523ca4b82550185035639c80d482771a94713412d8d4a586a093d2a3298e1e3c1a841218f1e0482061c0c3030d04960cf8eb0808b1a6435a80448127113404941218d9249da089c3f72ac103be352868507ee4d92048c12b074a0cacac2834b0e421e6c321809081c3076411a40d987fa13f2063c2bb116103068798e6e80cf0474060403b88be00ec25f84bb00cd031601394d8812f074c6a78312810f01f401184fb0236135491e8f650332442a032c0eb2675010621893c726910076020801d0162001c2018065257e03ba032c041000e100c00e823301621b3406c86410f6216440788b730752019400a8033006222541788745102e021c1a0834680cb001c201801d046602c436680d90c8203c42c88bb300ca03845aa89030421019600380f10806007405882e5018e4b640ce84b504661b3406c86410b222dcc49183a91766025c00f822f04220764118830923750106020801d00ca02c2020c00708060074058859901e22dcc70286cd0082166407883a9010e072c062812b22fd03be2c8878f075208cc078840316e606fc3d788170e8a0312020c2330c7e443436d8b1703a61a1c133826b0082244423782f5065e48fa032c065000d03662c880f108062dcc110816f20764fcc3a280ee81a724d419892d881a3111c9fd4037889a018c4688470800f001c00e80b1006e036c73e4037806e034400e80b1000e036c1d48e8307f20e0c71894ad0116391a068c00728ce3a02049c44b1e1102469d992c2811b10244074007800e00de00e8143010e02c2003d467011a3a440689575011a034496e805f098a00dc00e869901621f0c93f90790d9a127c74b8e8d0ada13dc1db83f70bca558446488cf118e03c42cc885110c2247c41188af048e536496a8001000e4da40c2862f012638cc04883032a4d02467468e9725aa12ac2f28d531aae39b410e809105162d041d485f3194d024e74b8e8d0bca356434c808f2402078410d90ed1cda06dc3118ad30b7a2eea046c0d12aea034c00e80b101a2000c040808d005e1314119869901e216646b68e9d1c723ad4ac08023009a1794739820f226e086c111809281a703440018081006e0234aa583f11d3a087c75a408d81a255d4ac0801d0162)) (q (ReplayFast.packedGroup 6 0x3c4001805d1b3e5254035808b017210bc03090e3114a22a486188cb165a24b475b91ed249e045c0a68383012238e49d78e4e80c310bc7398e1709ee24b40288167119239e442888a7079a0f2412c8005090206749208e4502aa1e240309306811702e41da842f1c4639d4758805107f2438c03888ad114a22a47318915119611c458980c91d760ec4363856080d71ac402e8d9f015a01ac02e94950016175c6cf8003017246a41fc83b5085e06e401290e305ae22b445288a917c2245446585932b4200442008cd10d8e041431494912abe1d9c1f58137276e4cf2035c05d1b3e000c7118e8500e246a4731405d80ba019caba8275003a01aa033c275003a151a02ec0030016019c04593d503fe007402290351f9a40cc04c84f70016375c00e8fcd03a210bc13195a100e2232477e8851077a078c7d1805d1ec50266aba80f281174f5400585d7085e519c0458045206a3f34805903300e216ec27b8efd2aea40bc131892d24fe23243669039153e040a045d3d528ce002c2eb842f01f6026406680a30ada5234ae38059030217ec209808b006a10049c983e916f22e5c4d589a90952192c9ac8f0a8117002c10386b10bae10bc00880711e1a3bcc7658edb076e0fdc5bd80e32b1d019e0e8800b1cfa0394001800b1d263a4407d8e1b0d6203dc083808b00cd041e1d2800300163a4c2b680fb1c3611246ac842f07022c6c74680ef1d2e03a60ef921303ae03a2033c00b1c9205540788e910ada1124719811124fa019c6f5807d10aa1dc42549257119a3a64240892d0b320fc427640e581f646a407b40e38c9a08aa066c00b1fc601c478940a38016041c7884099801611242268f1280d701d4071400380d6007404c80a30006248c00880cd00ea002c13180ad01a3034400e80110af610bc35884711192229c95495c7034d038e005825a819b0074008807500e23c0a056c01d04ed028e005806b003a026405180ad12460044066807504c5033600e8923002201d4358801d074e0044217800b205e0edc223847100e2231ca468efd1f4606c40bd9038815b00740058fe100ea40ca051c06b003a0392035c0ad03fe033405685b9124601aca338011074e038c1fc807121c622a446588ad122a03ec21786b102da55840518f2507263c8a071c5b900165234ae3807101c60ce40adc487010d038e03883a280d7248c06685b901f609d404c842f07f2038c0388ef71b16362478e90e30d62111c45680a3123e208c2bf8f3307263cc431485e500d64a2a01bc579006d041e0388fe0819b02b407d842f00160334a3386b1124600441d3815b00e23c341db83f708e2523446488c71db623a40bd84b3020e0e4c78c4197ab4a207a0adc00b088e113478640cd801602b407d80991e2201c4a338fe0815b03ec04c815b019a0f644918011074e02b4038853307e6065c70b8229085e1ac423888c9114e4aa4ad68212832f1ac405140cd84ea074404c800b074a03c42c7838123f602740b78169127e03348b19253002a526a066c27503a2002c07880990b1e0e941c0809d23f605bc0b4893f166a0fc416f815b029a248c0c5854301c603341d283b501f655ec0d290e3115a229414d891f02f6090c33e81c4815b111c056415b81f603dc0ad8923019b09d40e880cc82b702640058e911d2e248c1d280fb0016386c028827503a210bc74694eb166a163c1f882df117a13ec72440998132056c21f82a282b7056c9ea819729a202620cbc099036a248c0f780fb0022075400880fb0a66111c1f994e51152232c0f2842f032d07961c98be081334f5404c41a79e8e01c47644099836a02640d3415b836a056c0da80e4834f03940adc00304ed03960058e5b0016035c03a815a81334f540da8105013203ec3308923036a03ec13a801101ca14cc1f9869f0c52076c21785b90bca444c1098023284e242c45688a9122a247c41188cb292219f433d861f08e208043e48703126d02660da8105036a248c07d80f707f2525434f8515085e00440ea8533004a079495a8d450bca4a2c48581a7035615fc455800903ba2f844218099048a084a083c00b020d07be07d80f7801603da09cc31b24a503960058d1e81c700440e880e30016033400340e380224b740058007085e038c072910f03ce04e42c795ec83cf07bc73940e38016004496e8007085e079c071946703df3a4475a8e212bca3a72071c00b203640b420a902101c63d7a0f3c1b500210796330842f0016028c23c80ef1d2d06d600591a9000d06960058e6d1cf2385c7378e2f01c7008ca13928d0d09002e071801d036a002a05fc9232c55002e87980e3003a004403a81a501c6007448e800b1c32100c16340bd88ba467c2f4803507fe0354853843b215e43442e880bd03de02fc95b8226834b01c4071801d036a0042071c0e3001601ec25f8035080603540c781f12466038e879818f01f6002c0f280e3034a34f40f381f183be24fa0f3c0fb21e634f40c795d5111906960d284e483cb100c0a0800a819b096431f8461283203320efc3252751033623083a50c7e096490993a90536006400a85ab03ae0c9449f8697218a05a40668557039506e670b80711cad069600580f102b3100c0a0d59b2425002e21b800a822700740e3408d8052112c2f2808d01dd032e31c81fc814b0a24991408586f206fa005c0850016) (q (ReplayFast.packedGroup 6 0x57647144001800201d401980fb003a000c21e80110c72100422f8161007650fa000c00321ee00cc07d801d000619146b980011cfe100402e4001806603ec00583f9085601ac46488a7118e22bca6c8001079a16bc065800280d71a9407d801d1cb23544001843d0c8a35ccab095a10afe3a141af8496806700cc13a93d5015900f600e80d68067018400580070006020470c813b00660fe4001843d0856112c00381871c5215fc23888c9118e229c45793091c2e08a490a85af079a000401194d91c22446470e4033800e385400391a91c31002e01e80fb006601d401e80fb0006002c87b8e7c807b001c001800b21ee386a019c01d0006002c87b8e5a800f01cc00190f7007a017c00180811d1258b4005803d0006020474b83f9000e08a46bc844d0c8a35cc01b925b01e246a489b8ec31d6a004c019803121f215e435d829b00d238fc12a8098807b01c402f800321ee02b4003800321ee19146b982291632004489b803701e200540fa803d00d60b0c04690f924a6095414d408d885a11346b08d7d0af203ba035c007000643dc58c8229006e503c1f8800b226e00f4035851501e219146b9808d0ad6032404e90f90db6028c929408d885a1a94226806901de38d2035c6a5000e000c00595131d1a3a642bc808c807b000c00390f704522c6489b86a5281e0fc4013844d0c8a35cc8d48d6d2a263a7487c808d290e15ac8fd88b7029a037201bc6c926d5001e0388006803702fc0924007806e001c00190f7000602043528e66800f1a64001808121ee00f4096800b000e16641d891ed000602041508255254e006c090878f027900f600190f70d3202043528d792c36000c00580070c8a35cc06f403780c201ac01b803d00be035a035c037007a000c00590f71cae396c731806b1cc2021e21583f9010d01ae00190f71cc6000c21e800b21ee396c215802505ae061c5f0403d8016001c03580f10802496cacd803c811739cc71783f90ada01a201ec225045a00d420080d5000619146b980810c724af414a8255007a24fc94f84bf0386562a035c00b000643dc0da84c5010201ac74b8e791d6a3aec0918087ac6624b2035c00b000643dc0da84c5010e5604035808b1d3a4c248bd810c8117002c00190f7098a5792035c00b098a11347378e7300d639d2043c00b098a11347468e911d2601ae2b680ee806f248c01b4061a1ee000a01bc0110006002c00390f700be19146b9808101e22cd42c783f1074a46a4af782df0146072c262809d029a05a449f95d90536090c01b957b03ce018471a94551d49018600584c500524a2c0308e2e806f002c262805f29d63a4401b8e9880c310ac02f80030102002ca4384bd03cd000e00180611b3e01ac13a801d050501ae0308d9f000601ac04580611b3e02d4001809100c2367c00180b5010e389458c8f2107e6111c03593d51e5e15ec6c682291ae6002c0ca806906321a6410640b580e201aa045c0711e0d021e03580611b3e000c00580711c4a022c048948d090e3b7c779808681233894ae38ed2811738949ea8f2e80d7022c04880b528ce01aa05ac22900c2000c6b98d751cca142c1d285171c7a008c58c91a91d4244dc7598297002600540188e5329f2526c17640a38b1e4f0204cc2f101da0b0c26e81388123022c0308d9f000602449ea948d2b8e519c7fe805507d63d4c7768011022e01f4243892324ae400a048c0611b3e10ac0018e651c4a39dc8d4844d1d660fe498488a911960dcc760924f23da0e0c0a6812b1c7a55ac729408b800600747eb4069885611a2030c00300163a54005800300c209d400e948880c3002c0019477063d017622f82e6808b1b1c1cd87b31035000e001805d1b3e018403480450116024421783f900e2568446488a7284e008c04c83f900ea3c0c23980d0813310bc1fc95a11192229ca13802300e201d40a38ec88123000c02e8061011601a40228d9f003a0fe404893d51dd224b446488a72552571c76240918b720fe49ea801d002201ccb1f8b1b125a043c7a3408b9b3e01a40458071001601d405a408b803a33b2034c1ff00d101ae58c801080d3519c6cf800b0bae01a404593d52b8e11241fc86b100d615b40488f4500e23b1a045c5b907f21ac42178023284e22a446595a1125a00449ea8ee9291a100411d8181171101ae22483f90d623d7c7a78575012101a61fc946704ea367c21793d5291a571c045805500d64aa424381170046229445590c310864394034809907f21ac42a7840b012102662bd832907d501a603480711f91022e79680711ff501ae76880711ea1018602e8d9f00d601746cf81d1015a1ac404580e3000601746cf80610452028c05c83f9019a56b404c40e38116000c02e8d9f00c2028c0669113042503362dc83f9085e008c1e688a91632232cad080108147388c0388e6281171ac48d4808b00c203c48b18013281e0fc402e8d9f000602e405185090131028e2dc80f122c600cc00a940f07e210bc01183cd1152142c1d2949b119611c4496856b1ada0bd48fd40999c72384427b805102ce534471f408b80c203c48b18031002a503c1f8922900ba367c0018e231ae23a7c285949b04865744aae8eba80c301746cf806100d709d4056406180ba367c05686b100d60174a4a8d9f000602e40458061033e06e41fc8091885e4102030c05d07f2) (ReplayFast.packedGroup 6 0x3ac58d845709fe0234ac085b904ce20c445888f5120e4fd49e88541048612a42ef80730d1e1a6436381e70aee154c009821b04520a642eb86250fa22e12009c0eb008e004c97a407388ae1e746e3856b0aee06ac0d784ef03ce1fe4562404181020102036c5d715cd01ae11b8e0e80830254020806b003a01b2035c06100d6519c09c406b825605a41db802927aa059c08f863f29a209640438021291a064c068404180820074135806b04de00741118433003a008c05b807500e603542e08487247a229445590c310864394a4683eb046e35aa03ac0b7291a034c0378075013a03be2e0815a81a701bc0cd40b7816e007406a85b903a902de037819b06d6042404e40ad80a213ec0a78d3e80d74f541354041812a077ca6880d3008206c40c381c50b7e5234a33825280830ed40288433015a03bc048810d00d600a42e0802507ea4c2445688a51156245445790e500b2484c02a854127a2104c0e785ab022e178440f81f7016e04143b8824b05ee103c31682cf008102b62eb82730b725234a33805500b2045c20b8197015a0dbc0ad80a2815b48f445288af07ea4f4425495cf015a096c9d44197804610cc1da805100e2022c05a802907ea4c2403e8197114909ce2dc843300a2017ca469467030200ac02a8b7b022e09cc91e8f6524e2229405c94dd014509ce06a80710116060c05a83f5159a4c22069c20501a6041a129c0c902b606d2056d23d11564394243815b0a5e02b20efc1df27aa08120efc1df27aa041a0efc09529a24f54069c02308660ed40288069011a00a495a88a50c7e09649099451039e51cc0f7409581a6077c129402b80560252135c01d0499077e1ed821f080200fc22e8035051a484c0ef8342821316e40ad40d388ba00d414683db043e01ec25f80d3021101b6036813881a718fc13580d3234509be0da806f034d09b62dc85bb010d096e2ac83ea84971dc4357865683ab52341f5863f03aa36e427391f70ab203ca0b0c50702c107662408dca8107020c09793b905c60cac12594d70dda07648eb837b04b5099e10288a721c6098eae9806884bf0a7c1b682a484bb13ec0f7425b92221492126c05f04ed092e041812f06560b8c86982ef05d257da123c11b03dd090628a8001040900ae0a7802a82e310d486640c3818605c211dd0c328d205b211bc11d0651025e0ff8096846b13ec9074017857a005a0f1c2bd03c502f66c080bc83af075c971423388620e2a118c4390a390136353804c831310d40c4422ba8a210941ad422790360e4440e420188624a2a0b6c82f218604c6031842301fd025611d816c80db01bc0cf402b82a602e2003c5070261000e2df80250bca114431484330d36000c003867d2516242c33d887106d20804015806c8003000404a42258002556a111c0010a7108860008b9c843f00044a4421980021612109c001213108460008da6841f00046b2420d8002358a105c0011d59081e0008d66840b000475542038002380a0fec0011c0107ee0008ff683e7000470541f18002397a0f7c0011c99079e0008eae83cb000470641d5800236ea0e5c0011b0d01e60008078838b000481341b9800242120dbc001212506d60008ff4836300047bf41a7800241320d2c00107f5067e0009030833b0004827419b800241220cac0011d4d061e000908c83070004845417b80023aa20b6c0011fe505ae000906c82d300048314167800241a209dc00120d504e60008fde825b0004787412b80023dc2092c0011bdd048e0008df0822300047be410f80023e02086c0011ef5041e0008e36820b00047c140f780023672079c0011e9903be0008d9a81db00047b340e5800241ba071c0012129037e000908e81bb000484d40d780023f4206ac0011fe103460008faa819b00047a040cb80023b72064c0011f7103160008fba817f00047d040b980023eda05ac0011f6902b60008fbc814700047d9409d80023e9204cc001210d02460008f78811b000474d408b80024202043c001203101d6000900e80e700047e240718002408a035c0011eb901a60008e7080cf0004814406180023a3a02ec0011d0100f60008d6880770004767403380023b9a016c0011de9009e0008f268037000470f401180023caa005c001003a397a003c0030cfa114434d85e50c5219ec1b48433251600a4016824c800716e421989188003001c000807501f600740c14001800e03ec0008003010205aa003c001000e000c04090f71c4d000603080270002002c2008ddb287e437c25f800301024444875819a8017019c008400180160fe4013802f002209d400e86ad000210ac22580030102019c491840108be006ca1f947f08e212a446488c7114e230498482791cae022c2a885251c89009e00882750079004600190f70002002c215844b0006004407d801d1d06354472c83f90d4a06542bd8e3108e22324453930903c239aa008c0010016112c00380030102388470c813b07f2004411480271246178c88c801b00d23842013c0110016001c1fc8003010204ec0008e210856112c70e80271c2a0e9c0ca84711c22231c07588af018a458a013c0071c3a000c008822900160fe40008e21089644dc01b80271c5253649b183728023002c00383f90006020409d80011c4210ac2258e17010e16fc9848e23115a22a44918823119638740db83730436)))) (q (q (ReplayFast.packedGroup 6 0x82c06e800100da043c03e811d0146038c49288551066055422b820b086a001c1218063001a405c3248100800f0004070809900da043c03e811d0146038c492885908ae082c03381e503e6014406d8047000e10ec1fe80d920b5038600080a301c6055422b806d021e01f408e806704160edc860824321ee084c21a901701b7189c88640a3800201b4087806709f6082c082804103f610d40a7927910aa20cc4918099076e114c9fa9249015901b6000806703ca082c02f809680cf000410580db01c2000406d820b2b3a000403380f7042617041e280db0146038c0aa80f50416017c0fd81810236051403640f78002036c6f4820a81b70004033810f023a01f407b80e3124a214c45480db01ca16fc91e40db8002082c06d80dda1ee084a06dc001021e01f408e806701ee038c49290c311ce082c17b80dd086a47bc240928f01b607ea07bc001021e13ec1058105008207ec0a7927910a622a407b8101a1e6001a07bc5c1247903869aa80068147571c0324095a3c2038437f40419246025403281b9014607fc04a804104dd028e04a81c5012a019405190f302d5028e04a8029000208041094095a1ee0192041c095014501d609c83eb076a10c415d40658082017c107803d00ea018413b8065040a06fc2018b832522020a032c05f008209dc491808d076e01d403081f100ca00041058459007a083c21a8629015a07bc28680f7020208ac19582552b2e24fa080c403111a554c193811481ef05e40b9893f111901d603a88b10002082c4918b51011901d60328023090e10c445383cb12465602032c0650082041c03a82052a0a018401e80010416017c13b892301d61b240468029040201a4114825f22c5019608380f700ca01d4102950500c20004105892301d602342938029040201a2032c481008207c40f3857d0a2a010403a82052a0a13140308001041607c4491808d0052019407ec02908b207bc12384fb029e09c40b688e680cb248c046806501f34a2c03440f780b6010403a82052a0a01846d58001041607c4014803d041e08045a880691162549ca2e8851063a0cd49fe81ee80eb0004105851500a2191421a862901ee01842508923011a179434d80f90b1a079c3658771230e16bca3d824b1a4e243403a825d1bbd03e625091870002082c04685e500520edc2508629086a116402885af28f603ac20184ed09520f94458890f020652440d0851919d103de000820b1246031e046845900a25604063405b92460232020c05b0082000410580f703de4dbc083845b011a0116014804481ef000402d820b008210c400e8923011a5604014806b2516098c08340f1820203f4121926281d30c7407c933480b7007407b80e903a200042c780f1042204fc1d2805b039204940e640f781d207442c78109027e0e94ae3805b0392073407b8125883205bc0eb90c4821301042c784870046047403e813f074a07240e6814d019e20fa082c04101d207442c78001033a5674087814301e208cc06240f182ca04a40828b711b1e4cacb1c40e984ea0072035d2a91156439442188a52186008c243843100d5031e5a881e911610106020858f01d210a40308125000e110422c816b0c52007491480f1166a05a49ba83f1076e00a48ea80c701a104161d8815e81d3016403040d3a4ca104c25082fb230d02f66e495ad04124bf205bc4f72a1902ae3cc82ea814f15dc34a4095924602e2041c2f32bc6075c00a88c2800f001c072407b8c7210e416e83d280e7095411390c50e8a0642022d51d07ea12f2021c11f0105010600e818f16710006000800701e2056400e403f88fe0072018c2751122491491291fa8003001c879824d000201cc0f8400180e651c40f7803d007e001c13a88910002118449184030082041c2508dab01d6218c8c3926b009e00c402180ab045a4bfc16495d10f6e18ea020c14f0102081493e90c311ce0e4c25981e6807f001c21b8013a1e60652000c007000212848f78001000e017c0758403028209da000c0130102001c1698001087602f49d3400180f612fc254845d000e467c1ed821f05a600d41fe803f07ce0104040805f020e07c40bd8205032a047c22b815309ee00042ce88f511d205fc94781e7090209dc58c939311860aa40224013800e43cc009408382360332039d0f3000d004e0098041010219cc02f810703e202340bd8205040e08340ca83b70002047c2b8824d28e2052c0f7818100fa379470480ad15ca430498a84ab0ea60da4315859b091224143e19346808310dc003401380be114c0534007800e007402080072b3a010400383a5007a09d40e880e90701001e003801300c1001e0408013049a0104ae38007008201cc0419417040a07c40ca81ef124616e40a7808d2b02114c0148267106222c403185410486177c1bb81e70966239c47590c311520e24a2740838082484c00c92f480e7001c02092f700e501d638e82b680e7110c1564047876a10c492540078102001a012c0eb025e0a440414007800e004eae38040800f001c020867300be05ec10281f1040e08340ca845702a615c427b827700ae2c6c046958104ce20c445888f527ea15049e885530486177c2f085e709561e741b4868f0d8e079c3b8879f049e53444388069117e00942428a68800f010424e805f000e00ac0c0814702f6081413b81f103de) (ReplayFast.packedGroup 6 0x1c22c803f11f602dc0f383b10d92005442a883300c6090c150401582f60554014803f116e03fc18e863904722d4400a842700c101061219058807f116441a8859026100de01a8031001200ac04683b700ca05ec006815509ee001c22c8051040a0904081818911ea216405b927d03ce041c1d88599070100d60188009005602341db806502f600340aa84f7000e116402f81f10ae2046c01b810700fa49f40ab90c110b2079c01a81890d92081201bc0090a2a00dc1209505098900de006800903e2046c018802b011a00a41db806502f613dc003845900a200dc0309505040a18a4081818904ae20c442c944f2ba6100c32080e8806f00240158007006e031c10240378012001c015808d00ca05ec006815509ee07c408d8571006209d401483b701ea116428a80510c8a03f431c8483090a08ec473852b006e1044462825710aa20d4074944e806f017c07a818102f6055410682070c6218bc45f886b128e08fc3ba8b790f86166a018c00904d500ae003800900560814314824100ca05ec006815501ea116428a805f1636041c1109017006206040a5897c80630024003806502f600340aa8b1b020e116401582050c52090407a85150442405c1da8030806b03d428a818b0ae206040a58e090cee2ba2015c009000e01940bd800d02aa2c6c083927d04d6116442888f5016e079c27b8001004a07c42b8803e804b0ec401b945b02421e3ca4f813c801701bc005400d8012019401e820f0002145402f81ef001a081401284c5037607e2012c009001a0814032817b005607c42b8815303de13dc0038459008220c441988e911ee16742548025006a10041328525020e047ca41852903b20182012c00900ca05ec0208831005607c4474800d040a07bc01e820f0002017c23381f900490106004802b03e201940bd800700de017400682050ae2054c0f784f7007a083c000805f007e0234233802927ea07e41218061222203e201fcb1b163207ac083806900c2047c2a7400d801201940bd802b03e215c40a984f7000e116402884350c52010401f89171236248445d88f7106a00342a94041801200ac0f8806502f6001c3148051086a010498988e709ee062441a804300c2520c0838b1b018d010e004802b03e201940bd857102a607bc27b840306b2041c08f852909020f4c2098419272602341ae93f48083002400083b5076e018404680a508264e4a01fc00900ca05ec003802b03e200fc3d184350ae20834103800100820ed41db83bb07720034030808d1062100c06988e914ae041c0d2811f11724c743b9882c8083002401581f100ca05ec003862900a210d498988e703de017c020802580c2520c01281068083002401581f100ca05ec003862900a210d498988e70ae207bc27b800108060d64083811f0a5212048c383d308261064a35808d06ba19f2006c17b02a6116400083b5076e0034030808d00c6100c01a86790092012c5469507037900fe0038629086a0024032817b0ae2054c27b803d041e11640288553128623d402e8103117602344d58a99006a10041bf93b0805700240f7802b00d2001c004945f040a18a4120806502f6014401f8061076a031c2dc9313114a48f49158106805700240f780070056090c124800900ba0024032817b000e01442588205048218a4020890d262653741da808d00634aac030402b801207bc0c5806502f600f410780070002017c01586270c5218c4102801d04ea010c0be81e70f4200c402280610b7e024c3318c7918920a545fd81dd191201e419f8837192e222c191404583b600f4107810a806301dc21c95150cd6172c11881c308ce0ff416a402b8012062c032802b0062002c021c6390b3200f4107800107621b240eb80730d9250ba018c02b000e0024102801d076209042cc806502f600f40288041121a4c4c1da803100c101062dd94910ece024a015c00900ca05ec003845903ce1e84015820504821a743b8867f122e243c2dd94e0805700240f380070d460024032817b03ce001c3d084590cfe246c47b80b7029a1d32004d4670086002487981388013001c0048043008218a421a802b291a0fac27d845900a20ed444288a50b7248f2021d48d005600242a1800708b243cc02084350c52010c0568083008a0342021c3b5076e248c0b4402b8012150ca4695c7000e116402880f3019a01b427d84350c5243cc491812b01220ed40148103082220c442a805927fa019ca274009a91a571c01580f300860334088800708b2014487b90f3036204ac21a8629076a011c12b883510b2513c004805900cf1064074402ba91a00ac112806707d649f442c800721ee43cc0da80750271019ea46802b044a001c03380b924fa216487b90f3036e04ec03ac3b50311019ea4695c70086017c0c0802b044a019c003845921e6016421490f70ae207fc03a90090a8a03242e080be80eb03440b58629202e09b42eb89ae80cf571c033406d80820442033c06700da01bc00e90f7036901b600e806700de06b40038629086a019c22c805101ea13ec03780f3023a01f4879813900ea0ed40118487122e10444a1884310aa439404d809f24fa24940d9852d01660be43e4821880cf001c0768055026604fc04e80d709f601f4a27885900ce069c0c483b521e6067a033c05f038d001e0008007018a523410540078002)) (q (ReplayFast.packedGroup 6 0x14c0058069040e08340048481251e4c5447388eb000a003c03e807f2186230491888a9030a041caab8dc70c5e12842878001111e0f3c2e188be801b100c173400b800e00f400b80070036082c00980011b3e002c202800d2c49002e003818b002600046cf81ef007a0af40048481002a000c88984910936332421e8107001618d42d7807d00460d8c1e7817b02ea229200ac1ef0036082c0048481000e091c27d80150802248ca1f817b0952115494781510ae24cc200ac007002600046cf803d03c2004c00081ef020e5604035401383de001c07d82bd001212040c58437080612842f58003020e090403e931502f6118c17340018002021c01280608003000403081db0051000693f8001025900260098007001202046cf802700c10026004802b004e004c0038061007a082c00a81070292078c2628069003e00b6200804d0119007e003802f22d900560038d9f0c7208545a0803d01f600740f8820f005e023c00a80690032000c0a5931902ee05ec42793368033001c6cf8b41041603ec00e81f103460d945ae95f502f607bc34c85af265a215c41192a1043a09840469581107500565a08639005e074c00a86db162e007c10b94928013009c009800701f600740178019041e01840f8803d020e367c5a0802d0062002403481d30db6005c58b95272222007c17a9493017607bc18e808915c62b0ca2e81992bea08d40014031800e009c00980611b3e041c07d801d03e2047c00584e9032900b60038027002601846cf8019020e03ec243819516ba113c058400983b6001c013801300c2367c31c8215168203ec0158b07001200b459592e5043a2bd2016c00701f60a141178af480132c1c0038027002601846cf803d01f600740f882db005a2cac00482850f1e057457a402d85b6415c18792d316410066013801300c24bcc00c8007005e0aacae080271b3e03ac057803d0c720b045f8402b804e001c07d805c804f001cad780130036009c014c02921ee05aa014c00701f655d400e80390d4219140b480e50bae1b3413685f329cd009e0098025800e56bc0918944803749fc0034015a896052a009c007256203ec00e91ef08060d4c1e94011823e041a005c1f103de0464083400980ba0e140f34007800e007413b8001000e007401981cb25f6002c008800927aa009ca4680cb162e025c01d815b025a55c48f7400980020022008c00103da04b40058007003a00ccae393d50076004c013400b8002002c00885af0b7207b409640138002056ca4680ca8017044c003c001003600040038009805a43dc00880092b8e43cc9ea948d007604b401380ef0195001e000822921e64f5402a812d004e045c00383f1286a433c02785af03ea033cae382b3014200ea003c00100aa045c9ea802721e604b400495c7026600ec00380cb2552008c0ad88ab0b5e5422004c0010066519c00d4007800200ec243812c8007000c0c390f70329000e0008645004e367c00981668003000c0008275000e007403780d480074f540058001804a01740148001002a000c21b80608007002421983c5011a000c0bd80310c8a5604945955d00d2090c11495aa8053000c01540018002082c012d3d5002b000400380df002a001c0ca40158006001c0cd818321e6248c02c8167011610a401481ff251601c2001c015006a4d54012801500120004003803701be080c0fe816703362c6c04583f50006574c0384037802a051c01ac01508ae0024000800700a2082c0ca862925ee443c21b81ef03e2018422284ff076a22ec47a8b3b048a079a012c025001709d4005402580de09d400e8015000e051c06a4015800e00dc00a816721e6009200ac0090002001c01b80df0c5200d406a8025002a115c1da84332b1e523405a4037a7aa009201ad467004b0094003819523520072012c0090002082c3148007032a005422b81f1004a07bc21b8061088a0ed4ac74025800e065402b805d0a86017c0614015820e4f54003810c8013002400a8205004a017c13b8025003900c6014805a804b001c0ca8025235207c2012c0010416017c0c58025011a00c40f7814f006a079c31c81d7006e05ec0c0817d0f4217cc2f28baa806f001c0ca85890c7200c40f7814f004a023401483b70002082c22c843d0f3202ac5da931f020e045c24c802100fa01840788407251500d6003818d032900c60128007032a10f401e820f0002017c3cc91c7026e13a42c482510936119c31a8160804b076c0038195007a083c09a81e7004a07bc0188b1b020d00c6000820b08b2029c015c92302f5009601e820f000e06540b191c709d253fc24c849b098618d4af085d90b4a562a00ad0f7004900260048015040a009600393d5030d005687b8007032a00041058459001b4444a93837503a610f401e820f0f32517c05e82f3001a07bc083915b002a009498f856b0b2607c40bd869503cd00962ca8332802b456c1ef915b28ba06a2006c6f90dca171c6644009838a43dc03440078a2a00040038459001201940bd84f7001a03d40aa802b011a00a40188035006e0054110803f11f602dc01281e6802b00dc01a8031001200ac0468029001a01940bd803d041e001c00080e7002a045c1d28291024e04840f3856f0382090c020832d257a025400c80a8802b00dc01a8031001200ac046802900ca05ec006815509ee) (q (ReplayFast.packedGroup 3 0x4250801b086e000c0088403041e001c07d805d041612041028241047a4a3c477891502e216bc1ab400f880600bc060807b16820df4461400d8036082c0058069041e001c07d805d007a00146cf83652c4a00b4258832b0c722d04134834304710016005801b000e03ec0048005000610dc24e800100ba01a400c8106800b002c00d800701f6082c01e805d041e01a4002817b12460234007800d009a0002006c20f000e118c07d818b0019003e00384630a2a10a42628085048100160f7800b00d2001c1238515001212040178005098a1284083807d265a008442988410136033c95940058ae2054400d820b08aa) (ReplayFast.packedGroup 2 0x5000243dc0014001800e43cc0004007800a000a000c0070001000e00181f0800f367c0034005803a03ec0034003800e000c87b8d9f21e60002001c005000605dc0034003800a001c01e820f001a0004007800b00d200240c5817b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35744 : (runProg 6 (evenMask 217) (s35744,get4 s35744 0) p35744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 47] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 49] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 49] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 50] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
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
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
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
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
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
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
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
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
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
  intro h6 h8 h52 h66 h68 h85 h86 h94 h104 h108 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s35744 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3301,Z7478,(R u1 Z3 1)⟩,⟨(R u27 Z941 27),Z4404,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5410,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u52 Z2653 52),(R Z6605 u104 104),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3572,(R Z7770 u104 104),(R u65 Z434 65)⟩,⟨(R u8 Z1209 8),Z4632,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2117,Z5583,Z2117,Z2117⟩,⟨Z2831,(R (R Z6974 u6 6) u104 104),Z2831,Z2831⟩⟩,⟨⟨Z643,Z3763,Z643,Z643⟩,⟨(R u27 Z1401 27),Z5086,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),Z5819,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2946,(R Z7110 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z772,Z4128,Z772,Z772⟩,⟨Z1606,(R Z5221 u86 86),Z1606,Z1606⟩,⟨(R Z2457 u44 44),Z6122,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨(R u94 Z3188 94),(R Z7270 u104 104),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3321,Z7533,(R u1 Z43 1)⟩,⟨(R Z1010 u4 4),Z4472,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z1898 101),(R Z5451 u86 86),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u52 Z2670 52),(R Z6895 u6 6),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z485,Z3619,Z485,Z485⟩,⟨(R (R Z1251 u72 72) u86 86),Z4680,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u108 Z2158 108),Z5705,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2863,(R Z7006 u6 6),Z2863,Z2863⟩⟩,⟨⟨(R (R Z692 u6 6) u30 30),Z3825,(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,⟨(R Z1470 u30 30),Z5118,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2345,Z5858,Z2345,Z2345⟩,⟨(R u121 Z2979 121),Z7142,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4204,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u94 Z1644 94),Z5300,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u57 Z2493 57),Z6246,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3219,(R Z7312 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3415,Z7655,(R u68 Z175 68)⟩,⟨(R (R Z1121 u6 6) u30 30),Z4532,(R (R Z1121 u6 6) u30 30),(R (R Z1121 u6 6) u30 30)⟩,⟨(R u101 Z1941 101),(R Z5490 u86 86),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6916 u6 6),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3666,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1345 94),Z4910,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2222,Z5757,Z2222,Z2222⟩,⟨Z2879,(R Z7035 u6 6),Z2879,Z2879⟩⟩,⟨⟨Z712,Z3873,Z712,Z712⟩,⟨(R u94 Z1536 94),Z5162,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2381,(R Z6036 u6 6),Z2381,Z2381⟩,⟨(R u108 Z3090 108),(R Z7180 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z822,Z4268,Z822,Z822⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5325 u86 86),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2560,Z6328,Z2560,Z2560⟩,⟨Z3263,Z7401,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3489,Z7687,(R u8 Z308 8)⟩,⟨Z1183,Z4576,Z1183,Z1183⟩,⟨(R u101 Z1998 101),Z5538,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2781,(R Z6940 u6 6),Z2781,Z2781⟩⟩,⟨⟨(R u108 Z598 108),Z3719,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1384 91),Z5063,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2265 108),Z5785,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2930 121),Z7070,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z752,Z4068,Z752,Z752⟩,⟨(R u27 Z1564 27),Z5188,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2430,(R Z6068 u6 6),Z2430,Z2430⟩,⟨(R u121 Z3143 121),Z7212,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z898,(R Z4340 u86 86),Z898,Z898⟩,⟨Z1787,Z5381,Z1787,Z1787⟩,⟨(R u52 Z2597 52),Z6470,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3279,Z7447,Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3305,Z7486,(R u1 Z9 1)⟩,⟨(R u91 Z967 91),Z4420,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1876 37),Z5414,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u52 Z2657 52),(R Z6620 u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3579,Z7789,(R u65 Z447 65)⟩,⟨Z1214,Z4648,Z1214,Z1214⟩,⟨Z2136,Z5642,Z2136,Z2136⟩,⟨Z2841,(R Z6980 u6 6),Z2841,Z2841⟩⟩,⟨⟨Z650,Z3795,Z650,Z650⟩,⟨(R u91 Z1422 91),(R Z5095 u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2313 101),Z5839,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2950 57),Z7116,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z776,Z4144,Z776,Z776⟩,⟨(R Z1628 u30 30),Z5271,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u108 Z2462 108),Z6145,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3196,Z7293,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3337,(R Z7544 u104 104),(R u1 Z101 1)⟩,⟨(R u68 Z1027 68),Z4488,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1905,(R Z5465 u86 86),Z1905,Z1905⟩,⟨(R u37 Z2703 37),(R Z6900 u6 6),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z507 u66 66),Z3635,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4693,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,Z5734,Z2170,Z2170⟩,⟨Z2867,(R (R Z7011 u6 6) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z699,Z3837,Z699,Z699⟩,⟨(R u94 Z1477 94),Z5135,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2351,Z5865,Z2351,Z2351⟩,⟨Z2998,(R Z7147 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u8 Z794 8),Z4225,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u94 Z1648 94),Z5305,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u121 Z2523 121),Z6294,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3233,Z7342,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3434,(R Z7661 u104 104),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1158,Z4540,Z1158,Z1158⟩,⟨(R u37 Z1960 37),(R Z5498 u86 86),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2758,(R Z6922 u6 6),Z2758,Z2758⟩⟩,⟨⟨(R u91 Z557 91),Z3690,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1352 94),Z4980,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u108 Z2253 108),Z5769,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2900,Z7041,Z2900,Z2900⟩⟩,⟨⟨(R u94 Z716 94),Z3877,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1545 94),Z5174,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2389,(R Z6044 u6 6),Z2389,Z2389⟩,⟨Z3105,Z7192,Z3105,Z3105⟩⟩,⟨⟨(R Z827 u72 72),Z4284,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1733,Z5338,Z1733,Z1733⟩,⟨Z2577,Z6344,Z2577,Z2577⟩,⟨Z3267,Z7406,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3528,(R Z7742 u104 104),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1188 85),Z4587,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u8 Z2020 8),Z5552,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R Z2801 u86 86),(R Z6945 u6 6),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u68 Z605 68),Z3743,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1389 91),Z5069,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2269 108),Z5797,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2934 121),Z7076,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z757,Z4084,Z757,Z757⟩,⟨(R u27 Z1571 27),Z5192,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2434,(R (R Z6072 u6 6) u104 104),Z2434,Z2434⟩,⟨Z3160,Z7232,Z3160,Z3160⟩⟩,⟨⟨Z907,(R Z4356 u86 86),Z907,Z907⟩,⟨Z1813,Z5387,Z1813,Z1813⟩,⟨Z2632,Z6490,Z2632,Z2632⟩,⟨Z3283,(R Z7453 u104 104),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3310,Z7506,(R u1 Z18 1)⟩,⟨(R u91 Z977 91),Z4440,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1888 37),(R Z5420 u86 86),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u52 Z2661 52),(R Z6884 u6 6),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z471,Z3594,(R Z7807 u104 104),Z471⟩,⟨(R u8 Z1221 8),Z4657,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u108 Z2144 108),Z5677,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2855,(R Z6995 u6 6),Z2855,Z2855⟩⟩,⟨⟨(R Z668 u69 69),Z3813,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1426 91),(R Z5100 u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2322 101),Z5847,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2955 57),Z7131,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z780,Z4160,Z780,Z780⟩,⟨(R Z1632 u30 30),Z5281,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2471,Z6176,Z2471,Z2471⟩,⟨(R u94 Z3200 94),(R Z7299 u104 104),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3384,(R Z7644 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u85 Z1079 85),Z4508,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1910 37),(R Z5473 u86 86),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u37 Z2714 37),(R Z6905 u6 6),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z512,Z3644,Z512,Z512⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4708,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2194 u44 44),Z5739,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u52 Z2871 52),(R Z7022 u6 6),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z704,Z3859,Z704,Z704⟩,⟨(R u85 Z1487 85),Z5150,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2367,Z5870,Z2367,Z2367⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7161,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z804,Z4232,Z804,Z804⟩,⟨Z1652,Z5309,Z1652,Z1652⟩,⟨(R u52 Z2542 52),Z6310,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3245,Z7361,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3443,(R Z7666 u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1173,Z4552,Z1173,Z1173⟩,⟨(R u37 Z1970 37),(R Z5503 u86 86),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2766,(R Z6927 u6 6),Z2766,Z2766⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3696,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u27 Z1372 27),Z5020,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2257 108),Z5775,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7048,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z728,Z3881,Z728,Z728⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5179,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2404,(R Z6056 u6 6),Z2404,Z2404⟩,⟨(R u57 Z3112 57),Z7197,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4300,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1755,Z5360,Z1755,Z1755⟩,⟨Z2587,(R Z6370 u104 104),Z2587,Z2587⟩,⟨Z3271,(R Z7426 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3539,(R Z7747 u104 104),(R u8 Z362 8)⟩,⟨Z1194,Z4600,Z1194,Z1194⟩,⟨Z2032,Z5568,Z2032,Z2032⟩,⟨(R Z2805 u86 86),(R (R Z6951 u6 6) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z3749,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u91 Z1393 91),Z5076,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2273 108),Z5808,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2938 121),Z7081,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z761,Z4100,Z761,Z761⟩,⟨(R u91 Z1585 91),Z5204,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2439,(R Z6084 u6 6),Z2439,Z2439⟩,⟨Z3172,(R Z7249 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z918,Z4372,Z918,Z918⟩,⟨Z1818,Z5399,Z1818,Z1818⟩,⟨(R Z2644 u116 116),(R Z6540 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3292,(R Z7462 u104 104),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3314,(R Z7523 u104 104),(R u65 Z31 65)⟩,⟨Z985,Z4456,Z985,Z985⟩,⟨(R u101 Z1892 101),(R Z5439 u86 86),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u52 Z2665 52),(R Z6889 u6 6),(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z480,Z3614,(R Z7815 u104 104),Z480⟩,⟨Z1245,Z4671,Z1245,Z1245⟩,⟨(R u108 Z2154 108),Z5698,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2859,(R Z7000 u6 6),Z2859,Z2859⟩⟩,⟨⟨Z672,Z3821,Z672,Z672⟩,⟨(R u91 Z1430 91),Z5111,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2335,Z5851,Z2335,Z2335⟩,⟨(R u121 Z2975 121),Z7136,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z784,Z4176,Z784,Z784⟩,⟨Z1640,Z5293,Z1640,Z1640⟩,⟨(R u108 Z2480 108),Z6196,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨(R u94 Z3204 94),Z7305,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3393,Z7650,(R u65 Z126 65)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z4524,(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u101 Z1937 101),(R Z5479 u86 86),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6911 u6 6),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3652,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1329 u30 30),Z4720,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2200 108),Z5749,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z2875,(R Z7028 u6 6),Z2875,Z2875⟩⟩,⟨⟨Z708,Z3863,Z708,Z708⟩,⟨(R u94 Z1529 94),Z5154,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2377,(R Z6030 u6 6),Z2377,Z2377⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7170,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z813,Z4248,Z813,Z813⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5318 u86 86),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2553 52),(R Z6318 u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3258,(R Z7374 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86),Z3449,Z7677,(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86)⟩,⟨(R u85 Z1178 85),Z4564,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1974 37),(R Z5507 u86 86),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2775,(R Z6934 u6 6),Z2775,Z2775⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3713,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u91 Z1380 91),Z5047,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2261 108),Z5780,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2918 57),Z7056,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z745,Z3886,Z745,Z745⟩,⟨(R u27 Z1554 27),Z5183,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2418,(R Z6064 u6 6),Z2418,Z2418⟩,⟨(R u121 Z3136 121),Z7203,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4320 u86 86),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1763 u66 66),Z5377,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2591 u116 116),Z6458,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3275,Z7432,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u8 (R (R Z379 u4 4) u6 6) 8),Z3566,Z7761,(R u8 (R (R Z379 u4 4) u6 6) 8)⟩,⟨Z1203,Z4616,Z1203,Z1203⟩,⟨(R u121 Z2096 121),Z5576,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2824,(R Z6957 u6 6),Z2824,Z2824⟩⟩,⟨⟨Z630,Z3756,Z630,Z630⟩,⟨(R u27 Z1397 27),Z5082,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2284 37),Z5813,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2942 121),Z7090,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z766,Z4116,Z766,Z766⟩,⟨(R u91 Z1592 91),(R Z5215 u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2449,(R Z6096 u6 6),Z2449,Z2449⟩,⟨(R Z3182 u30 30),(R Z7257 u104 104),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R Z933 u66 66),Z4388,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u52 Z1830 52),Z5405,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2649 52),Z6562,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3297,(R Z7467 u104 104),Z3297,Z3297⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3302,Z7480,(R u1 Z4 1)⟩,⟨(R u27 Z945 27),Z4408,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5411,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u52 Z2654 52),(R Z6607 u104 104),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3574,(R Z7771 u104 104),(R u65 Z437 65)⟩,⟨(R u8 Z1211 8),Z4636,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2122,Z5584,Z2122,Z2122⟩,⟨Z2837,(R Z6976 u6 6),Z2837,Z2837⟩⟩,⟨⟨Z644,Z3764,Z644,Z644⟩,⟨(R u27 Z1403 27),Z5087,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2307 101),Z5824,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2947 57),Z7112,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z773,(R Z4132 u86 86),Z773,Z773⟩,⟨Z1624,Z5233,Z1624,Z1624⟩,⟨(R Z2458 u44 44),Z6124,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3192,(R Z7271 u104 104),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3326,(R Z7540 u104 104),(R u1 Z44 1)⟩,⟨(R u68 Z1018 68),Z4476,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1899 101),(R Z5453 u86 86),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u52 Z2672 52),(R Z6896 u6 6),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z488,Z3620,Z488,Z488⟩,⟨(R Z1252 u72 72),Z4684,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2159 108),Z5713,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u52 Z2864 52),(R Z7007 u6 6),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R (R Z695 u6 6) u30 30),Z3830,(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨(R (R Z1472 u21 21) u30 30),Z5128,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2346,Z5859,Z2346,Z2346⟩,⟨(R u121 Z2980 121),Z7143,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z789,Z4212,Z789,Z789⟩,⟨(R u94 Z1645 94),Z5301,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2511,Z6248,Z2511,Z2511⟩,⟨Z3225,Z7333,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3417,Z7657,(R u68 Z176 68)⟩,⟨Z1148,Z4535,Z1148,Z1148⟩,⟨(R Z1957 u104 104),(R Z5492 u86 86),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6917 u6 6),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3668,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1347,Z4912,Z1347,Z1347⟩,⟨(R u108 Z2250 108),Z5759,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2887,(R Z7036 u6 6),Z2887,Z2887⟩⟩,⟨⟨(R u94 Z713 94),Z3874,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1538 94),Z5163,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2382,(R Z6038 u6 6),Z2382,Z2382⟩,⟨(R u108 Z3094 108),Z7182,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z824 u72 72),Z4272,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5326 u86 86),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2561,Z6332,Z2561,Z2561⟩,⟨Z3264,Z7402,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z326,Z3495,(R Z7733 u104 104),Z326⟩,⟨Z1184,Z4580,Z1184,Z1184⟩,⟨(R u101 Z1999 101),Z5547,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2790,(R Z6941 u6 6),Z2790,Z2790⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3722,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u91 Z1385 91),Z5064,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2266 108),Z5786,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2931 121),Z7072,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z753,Z4072,Z753,Z753⟩,⟨(R u27 Z1565 27),Z5189,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2431,(R (R Z6069 u6 6) u104 104),Z2431,Z2431⟩,⟨(R u121 Z3144 121),Z7228,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z901,(R Z4344 u86 86),Z901,Z901⟩,⟨Z1788,Z5383,Z1788,Z1788⟩,⟨(R u52 Z2598 52),Z6472,(R u52 Z2598 52),(R u52 Z2598 52)⟩,⟨Z3280,Z7448,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3307,Z7502,(R u1 Z10 1)⟩,⟨(R u91 Z970 91),Z4428,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1879 37),Z5415,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2658 52),(R Z6622 u104 104),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3589,(R Z7803 u104 104),(R u65 Z450 65)⟩,⟨(R u8 Z1215 8),Z4652,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2138 u44 44),Z5648,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2850,(R Z6981 u6 6),Z2850,Z2850⟩⟩,⟨⟨Z656,Z3799,Z656,Z656⟩,⟨(R u91 Z1423 91),(R Z5096 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2316 101),Z5841,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2951 57),Z7117,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z777,Z4148,Z777,Z777⟩,⟨(R Z1629 u30 30),Z5273,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2465,Z6147,Z2465,Z2465⟩,⟨(R u94 Z3197 94),Z7295,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3339,(R Z7545 u104 104),(R u1 Z103 1)⟩,⟨(R u68 Z1029 68),Z4492,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1906 37),(R Z5469 u86 86),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u37 Z2706 37),(R Z6901 u6 6),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z509 u66 66),Z3637,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4696,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2181,Z5735,Z2181,Z2181⟩,⟨Z2868,(R (R Z7013 u6 6) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u94 Z700 94),Z3841,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5139,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2353,Z5866,Z2353,Z2353⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7149 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u8 Z795 8),Z4227,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1649,Z5306,Z1649,Z1649⟩,⟨(R u121 Z2529 121),Z6296,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3234,(R Z7354 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3437,(R Z7662 u104 104),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1168,Z4544,Z1168,Z1168⟩,⟨(R u37 Z1961 37),(R Z5499 u86 86),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2760,(R Z6923 u6 6),Z2760,Z2760⟩⟩,⟨⟨(R u91 Z558 91),Z3691,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1357,Z5003,Z1357,Z1357⟩,⟨(R u108 Z2254 108),Z5770,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7043,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z719,Z3878,Z719,Z719⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5175,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2392,(R Z6046 u6 6),Z2392,Z2392⟩,⟨(R u57 Z3106 57),Z7193,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z828 u72 72),Z4288,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1734,Z5353,Z1734,Z1734⟩,⟨Z2584,Z6346,Z2584,Z2584⟩,⟨Z3268,Z7408,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3530,(R Z7743 u104 104),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1189 85),Z4588,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u8 Z2029 8),Z5555,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R Z2802 u86 86),(R Z6947 u6 6),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3745,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u91 Z1390 91),Z5070,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2270 108),Z5803,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2935 121),Z7077,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z758,Z4088,Z758,Z758⟩,⟨(R u27 Z1572 27),(R Z5193 u86 86),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2435,(R Z6078 u6 6),Z2435,Z2435⟩,⟨Z3161,Z7235,Z3161,Z3161⟩⟩,⟨⟨Z909,(R Z4360 u86 86),Z909,Z909⟩,⟨Z1814,Z5388,Z1814,Z1814⟩,⟨Z2639,Z6492,Z2639,Z2639⟩,⟨Z3284,Z7455,Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3311,Z7507,(R u65 Z25 65)⟩,⟨(R u91 Z979 91),Z4444,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1889 101),(R Z5427 u86 86),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u52 Z2662 52),(R Z6885 u6 6),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z472,Z3595,(R Z7809 u104 104),Z472⟩,⟨Z1232,Z4660,Z1232,Z1232⟩,⟨(R u108 Z2145 108),Z5678,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2856,(R Z6996 u6 6),Z2856,Z2856⟩⟩,⟨⟨(R Z669 u69 69),Z3814,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1427 91),Z5105,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2325,Z5848,Z2325,Z2325⟩,⟨(R u57 Z2956 57),Z7132,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z781,Z4164,Z781,Z781⟩,⟨(R u94 Z1634 94),Z5282,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u108 Z2473 108),Z6186,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3201,Z7301,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3386,Z7646,(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z4512,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u37 Z1911 37),(R Z5474 u86 86),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u101 Z2729 101),(R Z6907 u6 6),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3645,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1307,Z4712,Z1307,Z1307⟩,⟨(R Z2195 u44 44),Z5743,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u52 Z2872 52),(R Z7024 u6 6),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u94 Z705 94),Z3860,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u85 Z1488 85),Z5151,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2368,Z5871,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7162,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z807,Z4236,Z807,Z807⟩,⟨Z1657,Z5312,Z1657,Z1657⟩,⟨(R u52 Z2544 52),Z6312,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3246,(R Z7362 u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3445,Z7673,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1175 85),Z4556,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1971 37),(R Z5504 u86 86),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2768,(R Z6929 u6 6),Z2768,Z2768⟩⟩,⟨⟨(R Z588 u44 44),Z3707,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1377 27),Z5037,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2258 108),Z5776,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7050,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z733,Z3882,Z733,Z733⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5180,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2406,(R Z6061 u6 6),Z2406,Z2406⟩,⟨(R u57 Z3116 57),Z7199,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4304,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1760 u66 66),Z5361,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R Z2588 u116 116),(R Z6372 u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3272,Z7428,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3540,Z7756,(R u8 Z363 8)⟩,⟨Z1199,Z4604,Z1199,Z1199⟩,⟨(R u57 Z2067 57),Z5570,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2806,(R Z6953 u6 6),Z2806,Z2806⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3750,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1394,Z5078,Z1394,Z1394⟩,⟨(R u108 Z2274 108),Z5809,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2939 121),Z7085,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z763,Z4104,Z763,Z763⟩,⟨(R u91 Z1586 91),Z5205,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2443,(R Z6090 u6 6),Z2443,Z2443⟩,⟨Z3175,Z7251,Z3175,Z3175⟩⟩,⟨⟨Z924,Z4376,Z924,Z924⟩,⟨Z1819,Z5401,Z1819,Z1819⟩,⟨(R Z2645 u116 116),Z6552,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3293,(R Z7463 u104 104),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3315,Z7525,(R u65 Z32 65)⟩,⟨Z989,Z4460,Z989,Z989⟩,⟨(R u101 Z1894 101),(R Z5444 u86 86),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u52 Z2666 52),(R Z6891 u6 6),(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z481,Z3615,(R Z7817 u104 104),Z481⟩,⟨(R (R Z1248 u72 72) u86 86),Z4672,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u108 Z2155 108),Z5699,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u52 Z2860 52),(R (R Z7001 u6 6) u104 104),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z675,Z3822,Z675,Z675⟩,⟨Z1446,Z5112,Z1446,Z1446⟩,⟨Z2341,Z5853,Z2341,Z2341⟩,⟨(R u121 Z2976 121),(R Z7137 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4180,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1641,Z5294,Z1641,Z1641⟩,⟨(R Z2485 u104 104),(R Z6201 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3205,Z7306,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3394,Z7651,(R u65 Z127 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4527,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1938 101),(R Z5480 u86 86),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u101 Z2738 101),(R Z6912 u6 6),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3661,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1330 u30 30),Z4724,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2201 108),Z5750,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u52 Z2876 52),(R Z7029 u6 6),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R u94 Z709 94),Z3864,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1530 94),Z5155,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2378,(R Z6031 u6 6),Z2378,Z2378⟩,⟨Z3052,Z7173,Z3052,Z3052⟩⟩,⟨⟨Z815,Z4252,Z815,Z815⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5319 u86 86),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2554 52),(R Z6320 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3259,(R Z7375 u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),Z3452,Z7679,(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨Z1180,Z4568,Z1180,Z1180⟩,⟨(R u101 Z1995 101),(R Z5508 u86 86),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2776,(R Z6936 u6 6),Z2776,Z2776⟩⟩,⟨⟨(R u68 Z593 68),Z3715,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1381 91),Z5052,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2262 108),Z5782,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2924 57),Z7058,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z747,Z3891,Z747,Z747⟩,⟨(R u27 Z1558 27),Z5184,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2424,(R Z6065 u6 6),Z2424,Z2424⟩,⟨(R u121 Z3137 121),Z7205,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z883,(R Z4324 u86 86),Z883,Z883⟩,⟨Z1765,Z5378,Z1765,Z1765⟩,⟨Z2592,Z6460,Z2592,Z2592⟩,⟨Z3276,Z7433,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z406,Z3568,Z7762,Z406⟩,⟨(R u8 Z1204 8),Z4620,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u121 Z2100 121),Z5577,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2827,(R Z6958 u6 6),Z2827,Z2827⟩⟩,⟨⟨Z639,Z3757,Z639,Z639⟩,⟨(R u27 Z1398 27),Z5083,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2285 37),Z5814,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2943 121),Z7092,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z768,Z4120,Z768,Z768⟩,⟨(R u91 Z1596 91),(R Z5216 u86 86),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2450,(R Z6098 u6 6),Z2450,Z2450⟩,⟨(R Z3183 u30 30),(R Z7266 u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R (R Z934 u66 66) u86 86),Z4392,(R (R Z934 u66 66) u86 86),(R (R Z934 u66 66) u86 86)⟩,⟨(R (R Z1840 u4 4) u44 44),Z5407,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u52 Z2650 52),Z6564,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3298,Z7474,Z3298,Z3298⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3303,Z7481,(R u1 Z5 1)⟩,⟨(R u27 Z954 27),Z4412,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1873 37),Z5412,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u52 Z2655 52),(R Z6612 u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3575,(R Z7773 u104 104),(R u65 Z441 65)⟩,⟨Z1212,Z4640,Z1212,Z1212⟩,⟨Z2134,Z5599,Z2134,Z2134⟩,⟨Z2838,(R Z6977 u6 6),Z2838,Z2838⟩⟩,⟨⟨Z645,Z3769,Z645,Z645⟩,⟨(R u27 Z1404 27),(R Z5092 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2310 101),Z5828,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2948 57),Z7113,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z774,Z4136,Z774,Z774⟩,⟨Z1626,Z5262,Z1626,Z1626⟩,⟨(R Z2460 u44 44),Z6136,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R u94 Z3193 94),Z7278,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3327,(R Z7541 u104 104),(R u1 Z45 1)⟩,⟨(R u68 Z1021 68),Z4480,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1901 101),(R Z5454 u86 86),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2673 52),(R Z6898 u6 6),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z501,Z3632,Z501,Z501⟩,⟨(R (R Z1253 u72 72) u86 86),Z4688,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2161,Z5716,Z2161,Z2161⟩,⟨(R u52 Z2865 52),(R Z7008 u6 6),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R (R Z697 u6 6) u30 30),Z3833,(R (R Z697 u6 6) u30 30),(R (R Z697 u6 6) u30 30)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5133,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2348,Z5863,Z2348,Z2348⟩,⟨(R u121 Z2981 121),Z7144,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4216,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u94 Z1646 94),Z5302,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u121 Z2516 121),Z6254,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3231,(R Z7335 u104 104),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3432,Z7658,(R u68 Z187 68)⟩,⟨Z1155,Z4536,Z1155,Z1155⟩,⟨Z1958,(R Z5495 u86 86),Z1958,Z1958⟩,⟨Z2753,(R Z6918 u6 6),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z554 91),Z3670,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1350 94),Z4926,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u108 Z2251 108),Z5760,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2889,Z7038,Z2889,Z2889⟩⟩,⟨⟨(R u94 Z714 94),Z3875,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1539 94),Z5164,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2385,(R Z6040 u6 6),Z2385,Z2385⟩,⟨(R u108 Z3097 108),Z7188,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z825 u72 72),Z4276,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1712,Z5331,Z1712,Z1712⟩,⟨Z2573,Z6338,Z2573,Z2573⟩,⟨Z3265,(R Z7403 u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3508,Z7738,(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1186 85),Z4584,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z2000 101),Z5549,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2791,(R Z6943 u6 6),Z2791,Z2791⟩⟩,⟨⟨(R u68 Z602 68),Z3724,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1387 91),Z5066,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2267 108),Z5788,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2932 121),Z7073,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z754,Z4076,Z754,Z754⟩,⟨(R u27 Z1566 27),Z5190,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2432,(R (R Z6070 u6 6) u104 104),Z2432,Z2432⟩,⟨Z3155,Z7229,Z3155,Z3155⟩⟩,⟨⟨Z904,(R Z4348 u86 86),Z904,Z904⟩,⟨Z1791,Z5385,Z1791,Z1791⟩,⟨(R u52 Z2600 52),Z6482,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3281,Z7450,Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3308,Z7503,(R u1 Z11 1)⟩,⟨(R u91 Z971 91),Z4432,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),Z5416,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u52 Z2659 52),(R Z6624 u104 104),(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨Z455,Z3591,(R Z7805 u104 104),Z455⟩,⟨(R u8 Z1217 8),Z4655,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2140 u44 44),Z5671,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2853,(R Z6992 u6 6),Z2853,Z2853⟩⟩,⟨⟨(R Z665 u69 69),Z3810,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1424 91),(R Z5098 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2317 101),Z5843,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2952 57),Z7128,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z778,Z4152,Z778,Z778⟩,⟨(R Z1630 u30 30),Z5276,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u108 Z2467 108),Z6160,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3198,Z7297,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3341,Z7555,(R u1 Z104 1)⟩,⟨(R u68 Z1032 68),Z4500,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1907 37),(R Z5471 u86 86),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u37 Z2708 37),(R Z6902 u6 6),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z510 u66 66),Z3639,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4700,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2188,Z5736,Z2188,Z2188⟩,⟨Z2869,(R (R Z7014 u6 6) u104 104),Z2869,Z2869⟩⟩,⟨⟨Z701,Z3854,Z701,Z701⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5148,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2354,Z5868,Z2354,Z2354⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7158,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z796,Z4228,Z796,Z796⟩,⟨Z1650,Z5307,Z1650,Z1650⟩,⟨Z2537,Z6302,Z2537,Z2537⟩,⟨Z3239,Z7357,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3439,(R Z7664 u104 104),(R u68 (R Z191 u66 66) 68)⟩,⟨(R Z1169 u21 21),Z4548,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1962 37),(R Z5500 u86 86),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2762,(R (R Z6924 u6 6) u104 104),Z2762,Z2762⟩⟩,⟨⟨Z560,Z3692,Z560,Z560⟩,⟨(R u27 Z1363 27),Z5006,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2255 108),Z5773,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7044,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z724,Z3879,Z724,Z724⟩,⟨(R u94 (R Z1548 u86 86) 94),Z5176,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2401,(R Z6048 u6 6),Z2401,Z2401⟩,⟨(R u57 Z3110 57),(R Z7194 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z829 u72 72),Z4292,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1735,Z5354,Z1735,Z1735⟩,⟨Z2585,Z6363,Z2585,Z2585⟩,⟨Z3269,Z7424,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3531,(R Z7745 u104 104),(R Z352 u69 69)⟩,⟨(R u85 Z1190 85),Z4592,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u8 Z2030 8),Z5556,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨(R Z2803 u86 86),(R Z6949 u6 6),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u108 Z607 108),Z3746,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1391 91),(R Z5073 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2271 108),Z5805,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2936 121),Z7079,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z759,Z4092,Z759,Z759⟩,⟨(R u91 Z1580 91),Z5198,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2437,(R Z6080 u6 6),Z2437,Z2437⟩,⟨Z3166,Z7236,Z3166,Z3166⟩⟩,⟨⟨Z911,(R Z4364 u86 86),Z911,Z911⟩,⟨Z1815,Z5389,Z1815,Z1815⟩,⟨(R Z2641 u116 116),Z6536,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3289,Z7458,Z3289,Z3289⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3312,Z7509,(R u65 Z26 65)⟩,⟨(R u91 Z980 91),Z4448,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1890 101),(R Z5428 u86 86),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u52 Z2663 52),(R Z6886 u6 6),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z475,Z3596,(R Z7810 u104 104),Z475⟩,⟨Z1234,Z4664,Z1234,Z1234⟩,⟨(R u108 Z2147 108),Z5689,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2857,(R Z6998 u6 6),Z2857,Z2857⟩⟩,⟨⟨(R Z670 u69 69),Z3816,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1428 91),Z5106,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2329,Z5849,Z2329,Z2329⟩,⟨(R u121 Z2973 121),Z7134,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4168,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u94 Z1635 94),Z5283,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u108 Z2474 108),Z6188,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨(R u94 Z3202 94),Z7302,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3390,Z7647,(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z4516,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u37 Z1913 37),(R Z5477 u86 86),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u101 Z2732 101),(R Z6908 u6 6),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3649,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1321,Z4716,Z1321,Z1321⟩,⟨(R u108 Z2197 108),Z5747,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2873,(R Z7025 u6 6),Z2873,Z2873⟩⟩,⟨⟨Z706,Z3861,Z706,Z706⟩,⟨(R u85 Z1493 85),Z5152,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2371,Z5872,Z2371,Z2371⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7165,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z809,Z4240,Z809,Z809⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5313 u86 86),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2548,Z6314,Z2548,Z2548⟩,⟨Z3251,(R Z7371 u104 104),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86),Z3446,Z7675,(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86)⟩,⟨(R u85 Z1176 85),Z4560,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1972 37),(R Z5505 u86 86),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2771,(R Z6930 u6 6),Z2771,Z2771⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3708,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1378 91),Z5038,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2259 108),Z5778,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2915 57),Z7053,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z739,Z3883,Z739,Z739⟩,⟨(R u94 (R Z1552 u86 86) 94),Z5181,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2407,(R Z6062 u6 6),Z2407,Z2407⟩,⟨(R u57 Z3118 57),Z7200,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4308,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1761 u66 66),Z5368,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2589 u116 116),Z6454,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3273,Z7429,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u8 Z373 8),Z3563,Z7758,(R u8 Z373 8)⟩,⟨Z1201,Z4608,Z1201,Z1201⟩,⟨(R u57 Z2076 57),Z5573,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2811,(R Z6954 u6 6),Z2811,Z2811⟩⟩,⟨⟨Z618,Z3752,Z618,Z618⟩,⟨(R u27 Z1395 27),Z5079,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2275 108),Z5811,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2940 121),(R Z7087 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z764,Z4108,Z764,Z764⟩,⟨(R u91 Z1590 91),(R Z5212 u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2444,(R Z6092 u6 6),Z2444,Z2444⟩,⟨(R Z3180 u30 30),Z7254,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R (R Z930 u66 66) u86 86),Z4380,(R (R Z930 u66 66) u86 86),(R (R Z930 u66 66) u86 86)⟩,⟨(R u52 Z1821 52),Z5403,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2646,Z6558,Z2646,Z2646⟩,⟨Z3294,(R Z7465 u104 104),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3316,Z7528,(R u65 Z33 65)⟩,⟨(R u52 Z1002 52),Z4464,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1895 101),(R Z5445 u86 86),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u52 Z2667 52),(R Z6892 u6 6),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z483,Z3616,Z7836,Z483⟩,⟨(R Z1249 u86 86),Z4676,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u108 Z2156 108),Z5702,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2861,(R Z7003 u6 6),Z2861,Z2861⟩⟩,⟨⟨Z678,Z3823,Z678,Z678⟩,⟨Z1447,Z5113,Z1447,Z1447⟩,⟨Z2342,Z5854,Z2342,Z2342⟩,⟨(R u121 Z2977 121),Z7139,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4184,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1642,Z5296,Z1642,Z1642⟩,⟨Z2488,(R Z6204 u104 104),Z2488,Z2488⟩,⟨Z3211,Z7308,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3397,(R Z7652 u104 104),(R u65 Z129 65)⟩,⟨Z1108,Z4528,Z1108,Z1108⟩,⟨(R u101 Z1939 101),(R Z5485 u86 86),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2740 101),(R Z6914 u6 6),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3663,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1331,Z4728,Z1331,Z1331⟩,⟨(R u108 Z2203 108),Z5751,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u52 Z2877 52),(R Z7030 u6 6),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z710,Z3866,Z710,Z710⟩,⟨(R u94 Z1532 94),Z5156,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2379,(R Z6032 u6 6),Z2379,Z2379⟩,⟨(R u52 Z3070 52),Z7176,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z816,(R Z4256 u86 86),Z816,Z816⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5322 u86 86),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2556 52),Z6325,(R u52 Z2556 52),(R u52 Z2556 52)⟩,⟨Z3260,(R Z7376 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z3456,Z7681,(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨Z1181,Z4569,Z1181,Z1181⟩,⟨(R u101 Z1996 101),Z5528,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2777,(R Z6937 u6 6),Z2777,Z2777⟩⟩,⟨⟨(R u108 Z595 108),Z3716,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1382 91),Z5053,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2263 108),Z5783,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2928 57),(R Z7060 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z749,Z4052,Z749,Z749⟩,⟨(R u27 Z1559 27),Z5185,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2427,(R Z6066 u6 6),Z2427,Z2427⟩,⟨(R u121 Z3138 121),(R Z7207 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z894,(R Z4328 u86 86),Z894,Z894⟩,⟨Z1773,Z5379,Z1773,Z1773⟩,⟨(R Z2593 u116 116),(R Z6462 u104 104),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3277,Z7444,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3569,Z7766,(R u1 Z411 1)⟩,⟨Z1205,Z4624,Z1205,Z1205⟩,⟨(R u121 Z2106 121),Z5579,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2829,(R Z6972 u6 6),Z2829,Z2829⟩⟩,⟨⟨Z640,Z3758,Z640,Z640⟩,⟨(R u27 Z1399 27),Z5084,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2290 37),Z5815,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2944 121),Z7108,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z770,Z4123,Z770,Z770⟩,⟨(R u91 Z1597 91),(R Z5218 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2451,(R Z6100 u6 6),Z2451,Z2451⟩,⟨(R Z3184 u30 30),(R Z7267 u104 104),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R (R Z935 u66 66) u86 86),Z4396,(R (R Z935 u66 66) u86 86),(R (R Z935 u66 66) u86 86)⟩,⟨(R u108 Z1846 108),Z5408,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2651 52),(R Z6570 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3299,Z7476,Z3299,Z3299⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3304,Z7482,(R u1 Z8 1)⟩,⟨(R u91 Z964 91),Z4416,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1875 37),Z5413,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u52 Z2656 52),(R Z6618 u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3578,(R Z7774 u104 104),(R u65 Z443 65)⟩,⟨(R u8 Z1213 8),Z4644,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2135,Z5616,Z2135,Z2135⟩,⟨Z2839,(R Z6979 u6 6),Z2839,Z2839⟩⟩,⟨⟨Z647,Z3794,Z647,Z647⟩,⟨(R u91 Z1421 91),(R Z5093 u86 86),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2311 101),Z5829,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2949 57),Z7115,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z775,Z4140,Z775,Z775⟩,⟨(R Z1627 u30 30),Z5270,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R Z2461 u44 44),(R Z6140 u104 104),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨(R u94 Z3194 94),Z7280,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩,⟨⟨⟨Z88,Z3331,(R Z7543 u104 104),Z88⟩,⟨Z1026,Z4484,Z1026,Z1026⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5460 u86 86),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2700,(R Z6899 u6 6),Z2700,Z2700⟩⟩,⟨⟨(R Z506 u66 66),Z3633,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4692,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2168,Z5733,Z2168,Z2168⟩,⟨(R u52 Z2866 52),(R (R Z7010 u6 6) u104 104),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z698,Z3835,Z698,Z698⟩,⟨(R u94 Z1476 94),Z5134,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2350,Z5864,Z2350,Z2350⟩,⟨(R u121 Z2982 121),(R Z7146 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4220,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u94 Z1647 94),Z5303,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u121 Z2519 121),(R Z6264 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3232,Z7340,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3433,Z7659,(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨Z1157,Z4539,Z1157,Z1157⟩,⟨(R u37 Z1959 37),(R Z5497 u86 86),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2755,(R Z6920 u6 6),Z2755,Z2755⟩⟩,⟨⟨(R u91 Z555 91),Z3689,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1351 94),(R Z4962 u86 86),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u108 Z2252 108),Z5767,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2894,Z7039,Z2894,Z2894⟩⟩,⟨⟨Z715,Z3876,Z715,Z715⟩,⟨(R u94 Z1542 94),Z5172,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2388,(R Z6042 u6 6),Z2388,Z2388⟩,⟨(R Z3100 u116 116),Z7190,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z826,Z4280,Z826,Z826⟩,⟨Z1726,Z5335,Z1726,Z1726⟩,⟨Z2574,Z6340,Z2574,Z2574⟩,⟨Z3266,Z7405,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3512,Z7740,(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1187 85),Z4585,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2009 u104 104),Z5550,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2800,(R Z6944 u6 6),Z2800,Z2800⟩⟩,⟨⟨(R u108 Z604 108),Z3742,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1388 91),Z5067,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2268 108),Z5796,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2933 121),(R Z7074 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z755,Z4080,Z755,Z755⟩,⟨(R u27 Z1570 27),Z5191,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2433,(R (R Z6071 u6 6) u104 104),Z2433,Z2433⟩,⟨Z3158,(R Z7230 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z906,(R Z4352 u86 86),Z906,Z906⟩,⟨Z1812,Z5386,Z1812,Z1812⟩,⟨(R u52 Z2604 52),Z6488,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3282,Z7451,Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3309,(R Z7504 u104 104),(R u1 Z16 1)⟩,⟨(R u91 Z973 91),Z4436,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1885 37),Z5417,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u52 Z2660 52),Z6688,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z459,Z3593,(R Z7806 u104 104),Z459⟩,⟨(R u8 Z1218 8),Z4656,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2141 u44 44),Z5676,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2854,(R (R Z6993 u6 6) u104 104),Z2854,Z2854⟩⟩,⟨⟨(R Z666 u69 69),Z3811,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1425 91),(R Z5099 u86 86),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2320 101),Z5845,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2953 57),(R Z7129 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u8 Z779 8),Z4156,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1631,Z5278,Z1631,Z1631⟩,⟨(R u108 Z2468 108),Z6174,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨(R u94 Z3199 94),Z7298,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3382,Z7643,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1037 u116 116),Z4504,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1908 37),(R Z5472 u86 86),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u37 Z2712 37),(R Z6903 u6 6),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z511 u66 66),Z3642,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4704,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2193 u44 44),Z5737,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u52 Z2870 52),(R (R Z7015 u6 6) u104 104),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u94 Z703 94),Z3858,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1483 94),Z5149,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2355,Z5869,Z2355,Z2355⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7160,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u8 Z797 8),Z4231,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1651,Z5308,Z1651,Z1651⟩,⟨Z2541,Z6304,Z2541,Z2541⟩,⟨Z3240,Z7359,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3441,(R Z7665 u104 104),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R Z1170 u21 21),Z4551,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1969 37),(R Z5501 u86 86),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2764,(R Z6926 u6 6),Z2764,Z2764⟩⟩,⟨⟨Z565,Z3694,Z565,Z565⟩,⟨(R u27 Z1365 27),Z5017,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2256 108),Z5774,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R Z2909 u104 104),(R Z7045 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z726,Z3880,Z726,Z726⟩,⟨(R u94 Z1549 94),Z5178,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2403,(R Z6054 u6 6),Z2403,Z2403⟩,⟨(R u57 Z3111 57),Z7196,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z830,Z4296,Z830,Z830⟩,⟨Z1737,Z5359,Z1737,Z1737⟩,⟨Z2586,Z6364,Z2586,Z2586⟩,⟨Z3270,Z7425,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3533,(R Z7746 u104 104),(R u8 Z361 8)⟩,⟨Z1193,Z4596,Z1193,Z1193⟩,⟨(R u8 Z2031 8),Z5557,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨(R Z2804 u86 86),(R Z6950 u6 6),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u68 Z608 68),Z3747,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1392 91),Z5074,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2272 108),Z5807,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2937 121),Z7080,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z760,Z4096,Z760,Z760⟩,⟨(R u91 Z1584 91),Z5203,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2438,(R Z6082 u6 6),Z2438,Z2438⟩,⟨Z3170,Z7237,Z3170,Z3170⟩⟩,⟨⟨Z913,(R Z4368 u86 86),Z913,Z913⟩,⟨Z1817,Z5398,Z1817,Z1817⟩,⟨(R Z2642 u116 116),(R Z6538 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3291,Z7459,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3313,Z7510,(R u65 Z27 65)⟩,⟨(R u91 Z982 91),Z4452,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1891 101),(R Z5430 u86 86),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u52 Z2664 52),(R Z6887 u6 6),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z478,Z3613,(R Z7811 u104 104),Z478⟩,⟨Z1236,Z4668,Z1236,Z1236⟩,⟨Z2150,Z5697,Z2150,Z2150⟩,⟨Z2858,(R Z6999 u6 6),Z2858,Z2858⟩⟩,⟨⟨Z671,Z3820,Z671,Z671⟩,⟨(R u91 Z1429 91),Z5109,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2332,Z5850,Z2332,Z2332⟩,⟨(R u121 Z2974 121),Z7135,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z783,Z4172,Z783,Z783⟩,⟨(R u94 Z1636 94),Z5292,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2477,Z6194,Z2477,Z2477⟩,⟨(R u94 Z3203 94),Z7304,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3392,Z7649,(R u65 Z125 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z4520,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u101 Z1936 101),(R Z5478 u86 86),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 Z2734 101),(R (R Z6909 u6 6) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z528 27),Z3651,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1328 u30 30),Z4717,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u108 Z2198 108),Z5748,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2874,(R Z7026 u6 6),Z2874,Z2874⟩⟩,⟨⟨(R u94 Z707 94),Z3862,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1527 94),Z5153,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2376,(R Z6029 u6 6),Z2376,Z2376⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7166,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z810,Z4244,Z810,Z810⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5315 u86 86),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2552 52),Z6316,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3257,(R Z7372 u104 104),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3447,Z7676,(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u85 Z1177 85),Z4563,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1973 37),(R Z5506 u86 86),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2774,(R Z6932 u6 6),Z2774,Z2774⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3710,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1379 91),Z5043,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2260 108),Z5779,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2917 57),Z7054,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z744,Z3885,Z744,Z744⟩,⟨Z1553,Z5182,Z1553,Z1553⟩,⟨Z2414,(R Z6063 u6 6),Z2414,Z2414⟩,⟨(R u121 Z3132 121),Z7201,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4312,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1762 u66 66),Z5376,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R Z2590 u116 116),Z6456,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3274,Z7431,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u8 (R (R Z374 u4 4) u6 6) 8),Z3564,Z7760,(R u8 (R (R Z374 u4 4) u6 6) 8)⟩,⟨Z1202,Z4612,Z1202,Z1202⟩,⟨(R u121 Z2093 121),Z5575,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2815,(R Z6956 u6 6),Z2815,Z2815⟩⟩,⟨⟨Z621,Z3754,Z621,Z621⟩,⟨(R u27 Z1396 27),Z5081,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2278 37),Z5812,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2941 121),Z7089,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z765,Z4112,Z765,Z765⟩,⟨(R u91 Z1591 91),(R Z5213 u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2445,(R Z6094 u6 6),Z2445,Z2445⟩,⟨(R Z3181 u30 30),Z7256,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z4384,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨(R u52 Z1824 52),Z5404,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2648 52),Z6560,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3295,(R Z7466 u104 104),Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3317,(R Z7531 u104 104),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u52 Z1004 52),Z4468,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u101 Z1896 101),(R Z5450 u86 86),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u52 Z2668 52),(R (R Z6893 u6 6) u104 104),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z484,Z3618,Z484,Z484⟩,⟨(R (R Z1250 u72 72) u86 86),Z4677,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R u108 Z2157 108),Z5703,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2862,(R Z7004 u6 6),Z2862,Z2862⟩⟩,⟨⟨Z684,Z3824,Z684,Z684⟩,⟨(R (R Z1469 u21 21) u30 30),Z5116,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2343,Z5857,Z2343,Z2343⟩,⟨(R u121 Z2978 121),Z7140,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z787,Z4188,Z787,Z787⟩,⟨(R u94 Z1643 94),Z5299,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u57 Z2490 57),Z6234,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3214,Z7310,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3412,Z7654,(R u65 Z130 65)⟩,⟨(R (R (R Z1119 u6 6) u21 21) u30 30),Z4531,(R (R (R Z1119 u6 6) u21 21) u30 30),(R (R (R Z1119 u6 6) u21 21) u30 30)⟩,⟨(R u101 Z1940 101),(R Z5488 u86 86),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6915 u6 6),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3665,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1344 94),Z4732,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 Z2205 108),Z5752,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u52 Z2878 52),(R Z7034 u6 6),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u94 Z711 94),Z3868,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1533 94),Z5159,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2380,(R Z6034 u6 6),Z2380,Z2380⟩,⟨(R Z3075 u44 44),Z7178,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z819,Z4264,Z819,Z819⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5323 u86 86),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2557 52),Z6326,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3262,Z7385,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z300,Z3465,Z7685,Z300⟩,⟨Z1182,Z4572,Z1182,Z1182⟩,⟨(R u101 Z1997 101),Z5529,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2779,(R (R Z6938 u6 6) u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u68 Z596 68),Z3718,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1383 91),Z5057,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2264 108),Z5784,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z2929 57),Z7065,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z751,Z4056,Z751,Z751⟩,⟨(R u27 Z1560 27),Z5187,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2429,(R Z6067 u6 6),Z2429,Z2429⟩,⟨(R u121 Z3142 121),Z7209,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z896,(R Z4332 u86 86),Z896,Z896⟩,⟨Z1786,Z5380,Z1786,Z1786⟩,⟨Z2594,(R Z6464 u104 104),Z2594,Z2594⟩,⟨Z3278,(R Z7445 u104 104),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z424 1),Z3570,Z7767,(R u1 Z424 1)⟩,⟨(R u8 Z1207 8),Z4628,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2112,Z5582,Z2112,Z2112⟩,⟨Z2830,(R Z6973 u6 6),Z2830,Z2830⟩⟩,⟨⟨Z642,Z3762,Z642,Z642⟩,⟨(R u27 Z1400 27),Z5085,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2291 37),Z5816,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2945 121),Z7109,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z771,Z4124,Z771,Z771⟩,⟨(R u91 Z1598 91),(R Z5219 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2455,Z6110,Z2455,Z2455⟩,⟨Z3186,(R Z7269 u104 104),Z3186,Z3186⟩⟩,⟨⟨Z936,Z4400,Z936,Z936⟩,⟨(R u68 Z1848 68),Z5409,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u52 Z2652 52),(R Z6572 u104 104),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3300,Z7477,Z3300,Z3300⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35744 ok35744)
