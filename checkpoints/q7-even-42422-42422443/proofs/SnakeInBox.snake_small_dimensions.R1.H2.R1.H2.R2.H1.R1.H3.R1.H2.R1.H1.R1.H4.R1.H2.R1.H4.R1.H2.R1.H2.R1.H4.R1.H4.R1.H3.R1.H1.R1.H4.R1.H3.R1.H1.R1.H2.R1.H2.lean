import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s33311 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17249067233) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 878307492130979886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 9150593969139103825978) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497681093) (lf 666610815545278478) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 113261375897743) (lf 3359031) (lf 113261375897743) (lf 113261375897743)) (node (lf 59926672416781) (lf 1135030264486920288) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893165199) (lf 1112511163147206668) (lf 13893165199) (lf 13893165199)) (node (lf 7449976939) (lf 990876586591256602) (lf 7449976939) (lf 7449976939))) (node (node (lf 1261038683667218452) (lf 3408225) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1466535) (lf 9371729701549977747484) (lf 1466535) (lf 1466535)) (node (lf 15101239449) (lf 9932505108) (lf 15101239449) (lf 15101239449)) (node (lf 2056437) (lf 9445777908613570691140) (lf 2056437) (lf 2056437))) (node (node (lf 52228882915343) (lf 1008913529116033048) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592287) (lf 9298122870339612098590) (lf 4362592287) (lf 4362592287)) (node (lf 69825364418591) (lf 140750776959046) (lf 69825364418591) (lf 69825364418591)) (lf 17114816747))) (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1026927929504596020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 647235) (lf 9371981927318366765128) (lf 647235) (lf 647235)) (node (lf 9003074085041038983332) (lf 1062927584633159694) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10134659219) (lf 3440961) (lf 10134659219) (lf 10134659219)) (node (lf 11745419407) (lf 8264916047727113371672) (lf 11745419407) (lf 11745419407)) (node (lf 51132995624981) (lf 135802839924784) (lf 51132995624981) (lf 51132995624981)) (node (lf 68726792429613) (lf 1044923081459892256) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 85232590957989897410068490) (lf 3244397) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3825541145) (lf 8265042150715703230492) (lf 3825541145) (lf 3825541145)) (node (lf 6241869907) (lf 120956614574106) (lf 6241869907) (lf 6241869907)) (node (lf 8389566565) (lf 1062971565098647632) (lf 8389566565) (lf 8389566565))) (node (node (lf 8191210140627843104918) (lf 1035935127148740636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 8412616109902717845544) (lf 17114325151) (lf 17114325151)) (node (lf 70925010329693) (lf 129757942218856) (lf 70925010329693) (lf 70925010329693)) (lf 141304224719069))) (node (node (node (lf 13221601413) (lf 3408153) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 954870336271843392) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 12013748250) (lf 1925339) (lf 1925339)) (node (lf 9076843046387410583718) (lf 693635709696950292) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 99516071190675) (lf 3244363) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362477609) (lf 9297870667660967264284) (lf 4362477609) (lf 4362477609)) (node (lf 14832804037) (lf 78074720927756) (lf 14832804037) (lf 14832804037)) (node (lf 69826438291503) (lf 90165322580004) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51129237069845) (lf 3252619) (lf 51129237069845) (lf 51129237069845)) (node (lf 8254873627) (lf 8486511165991677591580) (lf 8254873627) (lf 8254873627)) (node (lf 68725718605909) (lf 11006246948) (lf 68725718605909) (lf 68725718605909)) (lf 9298276040562678857908)) (node (node (lf 6510092321) (lf 1116999920575774750) (lf 6510092321) (lf 6510092321)) (node (lf 1597507) (lf 8265006130714777223212) (lf 1597507) (lf 1597507)) (node (lf 15101321377) (lf 8117261023746805940236) (lf 15101321377) (lf 15101321377)) (lf 115457138711704186634616894))) (node (node (node (lf 122891) (lf 3309861) (lf 122891) (lf 122891)) (node (lf 127555698237604) (lf 963886881576763476) (lf 127555698237604) (lf 127555698237604)) (node (lf 14832738445) (lf 1466448) (lf 14832738445) (lf 14832738445)) (node (lf 15638257893) (lf 891794095449096212) (lf 15638257893) (lf 15638257893))) (node (node (lf 5838675991) (lf 3424599) (lf 5838675991) (lf 5838675991)) (node (lf 1098979476296319124) (lf 6862963500321660567580) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14430134471) (lf 84671925010446) (lf 14430134471) (lf 14430134471)) (node (lf 16040960233) (lf 122052099571760) (lf 16040960233) (lf 16040960233))) (node (node (lf 86322065875085) (lf 3277185) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362510365) (lf 7895981169550786134046) (lf 4362510365) (lf 4362510365)) (node (lf 139103322218709) (lf 15972810800) (lf 139103322218709) (lf 139103322218709)) (lf 16712114409)) (node (node (lf 1008911880453062808) (lf 1144021519011135528) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8412634141899923931268) (lf 7822320306140008218676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930162520133) (lf 8707745985290935238668) (lf 59930162520133) (lf 59930162520133)) (lf 70927023841345)))) (node (node (node (node (lf 286727) (lf 17249050849) (lf 286727) (lf 286727)) (node (lf 125906229436579) (lf 1008913530592428078) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259987013) (lf 9372062984415078187066) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307766132901) (lf 8117261024846317568014) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5435940877) (lf 3506487) (lf 5435940877) (lf 5435940877)) (node (lf 7315234829) (lf 1135032463510175844) (lf 7315234829) (lf 7315234829)) (node (lf 6510223439) (lf 1112477078823108628) (lf 6510223439) (lf 6510223439)) (node (lf 15906726115) (lf 891797393983979546) (lf 15906726115) (lf 15906726115))) (node (node (lf 10268893333) (lf 3539297) (lf 10268893333) (lf 10268893333)) (node (lf 2023615) (lf 9371756723147742019612) (lf 2023615) (lf 2023615)) (node (lf 16711950537) (lf 120956211920916) (lf 16711950537) (lf 16711950537)) (node (lf 2056439) (lf 1071965570347958342) (lf 2056439) (lf 2056439))) (node (node (lf 88521357615255) (lf 1135014318682636312) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341883) (lf 9372080983420424912926) (lf 8523341883) (lf 8523341883)) (node (lf 140202833862871) (lf 15838576720) (lf 140202833862871) (lf 140202833862871)) (lf 9372081034554964132026))) (node (node (node (lf 1597587) (lf 3260685) (lf 1597587) (lf 1597587)) (node (lf 6912548903) (lf 1144021519816441908) (lf 6912548903) (lf 6912548903)) (node (lf 876611) (lf 9298185950421209350228) (lf 876611) (lf 876611)) (node (lf 108203214782563847118798886) (lf 891790796914212878) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14161240211) (lf 3195205) (lf 14161240211) (lf 14161240211)) (node (lf 16040452239) (lf 8265042148516679974936) (lf 16040452239) (lf 16040452239)) (node (lf 64327672045589) (lf 1112497972765573188) (lf 64327672045589) (lf 64327672045589)) (node (lf 13429788191944845393964) (lf 8707745996286051516448) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 837756402579759250) (lf 3162479) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416622761) (lf 9298059818845317169180) (lf 12416622761) (lf 12416622761)) (node (lf 14967087323) (lf 140747824168986) (lf 14967087323) (lf 14967087323)) (lf 7852564533)) (node (node (lf 2214846493) (lf 878294296917508126) (lf 2214846493) (lf 2214846493)) (node (lf 8657575985) (lf 9298113868637915480104) (lf 8657575985) (lf 8657575985)) (node (lf 70925010329633) (lf 7305550241306580729868) (lf 70925010329633) (lf 70925010329633)) (lf 1153060609606975724))) (node (node (node (lf 882795696851353733) (lf 3522841) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 10920724719606218145828) (lf 1035935129564659776) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7315529805) (lf 16577200160) (lf 7315529805) (lf 7315529805)) (node (lf 66527500755045) (lf 7231844334202947633172) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516071190661) (lf 3178833) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482931) (lf 6862945485923151052828) (lf 1482931) (lf 1482931)) (node (lf 14295802005) (lf 90169349013516) (lf 14295802005) (lf 14295802005)) (node (lf 13503584176538181550126) (lf 8191237164420267802660) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2214830101) (lf 3449251) (lf 2214830101) (lf 2214830101)) (node (lf 1126004372998078618) (lf 8486529180390187106332) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555767837) (lf 120957285662756) (lf 53332555767837) (lf 53332555767837)) (lf 974935)) (node (node (lf 106113677910169) (lf 878297596123529256) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630403) (lf 9371810775139363586092) (lf 1630403) (lf 1630403)) (node (lf 141302345474209) (lf 720652911562194956) (lf 141302345474209) (lf 141302345474209)) (lf 141304358887615))) (node (node (node (lf 94568470126724) (lf 3457321) (lf 94568470126724) (lf 94568470126724)) (node (lf 12550774947) (lf 1117009268907638868) (lf 12550774947) (lf 12550774947)) (node (lf 5436465223) (lf 16577691740) (lf 5436465223) (lf 5436465223)) (node (lf 16712016103) (lf 999880487445594132) (lf 16712016103) (lf 16712016103))) (node (node (lf 10671562903) (lf 3195229) (lf 10671562903) (lf 10671562903)) (node (lf 466967) (lf 8412490002516081475612) (lf 466967) (lf 466967)) (node (lf 9076798001593970114710) (lf 107761669537806) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753462198504) (lf 140746078945328) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 121506840682637) (lf 138551552344075) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389140509) (lf 7379508364282998194206) (lf 8389140509) (lf 8389140509)) (node (lf 9298167940976811344076) (lf 120959433146436) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 16712016057)) (node (node (lf 15235063971) (lf 878307491996762156) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 9372062981116543303732) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731139018789) (lf 8707754992490189996044) (lf 57731139018789) (lf 57731139018789)) (lf 70926889590881)))) (node (node (node (node (lf 286739) (lf 17249018049) (lf 286739) (lf 286739)) (node (lf 99517413499013) (lf 1135014320159031342) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512069) (lf 9371909869724328706120) (lf 13490512069) (lf 13490512069)) (node (lf 134706081079493) (lf 8707583856803861233678) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 3288604685) (lf 3440955) (lf 3288604685) (lf 3288604685)) (node (lf 130303739076749) (lf 1144040762276560998) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 135800423841824) (lf 6107603027) (lf 6107603027)) (node (lf 16846282987) (lf 1071941381092147226) (lf 16846282987) (lf 16846282987))) (node (node (lf 12416393365) (lf 3539301) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 8412553052910864777244) (lf 1515577) (lf 1515577)) (node (lf 1117015867253227720) (lf 130851816718356) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2056371) (lf 9445723866517553774662) (lf 2056371) (lf 2056371))) (node (node (lf 88521357582479) (lf 878300893853155356) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575599) (lf 8486276985408123666472) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918371161194702) (lf 127558113624156) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 8658067565))) (node (node (node (lf 1409392645) (lf 3211535) (lf 1409392645) (lf 1409392645)) (node (lf 11342766215) (lf 963877535123947578) (lf 11342766215) (lf 11342766215)) (node (lf 1679555) (lf 9298276029010826690656) (lf 1679555) (lf 1679555)) (node (lf 128108608643271) (lf 999877188910710798) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 46731190542357) (lf 3342661) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941189365801) (lf 6420178592157042720796) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308438262509879316) (lf 1112510067527876678) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980484325) (lf 990879885126402080) (lf 16980484325) (lf 16980484325))) (node (node (lf 981886983952621714) (lf 3285391) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526425) (lf 9150539909450900865052) (lf 12953526425) (lf 12953526425)) (node (lf 14967070931) (lf 108862389141536) (lf 14967070931) (lf 14967070931)) (lf 16712114389)) (node (node (lf 6509830175) (lf 878304192522305566) (lf 6509830175) (lf 6509830175)) (node (lf 141300197744801) (lf 9150620980841263448104) (lf 141300197744801) (lf 141300197744801)) (node (lf 12987084341976450695248) (lf 5682263784414951669772) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 1153060609204256988))) (node (node (node (lf 4765048839) (lf 3277083) (lf 4765048839) (lf 4765048839)) (node (lf 10920940896786848227366) (lf 954873085252239432) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5167947789) (lf 974896) (lf 5167947789) (lf 5167947789)) (node (lf 66527500754985) (lf 882786895388868628) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 6641530511650192507012) (lf 3293521) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 8264898035527627112476) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 9395896332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114718415) (lf 999889283538616356) (lf 17114718415) (lf 17114718415))) (node (node (lf 6241394717) (lf 3187075) (lf 6241394717) (lf 6241394717)) (node (lf 8389140539) (lf 9150620974244193681436) (lf 8389140539) (lf 8389140539)) (node (lf 105180088500219139439820828) (lf 130852890460196) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 2023639)) (node (node (lf 123705863938201) (lf 900827139132686376) (lf 123705863938201) (lf 123705863938201)) (node (lf 55531042054213) (lf 9371909854331165917228) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 7231862344203410636812) (lf 7181492323) (lf 7181492323)) (lf 9445881521099734106334))) (node (node (node (lf 918828892453707908) (lf 3440943) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 128655344107682) (lf 1026938375871692886) (lf 128655344107682) (lf 128655344107682)) (node (lf 6375989319) (lf 15838666860) (lf 6375989319) (lf 6375989319)) (node (lf 15638241481) (lf 8560280123490093989908) (lf 15638241481) (lf 15638241481))) (node (node (lf 14429642899) (lf 3342685) (lf 14429642899) (lf 14429642899)) (node (lf 319511) (lf 9371720694350722990108) (lf 319511) (lf 319511)) (node (lf 15101255881) (lf 122055320911886) (lf 15101255881) (lf 15101255881)) (node (lf 17181819112) (lf 8117459212916736180292) (lf 17181819112) (lf 17181819112))) (node (node (lf 990879889489084556) (lf 878296495538143256) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8388976669) (lf 8264979101420431556638) (lf 8388976669) (lf 8388976669)) (node (lf 9298154428528259072156) (lf 130855037943876) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 8389615707)) (node (node (lf 55528088969251) (lf 1008913530458210348) (lf 55528088969251) (lf 55528088969251)) (node (lf 98531217785703672605851654) (lf 8486457139288823463994) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280612) (lf 999876089399083020) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 14167680482238421270592)))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 1106053) (lf 1106053)) (node (lf 6641602578041397330052) (lf 900827139937992756) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127556839325892) (lf 8486529204579442917448) (lf 127556839325892) (lf 127556839325892)) (node (lf 9003074085041039229092) (lf 78070694674446) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1204243) (lf 3326269) (lf 1204243) (lf 1204243)) (node (lf 61027123601455) (lf 8264843990133075312664) (lf 61027123601455) (lf 61027123601455)) (node (lf 14698569875) (lf 98417296932900) (lf 14698569875) (lf 14698569875)) (node (lf 1941613) (lf 7231862355198526914592) (lf 1941613) (lf 1941613))) (node (node (lf 32437673631771) (lf 3539303) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639541) (lf 9371783744745506291740) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253129368) (lf 10335158298) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389599349) (lf 9445795924111591833670) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606218076303) (lf 954870333855924252) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325087) (lf 7822257249148155150376) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918370892693662) (lf 127558247841886) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224768237))) (node (node (node (lf 4630683653) (lf 3277077) (lf 4630683653) (lf 4630683653)) (node (lf 11745419399) (lf 1116999922454822970) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 9396215820) (lf 1794255) (lf 1794255)) (node (lf 131407143526599) (lf 1152999578523009038) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83418980732527781374738436) (lf 3293511) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362477615) (lf 7895918118056491204636) (lf 4362477615) (lf 4362477615)) (node (lf 14295916741) (lf 129754385449040) (lf 14295916741) (lf 14295916741)) (node (lf 139104127590573) (lf 1071944679627030560) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2214830107) (lf 3359091) (lf 2214830107) (lf 2214830107)) (node (lf 16711622809) (lf 8412679153700431380508) (lf 16711622809) (lf 16711622809)) (node (lf 16846119067) (lf 127554087092256) (lf 16846119067) (lf 16846119067)) (lf 16980549813)) (node (node (lf 6509830173) (lf 963877533244899358) (lf 6509830173) (lf 6509830173)) (node (lf 1153027620231119008) (lf 7084387488397454164012) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101321437) (lf 8191020978444014092300) (lf 15101321437) (lf 15101321437)) (lf 70927023726655))) (node (node (node (lf 13355901063) (lf 3522847) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468516) (lf 1035937878545055816) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14832738501) (lf 13288128563) (lf 14832738501) (lf 14832738501)) (node (lf 57731139051561) (lf 7305793440084505690132) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7822230220957683957892) (lf 3490133) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 9297915703657241051164) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 129751768203276) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140203773485231) (lf 107757508788272) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6241361933) (lf 3383707) (lf 6241361933) (lf 6241361933)) (node (lf 3959791645) (lf 9372080982320913285148) (lf 3959791645) (lf 3959791645)) (node (lf 105181121531399715324264476) (lf 14764703792) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 13872528070710259515448)) (node (node (lf 1008894837821505688) (lf 1026927928699289640) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 97926681115943859833552900) (lf 9372080991117006307372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15504007331) (lf 1062926485121531916) (lf 15504007331) (lf 15504007331)) (lf 9408965512754617893054))) (node (node (node (lf 96217938911367) (lf 3424565) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941055082509) (lf 1144031966183538774) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989263) (lf 1112477078286237708) (lf 6375989263) (lf 6375989263)) (node (lf 16712016041) (lf 720660608143589402) (lf 16712016041) (lf 16712016041))) (node (node (lf 1253401) (lf 3293535) (lf 1253401) (lf 1253401)) (node (lf 1515687) (lf 8264925057125391384604) (lf 1515687) (lf 1515687)) (node (lf 14430052505) (lf 140747018862606) (lf 14430052505) (lf 14430052505)) (node (lf 958515) (lf 999906875724660804) (lf 958515) (lf 958515))) (node (node (lf 18144022454295) (lf 878307490654584856) (lf 18144022454295) (lf 18144022454295)) (node (lf 11658900736126092673052) (lf 9298059819944828796958) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 69825498701911) (lf 122059079008326) (lf 69825498701911) (lf 69825498701911)) (lf 17114833147)) (node (node (lf 55528894308389) (lf 1135014320024813612) (lf 55528894308389) (lf 55528894308389)) (node (lf 127007083520135) (lf 8265105217603160948794) (lf 127007083520135) (lf 127007083520135)) (node (lf 107598678076773038304034852) (lf 1152998479011381260) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 141304359002337))))) (node (node (node (node (node (lf 155653) (lf 17249067201) (lf 155653) (lf 155653)) (node (lf 88255274414894044026257412) (lf 900827139535339566) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466157489704943750) (lf 9298167921729048674362) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 125909316706469) (lf 8117234003248553295886) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 927837191354310790) (lf 3408183) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3020201997) (lf 1144037463741677664) (lf 3020201997) (lf 3020201997)) (node (lf 16040845519) (lf 78068748517390) (lf 16040845519) (lf 16040845519)) (node (lf 7449960547) (lf 999883785980215322) (lf 7449960547) (lf 7449960547))) (node (node (lf 1261038684137005078) (lf 3440993) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1466519) (lf 6862999529118679597084) (lf 1466519) (lf 1466519)) (node (lf 16711852233) (lf 107762072190996) (lf 16711852233) (lf 16711852233)) (node (lf 2007267) (lf 990900775847329862) (lf 2007267) (lf 2007267))) (node (node (lf 52231030431771) (lf 1026927927625547800) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523358271) (lf 9298167906335885885470) (lf 8523358271) (lf 8523358271)) (node (lf 105785658228184424664186958) (lf 14764703824) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 17114816731))) (node (node (node (lf 1335431) (lf 3178765) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 1035935128759353396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 745551) (lf 9372062992111659581512) (lf 745551) (lf 745551)) (node (lf 1892455) (lf 882783597659455502) (lf 1892455) (lf 1892455))) (node (node (lf 10403094675) (lf 3522881) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 9297933715856727310360) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 16576544816) (lf 46734814781461) (lf 46734814781461)) (node (lf 13429788191944845590604) (lf 1062937480237809696) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 102815008792731) (lf 3260781) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 8412616103305648078876) (lf 8120639529) (lf 8120639529)) (node (lf 6241869851) (lf 122056126218266) (lf 6241869851) (lf 6241869851)) (node (lf 8389566549) (lf 1071978764487606352) (lf 8389566549) (lf 8389566549))) (node (node (lf 8191210140627843072142) (lf 1116999920441557020) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1581121) (lf 8486403086197690269736) (lf 1581121) (lf 1581121)) (node (lf 53332690051105) (lf 130857722298476) (lf 53332690051105) (lf 53332690051105)) (lf 141304224653533))) (node (node (node (lf 11074183301) (lf 3424537) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 963877535526600768) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173398220994) (lf 10737836064) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9076870068535266164902) (lf 7231817312605183361044) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136283283) (lf 3260747) (lf 117110136283283) (lf 117110136283283)) (node (lf 11215908654132681343016) (lf 9371657643955939688476) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16443482325) (lf 81373255860236) (lf 16443482325) (lf 16443482325)) (node (lf 13503584176538450182222) (lf 1062939679261065252) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1946378253) (lf 3375481) (lf 1946378253) (lf 1946378253)) (node (lf 11585104751532957909018) (lf 9150593952646429409308) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 51133398294557) (lf 107763145932836) (lf 51133398294557) (lf 51133398294557)) (lf 991351)) (node (node (lf 88521357631641) (lf 1135014319085289502) (lf 88521357631641) (lf 88521357631641)) (node (lf 565315) (lf 8412580083304722071596) (lf 565315) (lf 565315)) (node (lf 141302345490593) (lf 8191048000041778364428) (lf 141302345490593) (lf 141302345490593)) (lf 115457138711701987074490430))) (node (node (node (lf 221195) (lf 3326245) (lf 221195) (lf 221195)) (node (lf 11745468579) (lf 1008922877850550356) (lf 11745468579) (lf 11745468579)) (node (lf 15906480269) (lf 974928) (lf 15906480269) (lf 15906480269)) (node (lf 136904835916005) (lf 8191246162823429537812) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5838725143) (lf 3490135) (lf 5838725143) (lf 5838725143)) (node (lf 9002839869819446395028) (lf 7084324429206577840156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038151) (lf 87970459942926) (lf 14967038151) (lf 14967038151)) (node (lf 17248936173) (lf 127550328799280) (lf 17248936173) (lf 17248936173))) (node (node (lf 121506572230797) (lf 3309953) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389140533) (lf 8264916051025648255006) (lf 8389140533) (lf 8389140533)) (node (lf 123709890928797) (lf 17180917808) (lf 123709890928797) (lf 123709890928797)) (lf 16712114361)) (node (node (lf 1335331) (lf 878297596391964716) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 8265042163909842763828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 55531981545509) (lf 891789697402585100) (lf 55531981545509) (lf 55531981545509)) (lf 70927023808609)))) (node (node (node (node (lf 548871) (lf 17249050817) (lf 548871) (lf 548871)) (node (lf 99517413531813) (lf 1026927929101942830) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874311) (lf 9371846814931498893376) (lf 57729796874311) (lf 57729796874311)) (node (lf 134705812644037) (lf 720654011073822734) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 3288604687) (lf 3522871) (lf 3288604687) (lf 3288604687)) (node (lf 11611185293) (lf 1144039662764933220) (lf 11611185293) (lf 11611185293)) (node (lf 6510223433) (lf 1112511163684077588) (lf 6510223433) (lf 6510223433)) (node (lf 16846266603) (lf 8191246166121964421146) (lf 16846266603) (lf 16846266603))) (node (node (lf 10805780631) (lf 3375461) (lf 10805780631) (lf 10805780631)) (node (lf 1368215) (lf 7084387479601361141788) (lf 1368215) (lf 1368215)) (node (lf 15101141145) (lf 122055723565076) (lf 15101141145) (lf 15101141145)) (node (lf 2023651) (lf 8191345269503022563398) (lf 2023651) (lf 2023651))) (node (node (lf 88521357615247) (lf 1144021517937393688) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228243487) (lf 6641602578033813061672) (lf 4228243487) (lf 4228243487)) (node (lf 123710025162911) (lf 15972810832) (lf 123710025162911) (lf 123710025162911)) (lf 2072701))) (node (node (node (lf 1597603) (lf 3293453) (lf 1597603) (lf 1597603)) (node (lf 6912598055) (lf 878307492936286266) (lf 6912598055) (lf 6912598055)) (node (lf 876635) (lf 9298276022413756923988) (lf 876635) (lf 876635)) (node (lf 108203214755541699262988326) (lf 8117459183229922230286) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7748434236364146507923) (lf 3227973) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 9371846792941266337816) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 107764152664132) (lf 64327135043605) (lf 64327135043605)) (node (lf 110016824868412175078228012) (lf 9445615759235775758368) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 981871590655615122) (lf 3211631) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416622745) (lf 9371846795140289593372) (lf 12416622745) (lf 12416622745)) (node (lf 14832853203) (lf 90170691190816) (lf 14832853203) (lf 14832853203)) (lf 7852433461)) (node (node (lf 35736342749209) (lf 878296495940796446) (lf 35736342749209) (lf 35736342749209)) (node (lf 8657575969) (lf 9298167911833444024360) (lf 8657575969) (lf 8657575969)) (node (lf 70925010313297) (lf 639588118269378572) (lf 70925010313297) (lf 70925010313297)) (lf 1153060609606975708))) (node (node (node (lf 1105927) (lf 3162395) (lf 1105927) (lf 1105927)) (node (lf 89464347826477860678582308) (lf 1116999922857476160) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436448781) (lf 12013830180) (lf 5436448781) (lf 5436448781)) (node (lf 57731273498697) (lf 720657309608706068) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 117110136316053) (lf 3211601) (lf 117110136316053) (lf 117110136316053)) (node (lf 1532083) (lf 7379454319987958022172) (lf 1532083) (lf 1532083)) (node (lf 16443416725) (lf 9395634188) (lf 16443416725) (lf 16443416725)) (node (lf 17114718443) (lf 8781532974780047196196) (lf 17114718443) (lf 17114718443))) (node (node (lf 51129505521685) (lf 3473785) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362559541) (lf 9150611967044938924060) (lf 4362559541) (lf 4362559541)) (node (lf 68725987057693) (lf 122056797306916) (lf 68725987057693) (lf 68725987057693)) (lf 2040055)) (node (node (lf 123705863954585) (lf 878300894658461736) (lf 123705863954585) (lf 123705863954585)) (node (lf 1728707) (lf 9371846803936382615596) (lf 1728707) (lf 1728707)) (node (lf 17248821409) (lf 8117288045344570212364) (lf 17248821409) (lf 17248821409)) (lf 141304358756543))) (node (node (node (lf 112160656171140) (lf 3506473) (lf 112160656171140) (lf 112160656171140)) (node (lf 102266259734690) (lf 1135023667417153620) (lf 102266259734690) (lf 102266259734690)) (node (lf 6376005711) (lf 16577790056) (lf 6376005711) (lf 6376005711)) (node (lf 15638257865) (lf 1071938082557263892) (lf 15638257865) (lf 15638257865))) (node (node (lf 10268893319) (lf 3244381) (lf 10268893319) (lf 10268893319)) (node (lf 516147) (lf 8486276978811053899804) (lf 516147) (lf 516147)) (node (lf 15101255893) (lf 108861181181966) (lf 15101255893) (lf 15101255893)) (node (lf 140753462198504) (lf 1062970465587003440) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 121506572181645) (lf 878287699444989976) (lf 121506572181645) (lf 121506572181645)) (node (lf 3557138461) (lf 7379535385880762466334) (lf 3557138461) (lf 3557138461)) (node (lf 8265136760400524181660) (lf 122058944790596) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9445854497302812360888)) (node (node (lf 1368227) (lf 900827139401121836) (lf 1368227) (lf 1368227)) (node (lf 56630687899719) (lf 9371846811632964010042) (lf 56630687899719) (lf 56630687899719)) (node (lf 64328745918533) (lf 8781541968785162420236) (lf 64328745918533) (lf 64328745918533)) (lf 70926889590849)))) (node (node (node (node (lf 548883) (lf 141303956119745) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 1144021519413788718) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 8486511190180933402696) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307497435301) (lf 738668407435853838) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5436088333) (lf 3522875) (lf 5436088333) (lf 5436088333)) (node (lf 129753983254668) (lf 1135043458626453624) (lf 129753983254668) (lf 129753983254668)) (node (lf 102157552558725185994768402) (lf 98417028759584) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1958123) (lf 1153006175592775706) (lf 1958123) (lf 1958123))) (node (node (lf 12416458905) (lf 3359079) (lf 12416458905) (lf 12416458905)) (node (lf 4362543157) (lf 8486340029205837201436) (lf 4362543157) (lf 4362543157)) (node (lf 1008923978503880856) (lf 140747421515796) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1859795) (lf 8707863110767084290118) (lf 1859795) (lf 1859795))) (node (node (lf 105014166282383) (lf 878304192388087836) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575583) (lf 8412526037910170271784) (lf 12953575583) (lf 12953575583)) (node (lf 8265145767599913156766) (lf 129757136912476) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 8658067549))) (node (node (node (lf 2483134469) (lf 3178773) (lf 2483134469) (lf 2483134469)) (node (lf 15503532199) (lf 1008913531397734458) (lf 15503532199) (lf 15503532199)) (node (lf 1794253) (lf 9150621013826612281444) (lf 1794253) (lf 1794253)) (node (lf 131407277777095) (lf 1044913185855504398) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46732801155093) (lf 3162439) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719405) (lf 6862900449926877265948) (lf 3288719405) (lf 3288719405)) (node (lf 12544308434414017740820) (lf 1112511167039520838) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 15906676909) (lf 999887084515360800) (lf 15906676909) (lf 15906676909))) (node (node (lf 1286173) (lf 3309935) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 9298113862040845713436) (lf 16711688377) (lf 16711688377)) (node (lf 16846151899) (lf 10738073632) (lf 16846151899) (lf 16846151899)) (lf 16712114357)) (node (node (lf 53330676293663) (lf 878307491057238046) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197695649) (lf 6862999537914772619308) (lf 141300197695649) (lf 141300197695649)) (node (lf 12987084341976450695200) (lf 666609713886167052) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2089087))) (node (node (node (lf 10134610055) (lf 3293467) (lf 10134610055) (lf 10134610055)) (node (lf 10920940896786848227364) (lf 963880284506996808) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 7315628109) (lf 2023472) (lf 7315628109) (lf 7315628109)) (node (lf 57731273269289) (lf 81369229557780) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7822122132367603810436) (lf 3342675) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339638464533) (lf 8412471988117571960860) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 120955675049996) (lf 1761367) (lf 1761367)) (node (lf 17114718383) (lf 1071946878650286116) (lf 17114718383) (lf 17114718383))) (node (node (lf 1946329101) (lf 3219847) (lf 1946329101) (lf 1946329101)) (node (lf 3959857197) (lf 9298194926834138529820) (lf 3959857197) (lf 3959857197)) (node (lf 105181121531399715726983196) (lf 13153894448) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 2039929)) (node (node (lf 123708011454621) (lf 954870334661230632) (lf 123708011454621) (lf 123708011454621)) (node (lf 97926681115943860034904130) (lf 9371954890327439704108) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15504023779) (lf 8707601870102859120652) (lf 15504023779) (lf 15504023779)) (lf 9445881521099734106302))) (node (node (node (lf 1171471) (lf 3457327) (lf 1171471) (lf 1171471)) (node (lf 128655344124066) (lf 1035945575126450262) (lf 128655344124066) (lf 128655344124066)) (node (lf 7449731143) (lf 16577822828) (lf 7449731143) (lf 7449731143)) (node (lf 15638241449) (lf 8560289130689348747284) (lf 15638241449) (lf 15638241449))) (node (node (lf 10671546503) (lf 3162463) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123072213014) (lf 6862972507520915324956) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950551) (lf 127552879132686) (lf 16711950551) (lf 16711950551)) (node (lf 17181802728) (lf 8560181070686570725444) (lf 17181802728) (lf 17181802728))) (node (node (lf 990878240020267148) (lf 878297595049787416) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11658630516849915559964) (lf 9150422816960100646942) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 9298167940976408625308) (lf 140750642741316) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 8389615675)) (node (node (lf 29140078370853) (lf 1026927928967725100) (lf 29140078370853) (lf 29140078370853)) (node (lf 113812943986823) (lf 9150539925943575281722) (lf 113812943986823) (lf 113812943986823)) (node (lf 107598382910851810972958756) (lf 1044912086343876620) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 14167680482238152835136)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855906) (lf 954870335466537012) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 647245) (lf 9150611991234194735176) (lf 647245) (lf 647245)) (node (lf 8707908163813707907236) (lf 990869989521489934) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (node (lf 61026184060943) (lf 6346436649659320827928) (lf 61026184060943) (lf 61026184060943)) (node (lf 8043744303020015894674) (lf 882795691481915428) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68726792478821) (lf 882793492458635296) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 85232590831888008332066826) (lf 3309929) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543145) (lf 7822284264148849655836) (lf 4362543145) (lf 4362543145)) (node (lf 1117015867118911640) (lf 107762474844186) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8121131109) (lf 999920069864292432) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218043535) (lf 963877533110681628) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 8264979106917989695528) (lf 17114325179) (lf 17114325179)) (node (lf 9371950412022486253726) (lf 129757271130206) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224768221))) (node (node (node (lf 4630814725) (lf 3293461) (lf 4630814725) (lf 4630814725)) (node (lf 15503581351) (lf 1135014320964337722) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 16577036300) (lf 1925327) (lf 1925327)) (node (lf 131407143297191) (lf 8191345238716696985614) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83418980840616371656237074) (lf 3490121) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737416605737) (lf 8264852999531353325596) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916693) (lf 135805524607056) (lf 14295916693) (lf 14295916693)) (node (lf 9298226494919463764140) (lf 1153009474127659040) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 51129505521691) (lf 3391859) (lf 51129505521691) (lf 51129505521691)) (node (lf 9150449853405299277976) (lf 9150548916650155622428) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9224371956933029675162) (lf 129753110380576) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16443547861)) (node (node (lf 4362346521) (lf 1008913529518686238) (lf 4362346521) (lf 4362346521)) (node (lf 140750441922720) (lf 8264979109117012951084) (lf 140750441922720) (lf 140750441922720)) (node (lf 141302345490653) (lf 5903651734897633214476) (lf 141302345490653) (lf 141302345490653)) (lf 70927023595583))) (node (node (node (lf 13356032135) (lf 3178789) (lf 13356032135) (lf 13356032135)) (node (lf 127554691580068) (lf 1117002671837872200) (lf 127554691580068) (lf 127554691580068)) (node (lf 15906480325) (lf 13289021510) (lf 15906480325) (lf 15906480325)) (node (lf 66527500509225) (lf 8117450179329202356244) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7822230220957885309060) (lf 3539285) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702322458773) (lf 9371702679952213475356) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104419007622332438) (lf 130851279847436) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140203773452463) (lf 108857020432432) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88521223397525) (lf 3408255) (lf 88521223397525) (lf 88521223397525)) (node (lf 8389091373) (lf 6862945487022662680606) (lf 8389091373) (lf 8389091373)) (node (lf 139103053766869) (lf 14898937904) (lf 139103053766869) (lf 139103053766869)) (lf 13872496543863466164280)) (node (node (lf 8265006124671624773784) (lf 1035935127954047016) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 112713432342661) (lf 8264979110216524578862) (lf 112713432342661) (lf 112713432342661)) (node (lf 8634112179769926238370) (lf 882782498147827724) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 2105473))) (node (node (node (lf 95668115988614) (lf 3473717) (lf 95668115988614) (lf 95668115988614)) (node (lf 59926672416805) (lf 1026943873429831776) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731087) (lf 135799081664524) (lf 7449731087) (lf 7449731087)) (node (lf 15638012073) (lf 8117288053041151606810) (lf 15638012073) (lf 15638012073))) (node (node (lf 10330428900450345598996) (lf 3318163) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515671) (lf 8412499009715336232988) (lf 1515671) (lf 1515671)) (node (lf 16711868569) (lf 84672327663636) (lf 16711868569) (lf 16711868569)) (node (lf 811091) (lf 1044942872669454404) (lf 811091) (lf 811091))) (node (node (lf 52229017165851) (lf 900827138058944536) (lf 52229017165851) (lf 52229017165851)) (node (lf 1564735) (lf 9371846796239801221150) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 127556637229126) (lf 53332690001951) (lf 53332690001951)) (lf 16980599019)) (node (node (lf 55528894341157) (lf 1144021519279570988) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044231) (lf 9371909862027747311674) (lf 127008023044231) (lf 127008023044231)) (node (lf 130307766132963) (lf 8191345237617185357836) (lf 130307766132963) (lf 130307766132963)) (lf 141304359002305))))) (node (node (node (node (node (lf 286725) (lf 17249050873) (lf 286725) (lf 286725)) (node (lf 88255274414894044227608580) (lf 954870335063883822) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1646665) (lf 9371954898024021098554) (lf 1646665) (lf 1646665)) (node (lf 134706081112293) (lf 5903651735997144842254) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 2214715405) (lf 3424567) (lf 2214715405) (lf 2214715405)) (node (lf 7315234853) (lf 1035953271707844708) (lf 7315234853) (lf 7315234853)) (node (lf 14966972559) (lf 98415820800014) (lf 14966972559) (lf 14966972559)) (node (lf 8255299691) (lf 882790194729222170) (lf 8255299691) (lf 8255299691))) (node (node (lf 1261038684137005076) (lf 3490145) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1564839) (lf 7084360458003596869660) (lf 1564839) (lf 1564839)) (node (lf 14295834777) (lf 108861583835156) (lf 14295834777) (lf 14295834777)) (node (lf 2007251) (lf 999907975236288582) (lf 2007251) (lf 2007251))) (node (node (lf 86441664369572614550798358) (lf 1035935126880305176) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341807) (lf 9298185920734395400222) (lf 4228341807) (lf 4228341807)) (node (lf 105784551419033653416149022) (lf 14898937936) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 17114816699))) (node (node (node (lf 1597575) (lf 3195149) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 1116999922052169780) (lf 1368103) (lf 1368103)) (node (lf 876623) (lf 9372081006510169096264) (lf 876623) (lf 876623)) (node (lf 61029942616135) (lf 8191237152325639897102) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14161191059) (lf 3547567) (lf 14161191059) (lf 14161191059)) (node (lf 12819226767) (lf 7379508360984463310872) (lf 12819226767) (lf 12819226767)) (node (lf 64327672045637) (lf 127555362160688) (lf 64327672045637) (lf 64327672045637)) (node (lf 13429788191944845590572) (lf 882793493264105504) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 102815008776339) (lf 3309933) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639513) (lf 8486403079600620503068) (lf 8120639513) (lf 8120639513)) (node (lf 8255168603) (lf 129752707727386) (lf 8255168603) (lf 8255168603)) (node (lf 8389566517) (lf 1071986461069115472) (lf 8389566517) (lf 8389566517))) (node (node (lf 8191210140077751713934) (lf 1135014318951071772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592305) (lf 9150485872852442087464) (lf 4362592305) (lf 4362592305)) (node (lf 70925010329681) (lf 140753327095916) (lf 70925010329681) (lf 70925010329681)) (lf 139104664527069))) (node (node (node (lf 13221666949) (lf 3473689) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128485) (lf 1008913531800387648) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436448837) (lf 12013797408) (lf 5436448837) (lf 5436448837)) (node (lf 9076870067985174806694) (lf 693635711844433940) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 99516339658901) (lf 3293515) (lf 99516339658901) (lf 99516339658901)) (node (lf 434227) (lf 6346436651858344083484) (lf 434227) (lf 434227)) (node (lf 14832803989) (lf 84671790792716) (lf 14832803989) (lf 14832803989)) (node (lf 13503516619794991923246) (lf 882795692287361060) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 51129237069837) (lf 3408249) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325083) (lf 9298167905236374257692) (lf 12819325083) (lf 12819325083)) (node (lf 68725718605853) (lf 108862657576996) (lf 68725718605853) (lf 68725718605853)) (lf 1040503)) (node (node (lf 106113677910173) (lf 1144021518340046878) (lf 106113677910173) (lf 106113677910173)) (node (lf 581699) (lf 9150449846254446313516) (lf 581699) (lf 581699)) (node (lf 17248821469) (lf 720652909414711308) (lf 17248821469) (lf 17248821469)) (lf 141304358985951))) (node (node (node (lf 1155085) (lf 3375401) (lf 1155085) (lf 1155085)) (node (lf 12550791341) (lf 1026937276360065108) (lf 12550791341) (lf 12550791341)) (node (lf 1062970472097415308) (lf 2023504) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 128108608659657) (lf 8560181044298291658772) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5838659591) (lf 3539287) (lf 5838659591) (lf 5838659591)) (node (lf 1098977826827436180) (lf 7822194192156302082076) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14967038103) (lf 90169483231246) (lf 14967038103) (lf 14967038103)) (node (lf 17248936169) (lf 129749620490288) (lf 17248936169) (lf 17248936169))) (node (node (lf 88521223348365) (lf 107214463729675) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362444829) (lf 9297933719155262193694) (lf 4362444829) (lf 4362444829)) (node (lf 139103322218653) (lf 108864805060676) (lf 139103322218653) (lf 139103322218653)) (lf 17249018089)) (node (node (lf 11208532131) (lf 878300894926897196) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 9298059832039456702516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930430971973) (lf 8117459182130410602508) (lf 59930430971973) (lf 59930430971973)) (lf 70927023808577)))) (node (node (node (node (lf 155659) (lf 141304224555201) (lf 155659) (lf 155659)) (node (lf 125905692598437) (lf 1035935128356700206) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874309) (lf 9298167925027583557696) (lf 57729796874309) (lf 57729796874309)) (node (lf 134705812644005) (lf 8117288046444081840142) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5436088335) (lf 3359035) (lf 5436088335) (lf 5436088335)) (node (lf 15906218149) (lf 1117019164512288870) (lf 15906218149) (lf 15906218149)) (node (lf 12396644407632502292552) (lf 98416626106394) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1941739) (lf 990876586591518746) (lf 1941739) (lf 1941739))) (node (node (lf 101715631349909) (lf 3391845) (lf 101715631349909) (lf 101715631349909)) (node (lf 2023575) (lf 7822257242551085383708) (lf 2023575) (lf 2023575)) (node (lf 16711950489) (lf 127553281785876) (lf 16711950489) (lf 16711950489)) (node (lf 2056419) (lf 8707854103567829532742) (lf 2056419) (lf 2056419))) (node (node (lf 105014166282395) (lf 878294296783290396) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341855) (lf 7379472340983537303592) (lf 8523341855) (lf 8523341855)) (node (lf 140202833862815) (lf 17180917840) (lf 140202833862815) (lf 140202833862815)) (lf 8389615709))) (node (node (node (lf 873787397950718084) (lf 3326221) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11342766243) (lf 900827140340645946) (lf 11342766243) (lf 11342766243)) (node (lf 99740291233317385855844362) (lf 9372081013107238862932) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 108203214782563847118569510) (lf 8191246159524894654478) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1220629) (lf 3260741) (lf 1220629) (lf 1220629)) (node (lf 131404458745999) (lf 6198817663272125448220) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544308438262509879364) (lf 135802840023108) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13429788191944442740780) (lf 8117459193125526880288) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 981886983952629915) (lf 3244399) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622837) (lf 8265096193911231774748) (lf 16711622837) (lf 16711622837)) (node (lf 16846135515) (lf 10737811488) (lf 16846135515) (lf 16846135515)) (lf 16980582645)) (node (node (lf 53328528793625) (lf 878297595452440606) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862469153) (lf 8486529186987256873000) (lf 70922862469153) (lf 70922862469153)) (node (lf 53332555735073) (lf 8117206980551277395980) (lf 53332555735073) (lf 53332555735073)) (lf 1153060609606910172))) (node (node (node (lf 4764852231) (lf 3195163) (lf 4764852231) (lf 4764852231)) (node (lf 10920940892388331929636) (lf 1135014321366990912) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6241755205) (lf 417840) (lf 6241755205) (lf 6241755205)) (node (lf 57731273498665) (lf 7231862348601457147924) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117110136348821) (lf 3244369) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466531) (lf 7822176177757792567324) (lf 1466531) (lf 1466531)) (node (lf 134705007206597) (lf 107761535320076) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114718439) (lf 8707755005684329529380) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214830093) (lf 3506553) (lf 2214830093) (lf 2214830093)) (node (lf 4362559533) (lf 9298185919634883772444) (lf 4362559533) (lf 4362559533)) (node (lf 68725718556701) (lf 127554355527716) (lf 68725718556701) (lf 68725718556701)) (lf 2089207)) (node (node (lf 123708011454623) (lf 878304193193394216) (lf 123708011454623) (lf 123708011454623)) (node (lf 1859779) (lf 9298113870836938735660) (lf 1859779) (lf 1859779)) (node (lf 1153045214564941984) (lf 8707583855704349605900) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 140204578824415))) (node (node (node (lf 112161729912964) (lf 3522857) (lf 112161729912964) (lf 112161729912964)) (node (lf 128654538801314) (lf 1144030866671910996) (lf 128654538801314) (lf 128654538801314)) (node (lf 7449747535) (lf 15838576691) (lf 7449747535) (lf 7449747535)) (node (lf 15638257833) (lf 1153002877057892372) (lf 15638257833) (lf 15638257833))) (node (node (lf 14429659287) (lf 3277149) (lf 14429659287) (lf 14429659287)) (node (lf 516135) (lf 9150359765465805717532) (lf 516135) (lf 516135)) (node (lf 16711868629) (lf 9530114062) (lf 16711868629) (lf 16711868629)) (node (lf 15973843176) (lf 1071978764487606320) (lf 15973843176) (lf 15973843176))) (node (node (lf 720662262378037388) (lf 878288798956634136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8389042221) (lf 7822257243650597011486) (lf 8389042221) (lf 8389042221)) (node (lf 9298167940976811344028) (lf 127556503011396) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2056315)) (node (node (lf 1859747) (lf 954870334929666092) (lf 1859747) (lf 1859747)) (node (lf 98531217821735768226848834) (lf 8265096210403906191418) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 59930162274341) (lf 9445624755439914237964) (lf 59930162274341) (lf 59930162274341)) (lf 70926889394241)))) (node (node (node (node (lf 548899) (lf 17248821441) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 878304193998700596) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012103) (lf 9298167929425630068808) (lf 15638012103) (lf 15638012103)) (node (lf 134705543946405) (lf 8191093037137563779086) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 5436219405) (lf 3277117) (lf 5436219405) (lf 5436219405)) (node (lf 1433647) (lf 1144050657881211000) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 135800424103968) (lf 14430150867) (lf 14430150867)) (node (lf 1925347) (lf 8191345245313766752282) (lf 1925347) (lf 1925347))) (node (node (lf 828750302635278484) (lf 3408231) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3825639465) (lf 9150422815860589019164) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867253227672) (lf 87971265249306) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9224480056518695862450) (lf 8781650087062056714310) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606352326799) (lf 878307490923020316) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114341567) (lf 8486313014205142695976) (lf 17114341567) (lf 17114341567)) (node (lf 9371954918371161194654) (lf 130856648556636) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 8389566557))) (node (node (node (lf 4630618117) (lf 3195157) (lf 4630618117) (lf 4630618117)) (node (lf 11745419427) (lf 1026927929907249210) (lf 11745419427) (lf 11745419427)) (node (lf 1925325) (lf 9395658764) (lf 1925325) (lf 1925325)) (node (lf 131407277777063) (lf 1062927584633421838) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 46732801187861) (lf 3211591) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622121) (lf 7379409283991684235292) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308438262509764628) (lf 1062958375723958342) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980484269) (lf 1044923081460154400) (lf 16980484269) (lf 16980484269))) (node (node (lf 18143888236565) (lf 3342703) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416524441) (lf 9371900838335818137628) (lf 12416524441) (lf 12416524441)) (node (lf 14967070875) (lf 120957017227296) (lf 14967070875) (lf 14967070875)) (lf 16980549861)) (node (node (lf 53328528777241) (lf 900827138461597726) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115624272032) (lf 7084360466799689891884) (lf 106115624272032) (lf 106115624272032)) (node (lf 12987084341976450596896) (lf 7231790286609372577804) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 70927023825007))) (node (node (node (lf 11208351879) (lf 3326235) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160357) (lf 1008916280780783688) (lf 128105521160357) (lf 128105521160357)) (node (lf 6241755149) (lf 13154803780) (lf 6241755149) (lf 6241755149)) (node (lf 66527500738633) (lf 990873288056373268) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7822230220957885309074) (lf 3391829) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557072917) (lf 8486258964412544385052) (lf 3557072917) (lf 3557072917)) (node (lf 52232641470535) (lf 122055186694156) (lf 52232641470535) (lf 52232641470535)) (node (lf 16040714415) (lf 1153011673150914596) (lf 16040714415) (lf 16040714415))) (node (node (lf 51129237020685) (lf 3416479) (lf 51129237020685) (lf 51129237020685)) (node (lf 3959857181) (lf 9298275991627431346204) (lf 3959857181) (lf 3959857181)) (node (lf 105181121531399715726917660) (lf 13288128560) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 13872528070710259515496)) (node (node (lf 123708011454617) (lf 963877533915988008) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926090784102505085681668) (lf 9298276000423524368428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772459235) (lf 882782497342357516) (lf 15772459235) (lf 15772459235)) (lf 9445881521099733975230))) (node (node (node (lf 3154370575) (lf 3309873) (lf 3154370575) (lf 3154370575)) (node (lf 1417261) (lf 1117010368419266646) (lf 1417261) (lf 1417261)) (node (lf 5302181903) (lf 15973376110) (lf 5302181903) (lf 5302181903)) (node (lf 136904835899561) (lf 720660605996105754) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429708439) (lf 3211615) (lf 14429708439) (lf 14429708439)) (node (lf 1515699) (lf 7822203199355556839452) (lf 1515699) (lf 1515699)) (node (lf 15101255833) (lf 129751902421006) (lf 15101255833) (lf 15101255833)) (node (lf 958563) (lf 8707755023276515573828) (lf 958563) (lf 958563))) (node (node (lf 990879889489035404) (lf 878300893584719896) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11658900736126495326236) (lf 9297996769550045495326) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 1826911) (lf 13288210502) (lf 1826911) (lf 1826911)) (lf 8523833435)) (node (node (lf 55528357437477) (lf 1035935128222482476) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023060679) (lf 9298113878533520130106) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678058756990325784612) (lf 1062926485121794060) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 141304359002361)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 963877534721294388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 630851) (lf 9371972920119112007752) (lf 630851) (lf 630851)) (node (lf 9003056068993060733092) (lf 999877188910448654) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5570207763) (lf 3375425) (lf 5570207763) (lf 5570207763)) (node (lf 11142112670088899641358) (lf 8264898033328603856920) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1744981) (lf 1112496871106445348) (lf 1744981) (lf 1744981)) (node (lf 59930565189677) (lf 87966299324448) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 85232590957989897477251082) (lf 3178861) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543129) (lf 9298023790048298139676) (lf 4362543129) (lf 4362543129)) (node (lf 1794139) (lf 108861986488346) (lf 1794139) (lf 1794139)) (node (lf 8121131093) (lf 1071977664975962192) (lf 8121131093) (lf 8121131093))) (node (node (lf 122608365592719) (lf 1008913529384468508) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 9297996775047603634216) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 130856782774366) (lf 1843297) (lf 1843297)) (lf 139105067180253))) (node (node (node (lf 10000375941) (lf 3326229) (lf 10000375941) (lf 10000375941)) (node (lf 15503515783) (lf 1144021520219095098) (lf 15503515783) (lf 15503515783)) (node (lf 1794243) (lf 12013649934) (lf 1794243) (lf 1794243)) (node (lf 9076870068535266394310) (lf 9445723835731228196878) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 83418980840616371454885892) (lf 3162443) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288703017) (lf 8412426952121298173980) (lf 3288703017) (lf 3288703017)) (node (lf 121510330785989) (lf 130853897093200) (lf 121510330785989) (lf 121510330785989)) (node (lf 1957999) (lf 882795691481890852) (lf 1957999) (lf 1957999))) (node (node (lf 15944730714125) (lf 3473779) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 9371909845535072895004) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 130852622024736) (lf 1810525) (lf 1810525)) (lf 16443547829)) (node (node (lf 6509830169) (lf 1026927928028200990) (lf 6509830169) (lf 6509830169)) (node (lf 1153027620231119008) (lf 7379562415175108132908) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123710025212065) (lf 7231817308207136849932) (lf 123710025212065) (lf 123710025212065)) (lf 69826438225983))) (node (node (node (lf 891803995751956615) (lf 3195173) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1044936279962468516) (lf 1135017070347386952) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13758931085) (lf 16577511494) (lf 13758931085) (lf 13758931085)) (node (lf 13282128667113555558440) (lf 8560172037099036901396) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1237015) (lf 3359063) (lf 1237015) (lf 1237015)) (node (lf 828761849185206420) (lf 6420241642551826022428) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12618104422856248573974) (lf 140746884644876) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140203773255855) (lf 1062958370958917680) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 88521223397517) (lf 3441023) (lf 88521223397517) (lf 88521223397517)) (node (lf 8389091357) (lf 9297915704756752678942) (lf 8389091357) (lf 8389091357)) (node (lf 121510733455517) (lf 15570108464) (lf 121510733455517) (lf 121510733455517)) (lf 13872528070710259417144)) (node (node (lf 1008911880453079196) (lf 1116999921246863400) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8412670172896167502018) (lf 9371846805035894243374) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 8117450174931155845132) (lf 1876069) (lf 1876069)) (lf 70927023841401))) (node (node (node (lf 113260302033030) (lf 3506485) (lf 113260302033030) (lf 113260302033030)) (node (lf 3288702989) (lf 1035951072684589152) (lf 3288702989) (lf 3288702989)) (node (lf 14966972615) (lf 1112496869495832588) (lf 14966972615) (lf 14966972615)) (node (lf 9150634525732254580904) (lf 738675006653104154) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1261025489527685140) (lf 3342687) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 2023609) (lf 9150368772665060474908) (lf 2023609) (lf 2023609)) (node (lf 15101239497) (lf 87970862596116) (lf 15101239497) (lf 15101239497)) (node (lf 111830139851395718072385586) (lf 1153029265336959044) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52229017165847) (lf 954870333587488792) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362592315) (lf 8265096195010743402526) (lf 4362592315) (lf 4362592315)) (node (lf 69825498701903) (lf 129755660517446) (lf 69825498701903) (lf 69825498701903)) (lf 16980599003)) (node (node (lf 88253503491431971867082756) (lf 878300895061114926) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489772093634) (lf 8412724206189379584058) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108474425541) (lf 5682263785514463297550) (lf 128108474425541) (lf 128108474425541)) (lf 17249067257))))) (node (node (node (node (node (lf 548869) (lf 141304224751809) (lf 548869) (lf 548869)) (node (lf 99517413499043) (lf 963877534318641198) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453701) (lf 9298276008120105762874) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307766132933) (lf 693632413309550606) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3288457229) (lf 3473719) (lf 3288457229) (lf 3288457229)) (node (lf 59926403915789) (lf 1117018065000661092) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714383) (lf 135799216144398) (lf 16040714383) (lf 16040714383)) (node (lf 16040960235) (lf 8117450182627737239578) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520954929301) (lf 3514795) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564823) (lf 7379508363183486566428) (lf 1564823) (lf 1564823)) (node (lf 16711852185) (lf 9932767252) (lf 16711852185) (lf 16711852185)) (node (lf 2007219) (lf 1062958370958999622) (lf 2007219) (lf 2007219))) (node (node (lf 86441664369572614550765582) (lf 1116999920173121560) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228341791) (lf 9298275992726942973982) (lf 4228341791) (lf 4228341791)) (node (lf 105785658228184424664121374) (lf 15570108496) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 16846119099))) (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 1135014320561684532) (lf 3154452519) (lf 3154452519)) (node (lf 647179) (lf 9298167936022699835476) (lf 647179) (lf 647179)) (node (lf 108203214782563847118798918) (lf 8560172033800502018062) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403111059) (lf 3178821) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 9150395792063801491480) (lf 16040583343) (lf 16040583343)) (node (lf 51132995510293) (lf 129754385449008) (lf 51132995510293) (lf 51132995510293)) (node (lf 13429720636300764741676) (lf 8117450185926272122912) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 120409073901723) (lf 3342701) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526453) (lf 9150485866255372320796) (lf 12953526453) (lf 12953526453)) (node (lf 6376087579) (lf 130852219371546) (lf 6376087579) (lf 6376087579)) (lf 7852564565)) (node (node (lf 1318945) (lf 1144021518205829148) (lf 1318945) (lf 1318945)) (node (lf 4362477601) (lf 9371846801737359360040) (lf 4362477601) (lf 4362477601)) (node (lf 53332689952801) (lf 7231763265011608305676) (lf 53332689952801) (lf 53332689952801)) (lf 9445872513900345131228))) (node (node (node (lf 13221798021) (lf 3490073) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999397) (lf 1026927930309902400) (lf 57728185999397) (lf 57728185999397)) (node (lf 6241787981) (lf 10738393120) (lf 6241787981) (lf 6241787981)) (node (lf 1908841) (lf 8117261028144852451348) (lf 1908841) (lf 1908841))) (node (node (lf 117108525703317) (lf 3342667) (lf 117108525703317) (lf 117108525703317)) (node (lf 483379) (lf 6420223628153316507676) (lf 483379) (lf 483379)) (node (lf 16443416773) (lf 87970325725196) (lf 16443416773) (lf 16443416773)) (node (lf 13503584176538449985582) (lf 8117450188125295378468) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 6241361947) (lf 3424633) (lf 6241361947) (lf 6241361947)) (node (lf 16845856923) (lf 9371954881531346681884) (lf 16845856923) (lf 16845856923)) (node (lf 68725987057749) (lf 11006509092) (lf 68725987057749) (lf 68725987057749)) (lf 974951)) (node (node (lf 123705863954589) (lf 878296496611885096) (lf 123705863954589) (lf 123705863954589)) (node (lf 1614019) (lf 9298023798844391161900) (lf 1614019) (lf 1614019)) (node (lf 15101304993) (lf 7231844329804901122060) (lf 15101304993) (lf 15101304993)) (lf 141304358887647))) (node (node (node (lf 81000834017453136196747268) (lf 3424553) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15772016813) (lf 1035944475614822484) (lf 15772016813) (lf 15772016813)) (node (lf 1695823) (lf 14765416540) (lf 1695823) (lf 1695823)) (node (lf 128108608659625) (lf 990873288056635412) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10268893331) (lf 3178845) (lf 10268893331) (lf 10268893331)) (node (lf 466983) (lf 8264916049926136627228) (lf 466983) (lf 466983)) (node (lf 14430036119) (lf 9529851918) (lf 14430036119) (lf 14430036119)) (node (lf 17248919785) (lf 130849266335792) (lf 17248919785) (lf 17248919785))) (node (node (lf 121506840682645) (lf 107215269134347) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389140525) (lf 9371720695450234617886) (lf 8389140525) (lf 8389140525)) (node (lf 139103053717661) (lf 13153992772) (lf 139103053717661) (lf 139103053717661)) (lf 17249018041)) (node (node (lf 1351843) (lf 878304193461829676) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 9371846808334429126708) (lf 1630279) (lf 1630279)) (node (lf 59930430971941) (lf 8191246158425383026700) (lf 59930430971941) (lf 59930430971941)) (lf 70927023611969)))) (node (node (node (node (lf 286731) (lf 17249018081) (lf 286731) (lf 286731)) (node (lf 125906229469349) (lf 1116999921649516590) (lf 125906229469349) (lf 125906229469349)) (node (lf 1477237857281687620) (lf 9371900862525073948744) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 128108474179749) (lf 8560009904213916385294) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5436219407) (lf 3391803) (lf 5436219407) (lf 5436219407)) (node (lf 15906218125) (lf 1135033563021803622) (lf 15906218125) (lf 15906218125)) (node (lf 5839167571) (lf 135800021450778) (lf 5839167571) (lf 5839167571)) (node (lf 16040943843) (lf 1044919782925271066) (lf 16040943843) (lf 16040943843))) (node (node (lf 10805780629) (lf 3457381) (lf 10805780629) (lf 10805780629)) (node (lf 9076653869361316282518) (lf 8264979100320919928860) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711753881) (lf 129752305074196) (lf 16711753881) (lf 16711753881)) (node (lf 2056403) (lf 8781641079862801956934) (lf 2056403) (lf 2056403))) (node (node (lf 122606352326811) (lf 878296495806578716) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575611) (lf 8412490009113151242280) (lf 12953575611) (lf 12953575611)) (node (lf 140202699579551) (lf 122060555403356) (lf 140202699579551) (lf 140202699579551)) (lf 70926889492573))) (node (node (node (lf 1089541) (lf 3162383) (lf 1089541) (lf 1089541)) (node (lf 11745435815) (lf 954870335869190202) (lf 11745435815) (lf 11745435815)) (node (lf 1695949) (lf 9298185957018279116896) (lf 1695949) (lf 1695949)) (node (lf 131407277777123) (lf 8707754993589701623822) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 29139004497941) (lf 3293509) (lf 29139004497941) (lf 29139004497941)) (node (lf 1071961176664227982) (lf 6346391615862070296604) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544200348022960848916) (lf 990900781685899334) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16980484331) (lf 8707755003485306273824) (lf 16980484331) (lf 16980484331))) (node (node (lf 981886983818403986) (lf 3260783) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526441) (lf 8412670146501176623132) (lf 12953526441) (lf 12953526441)) (node (lf 14832853147) (lf 107762877497376) (lf 14832853147) (lf 14832853147)) (lf 16712114405)) (node (node (lf 4362346527) (lf 878300893987373086) (lf 4362346527) (lf 4362346527)) (node (lf 96718788228421268019740704) (lf 9150611973642008690728) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010313249) (lf 8707502790911056789516) (lf 70925010313249) (lf 70925010313249)) (lf 1139548161054703836))) (node (node (node (lf 4764917767) (lf 3244315) (lf 4764917767) (lf 4764917767)) (node (lf 10920940896786378440740) (lf 1144021520621748288) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7315497029) (lf 1466416) (lf 7315497029) (lf 7315497029)) (node (lf 66527500755017) (lf 738671708118220820) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117110136283269) (lf 3260753) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466515) (lf 7895963154052764991516) (lf 1466515) (lf 1466515)) (node (lf 121510330671253) (lf 108861046964236) (lf 121510330671253) (lf 121510330671253)) (node (lf 16040911023) (lf 990882084149657636) (lf 16040911023) (lf 16040911023))) (node (node (lf 51129505521677) (lf 3539321) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362559517) (lf 9371972895929856196636) (lf 4362559517) (lf 4362559517)) (node (lf 105181121531399715726983244) (lf 129753378816036) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 2023655)) (node (node (lf 106113677893785) (lf 878307491728326696) (lf 106113677893785) (lf 106113677893785)) (node (lf 1613893) (lf 8265105209906579554348) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 738667307924226060) (lf 6913040483) (lf 6913040483)) (lf 140203773386943))) (node (node (node (lf 112161730035853) (lf 3359023) (lf 112161730035853) (lf 112161730035853)) (node (lf 128655344124076) (lf 1008923977362178134) (lf 128655344124076) (lf 128655344124076)) (node (lf 5436465167) (lf 15839158380) (lf 5436465167) (lf 5436465167)) (node (lf 16712016101) (lf 8191345242015231868948) (lf 16712016101) (lf 16712016101))) (node (node (lf 10671546515) (lf 3293533) (lf 10671546515) (lf 10671546515)) (node (lf 516119) (lf 9297933718055750565916) (lf 516119) (lf 516119)) (node (lf 14430150809) (lf 120955809267726) (lf 14430150809) (lf 14430150809)) (node (lf 17181819116) (lf 891820483728162884) (lf 17181819116) (lf 17181819116))) (node (node (lf 990879889489084564) (lf 878294296514854936) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8389042205) (lf 7896044219945569435678) (lf 8389042205) (lf 8389042205)) (node (lf 9298167940976811278492) (lf 129755526299716) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8523849851)) (node (node (lf 1351717) (lf 963877534184423468) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 8412670162993851039802) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280644) (lf 990868890010124300) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 70926620958785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9482770506747171569856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 878307492533633076) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638012101) (lf 9371954905720602493000) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041039229124) (lf 882783596853985294) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5436219425) (lf 3309885) (lf 5436219425) (lf 5436219425)) (node (lf 61026184060967) (lf 1144052856904466556) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134419) (lf 1112511164489383968) (lf 14430134419) (lf 14430134419)) (node (lf 2056427) (lf 738678303040503840) (lf 2056427) (lf 2056427))) (node (node (lf 1269787) (lf 3457383) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 9297996768450533867548) (lf 3825639449) (lf 3825639449)) (node (lf 1117010369560772760) (lf 90170288537626) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2007157) (lf 8781713137456840015942) (lf 2007157) (lf 2007157))) (node (node (lf 122608365609119) (lf 900827138327379996) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325103) (lf 9297969753449839362088) (lf 12819325103) (lf 12819325103)) (node (lf 9371954918371161129118) (lf 140752253354076) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 8389501021))) (node (node (node (lf 2483200005) (lf 3227925) (lf 2483200005) (lf 2483200005)) (node (lf 15503515811) (lf 1035935129162006586) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 12013633548) (lf 1695939) (lf 1695939)) (node (lf 128108608413863) (lf 1071934784022380558) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 83417800140907063963435012) (lf 3227975) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719401) (lf 7822131141761518780444) (lf 3288719401) (lf 3288719401)) (node (lf 14832804051) (lf 1112518863621029958) (lf 14832804051) (lf 14832804051)) (node (lf 15906480301) (lf 1062937480238071840) (lf 15906480301) (lf 15906480301))) (node (node (lf 18143888236557) (lf 3482023) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622825) (lf 8265105201110486532124) (lf 16711622825) (lf 16711622825)) (node (lf 14698569883) (lf 122056528871456) (lf 14698569883) (lf 14698569883)) (lf 16980549845)) (node (node (lf 4362346525) (lf 954870333990141982) (lf 4362346525) (lf 4362346525)) (node (lf 140750441922744) (lf 7379508371979579588652) (lf 140750441922744) (lf 140750441922744)) (node (lf 12987084341976316379168) (lf 8117234002149041668108) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 70927023726687))) (node (node (node (lf 13355835527) (lf 3473695) (lf 13355835527) (lf 13355835527)) (node (lf 101166412513444) (lf 1026930679290298440) (lf 101166412513444) (lf 101166412513444)) (node (lf 7315496973) (lf 16577495108) (lf 7315496973) (lf 7315496973)) (node (lf 66527500738601) (lf 999880487445331988) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7822230218758660702340) (lf 3473749) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568007182266614972436) (lf 9150341751067296202780) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232641372183) (lf 127552744914956) (lf 52232641372183) (lf 52232641372183)) (node (lf 131407411994799) (lf 891820483057057840) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6241361941) (lf 3359103) (lf 6241361941) (lf 6241361941)) (node (lf 8389091381) (lf 9372062967922403770396) (lf 8389091381) (lf 8389091381)) (node (lf 105181121517887267174711324) (lf 655408) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 113643749955258445950943288)) (node (node (lf 864779649745649816) (lf 1008913530189774888) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 97926681079912863791333380) (lf 9372062976718496792620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772475619) (lf 990868890009862156) (lf 15772475619) (lf 15772475619)) (lf 9445881518900173848766))) (node (node (node (lf 81605370723245044522893318) (lf 3391797) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3288703013) (lf 1135024766928781398) (lf 3288703013) (lf 3288703013)) (node (lf 7449862223) (lf 16577839214) (lf 7449862223) (lf 7449862223)) (node (lf 16712016073) (lf 7231844337501482516506) (lf 16712016073) (lf 16712016073))) (node (node (lf 7895918115861830975622) (lf 3277151) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564857) (lf 7895990175650529263644) (lf 1564857) (lf 1564857)) (node (lf 16711868617) (lf 130851414065166) (lf 16711868617) (lf 16711868617)) (node (lf 958547) (lf 990899676335702084) (lf 958547) (lf 958547))) (node (node (lf 1302559) (lf 878304192119652376) (lf 1302559) (lf 1302559)) (node (lf 11658900732827557789724) (lf 9371783745845017919518) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 69825498701915) (lf 120959567364166) (lf 69825498701915) (lf 69825498701915)) (lf 8523833403)) (node (node (lf 29139809902597) (lf 1116999921515298860) (lf 29139809902597) (lf 29139809902597)) (node (lf 118210990497927) (lf 9371900854828492554298) (lf 118210990497927) (lf 118210990497927)) (node (lf 107598678076771388835266596) (lf 1071933684510752780) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 17249067261)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 1008913530995081268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876621) (lf 9150620998433449492552) (lf 876621) (lf 876621)) (node (lf 9003074083391570215076) (lf 1044913185855242254) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812127763) (lf 3408193) (lf 1812127763) (lf 1812127763)) (node (lf 11142328850567662002214) (lf 9297915701458217795608) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 51132995625029) (lf 107764152565808) (lf 51132995625029) (lf 51132995625029)) (node (lf 68726792478765) (lf 990879885126139936) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 85232590957988797898440714) (lf 3195245) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120705081) (lf 7822320292945868685340) (lf 8120705081) (lf 8120705081)) (node (lf 6376104027) (lf 10335420442) (lf 6376104027) (lf 6376104027)) (node (lf 8121131061) (lf 1153042459476590672) (lf 8121131061) (lf 8121131061))) (node (node (lf 7010483411371519295630) (lf 1026927927893983260) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325167) (lf 9371783751342576058408) (lf 17114325167) (lf 17114325167)) (node (lf 53332690051153) (lf 140752387571806) (lf 53332690051153) (lf 53332690051153)) (lf 141304224719085))) (node (node (node (lf 11074117765) (lf 3375385) (lf 11074117765) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 900827140743299136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925315) (lf 16577052686) (lf 1925315) (lf 1925315)) (node (lf 9076870068535266394278) (lf 8707863079980758712334) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 83418980840616371656237060) (lf 3195211) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362477613) (lf 9150296715071022415900) (lf 4362477613) (lf 4362477613)) (node (lf 121510330785941) (lf 135805658841168) (lf 121510330785941) (lf 121510330785941)) (node (lf 61030076833839) (lf 891802890870849572) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1946378261) (lf 3539315) (lf 1946378261) (lf 1946378261)) (node (lf 4228341787) (lf 8412724189696705167388) (lf 4228341787) (lf 4228341787)) (node (lf 68725987057755) (lf 140748226822176) (lf 68725987057755) (lf 68725987057755)) (lf 16443416757)) (node (node (lf 53330676293657) (lf 1035935127282958366) (lf 53330676293657) (lf 53330676293657)) (node (lf 140750441873568) (lf 7822284272944942678060) (lf 140750441873568) (lf 140750441873568)) (node (lf 17248821471) (lf 693631313797922828) (lf 17248821471) (lf 17248821471)) (lf 115457138711704186634747966))) (node (node (node (lf 106507) (lf 3227941) (lf 106507) (lf 106507)) (node (lf 127555698237606) (lf 1144024269602144328) (lf 127555698237606) (lf 127555698237606)) (node (lf 15906611405) (lf 655411) (lf 15906611405) (lf 15906611405)) (node (lf 13282196222757367775272) (lf 8707745989688981749780) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 2080579607) (lf 3408215) (lf 2080579607) (lf 2080579607)) (node (lf 1098979476296319140) (lf 6641602571436743295004) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967038163) (lf 81373390077966) (lf 14967038163) (lf 14967038163)) (node (lf 9372022478413690945710) (lf 120952453726256) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 121506840682651) (lf 3506559) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362510381) (lf 6641602572536254922782) (lf 4362510381) (lf 4362510381)) (node (lf 139103053766813) (lf 15838576688) (lf 139103053766813) (lf 139103053766813)) (lf 17249018101)) (node (node (lf 1008911880453079192) (lf 1135014319756378152) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7822338331541218279556) (lf 7084387492795500675124) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139264581) (lf 8560172032700990390284) (lf 57731139264581) (lf 57731139264581)) (lf 70927023841377))) (node (node (node (lf 113261375774854) (lf 3522869) (lf 113261375774854) (lf 113261375774854)) (node (lf 7315267629) (lf 1117015865977405536) (lf 7315267629) (lf 7315267629)) (node (lf 16040714439) (lf 135799081926668) (lf 16040714439) (lf 16040714439)) (node (lf 1925227) (lf 84667764441114) (lf 1925227) (lf 1925227))) (node (node (lf 10330428900450345598996) (lf 3375457) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564851) (lf 9297942725255005323292) (lf 1564851) (lf 1564851)) (node (lf 16711950549) (lf 90169885884436) (lf 16711950549) (lf 16711950549)) (node (lf 2023669) (lf 8707854102468317904964) (lf 2023669) (lf 2023669))) (node (node (lf 52228882915351) (lf 963877532842246168) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362592303) (lf 9298113863140357341214) (lf 4362592303) (lf 4362592303)) (node (lf 69825498701855) (lf 130855172161606) (lf 69825498701855) (lf 69825498701855)) (lf 16980598971)) (node (node (lf 88255274414894044227608610) (lf 878304193596047406) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7896134315035445444742) (lf 8486511182484352008250) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108474425509) (lf 666610813397794830) (lf 128108474425509) (lf 128108474425509)) (lf 141304358969537))))))
set_option maxRecDepth 524288 in
private def p33311 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37ac04a8da89bd712243c8846d0866119c0ca80951bda40c46f54f0992723c2423b8f04927311b42358f1491ab24e446a503d831e40f2840c529209a3eec2cb507f8a6a04b283ec1ed04e540c62e19030a0f71f3c2cb4f6d88b23db283cc03f051601c283bc3cd0e2941d63499070a0e71a4c221507185163dca831c15d20c601aa837cf3b123941b619883b4a0d716842aa4925884e108c20d891d124a254447d884b1056046c0018066891312246ba506985b2035a833d02503bd41966988091199d418e219812a9fef109c2118ff6a0bf417c08e50618032416a81cc93111293a2e13f827d1bd120b644d882c891311bc2448cea9cc713042b54489891205dc235846d20ba06540c58f1520723a2c48e89511096398c6f3c0951bcd398e23384270846417c08e8147027e3c2c7978e62a0bf0cf4154869304e6008c03f505d812e34c282dc2a900fd4166294846102d616ec82bc4c50ad523a64a988e89d9b1a4c139802b08851226237846d1d9a122282ad03b003201f2829c92320a33d242aa504f8a52165a826c5290f8e16ec2cb4ecd9d9a09fc7174ecd84ea09dc13f8ecd1e2e412e15486931ee51226236846f084a106c6be86a9124624c44768489012a025c6988ceb08ce108c20d807d0102008400c805500a6333c6bf8c5b18ba40ec1568d77061e153c2aa8157093a04cc682810d01a5412639b87a8a08f05442aa5045878e1174020860f07c1410e05187b0a0831a4c139503f814640f629a812aa073109420d90391e2540ee230816900d540e613f86a8a06f1d443a685909237246c1eb48519262214281ac1e7052540ce0f38272a0631f1c2cb502f8ece1462816c1e7043940ae08784c90146011406950298d52409e80788eea04b0ec41d9830ea0470b3c166802ca0433ce43544f31a0263cc280fc6330826100280ec6d3102d21d647d8874a03706542c950198036118c0385017808a116426783dea02b117c3468442a02706440c9830ea02308a4793500f91f62492806c45d00e1166602383e28b2b166421c85948da310ec22085928d971b4436584429f331d341cd8f988fab1d343ea500b8efe1ea2804c2c9018a0cac170500785f60bdc0d250058b7a15ba463c8c708593f1645488ca92af3f144ab500392a6247a800c6791ff93ffe4ac89569ffb1d2c19b876a9ff7149c0c0811a9ff3074c1dd4ff78136046a454c95311513fd608d8ff39e76208a7f8c82d113622c27f7c8f312a2232243cc94910f122364ac888c9fdb05147214e279c4e022477d4feb8cda3f9a7f4c32904bd3f9e11986409fcb0c1c08a41379c9236d409b8e429fc717ec38a4fe181c6123c26d4f8f8e960cdc7c74fdf8e9a16243ea830709d119d63a586750ed53f763a58f8e9fb712dc38a4fd98e960cdc39686790ed53f5e33c8fa29f631cd47d84fd5865e3f4e1ca83b69fa3032c2b54fcf8e861c7479a875b11bb3f1446e487f82ae370240fc81f10fd3f363a687790fa13f2e4aa88d49f933efc0804fc785920c9c39c82e091030bcc3ad88811f8b25644a14fb986461d0c7dc4869926e21a27e1c6b50f593f0645089479292251a7dfc81d12990b9616482e49f7b02cc67f4fbb8ef21ea27dcc2510eb63ede434893712953ed6164832705c13ece35a87a89f631ac43d44faf90ee25127c4c0931f113eb61d0819e9f571ce43d548a3903e228a7d4c5d30c2d210e4a488429f4f02b407f4917926e245a7d2c74b0e5e3e7417c876a9f471d2c399832d0ed524e64aa88409043208449c86fc9f4321dc4204f9f816607e467f4f9d8ba619027cdc65307d635ea43bc95510ed3e663c287d49f2f208444082f290cf22844a48866922725644894f959a1a340c2048d049e7b0bcc79e883e9f2708ec36786429f23210c4a488a09f1f1cb43b54f8d864209440818f8b90d224dc4224f898112338a423cd571aaa101c6a9481d903a211a7c3cd47080e350a7c2c2cb0e9a1e1438a42df85920b7a171c2c905c53e0e0448cca9f030fac6b24f7f99a2021c6ab4f7d92b223727bdc7790fa53de66688ccd080e333a7bbc68d1ee53dd62e3810f02ce07827b9c1e704d93dc60f2823e907324c441c47b18a5e04aa16ec2c905b91eb63d887010f593dbe39a87af0e1a1862310c7370f5d186e1bf83af05e63cf444e45d98e9e08dc2ec863e877f186c381862087770efc17b83ba9edb059c267856a9ed7028c0954f6982d23d9e020806a9ecb1cec30b4f63866a097a7b0c1651ebf00f40354f5d89c60ffa48dc8af0cba206e40d891a9eb70a44231803f00d93d664908f57928222aa7aac305076d13763a484dc9e5f118401e816b00d522160208f2e90e30bcc4388949110910061e484009ea7010422e806c90e70cbc19a81de84c324dc439425b84b60be41304f518476174c31f4f4f889e17943534f4d864e0ee27a5c8291e9324c44764f478786113c2f6803b07ad3d16457886191f621827a1c53508853d0626c86fd11be3cfe4aa893a916725444594f3d92b222023fcc3a10ef21fe2417c951105d3cee4a8884a9e73249447d882a9e6f209c42fc94110bd241648389049e6b123c26c47f98e9a16343fc87d49e670e6c3c283489e63121c0414f2f88ba0f82796c38103660eba36dc74d0db63cae11d86449e5308cc31f4f278b9e18a23aac7430ea92a9e189831d154d) (ReplayFast.packedGroup 6 0x3cca210ca45149e1f8c525441b8072108c210841b094e155c1ea88ed91da24c44564dc39c9637ec0a38dc29c97050c0ac8e949c6f062c8214e31867a41026e5c7970d513706152830e86930b2c1cc83489b7736ec0a6813902a237026ddcdcb02b2051c6dd4dcb9b96050c73d4dc9884a108c20d87971b9138b638686910c821b7a715c2cb06913036349826c884f16bc6064339867211d4234842719d9381e0b2810f03b138061458f529be70a2c492c1e704e1109e213833908e211a449281951b0936fe0ee81d906620eda492c339124a36fa6f6c0f9016d37a62dc90569b93414c3544dab8ece205a49dc2930552225634990328b7724ec37e4427867237cc19c84691b1216ec19c847508d2109c44a8cec963b00f40b080a301b122566d584690332225409c81511d1922561d3827f08d2119c2128423083636fc58e86a9124624c444a88ed06ea360c2aa85af067a363463287c705521a4c6e44dbf88e611a46c54dab88ea11a46df8dab19d9372636f82730dca07b40f586409b7f04cc09c814902a23a3481f8e669b57119c1d3827f08e611a4212841b1b1636fc3548923126222546d54dbf88d22c763cb8d829097008c10e442784fe16ec19c847308ea11a42338427084a108c20d8eb11c163ae43cb86a9123a25444258b1d02ee066473c814720bd36ae1ba833d190932c60988c87804201f2642c2a90d2637b258ec33908d2119c23a8e0b08e622ac75c492588ce22ae15480808b770ce423884691b0a16e419c847308ea11c42348467084a106c2dd83bb115611844928e311c6e38d47058e390a5209fc1d387910d52247449189511262212c44a8cb102ee2c740998139029215bc2b58e071c021cdc05187a90efe04ba58ec47108d211d4718852908e638dc6428c8708c2119c1ba833d1b562c747034dab88e211a423a8e310a5211cc71b846108ce3fdc700869302d626542214cb18a5211842cb8cb106ea04cc2b7856b0e6e4202658c461067a1b4c766492588e211a44928d84963b058c58e8995025e15ac22180a90e6e3792492c92508d23622492c52911561184239846908ce109420d827f196236ac354891d12462544498884b112a24940bb81991b7e3cbc6e44dbf874e11842338375067a3cbc6f8847308d23a447fb8e6a924b165c040807d124a362a6d5c4690f223632658c27f115611cc2348467084a106c75d8eb90f221aa448e8951109636ac0bb81991cf23cbc6584dab8a5211842cb808100fa249636c8e2c915711a469984691b5516ee19c847308ea11c42348467115632e47908e351e4a3adc294904d033a06640488df508c216ec3cd83491be122ae19c847308ea11c42348467084a106c13f88ab0d52247449189511262212c44a892508c236fc6438c851c6238dc7058529209a0e9c0bb90591c0205247fb83751c0e0cf40b1812f0ade00a405487a11bd136fe6df8df29bef122438a4df388d211c46c24dbf88c2106c212827f0d52248c4988895123a2544425847308d2119c2948dbf074e362c826819920b237241ba833d1be30aa47664dc9827205247224dbf88e611a42338eb9209a05dc0cc8e7920b232c6725813f1fed249619c847508d232c44928df0996311c42348dbe924b0ce413f841b084a22ac3548cb108d2119c8268177033224946d5c09119a124966e48e7902862492658c47308d237ca455c33908e611d4238846908ce1e2c4558461196238c471b85291c5532c6455878b067211c42348d8508c211cc23484670b76362a455c78b04fe0ce4239847508e211a44558df71c6236ac71b8e0b0a5205342b486e5098238cc6588e229bef0ce4455878b08e611c42348dbf08ce16ec6f9ce8b1bed22ae23a8469115637c66d580911c1522ae2388469115636fe6f880911d6522ae22c827f08e611a42338427084a108c210841b1d4a37246fb8ddb209a05dc0cc86e51b7e37cc09c84090bca3d3c48e892112a2250442588ab0236000c1eb4ea588b209fc239846908ce3a2c82681990dca02447528e791d6a050c6584e8b81223ae2716c025088537ae2a88de791d2232a6d4c199207d247e48f8953119516ee826819d0b7520d64a98834996b0c1c1da4cb1884e109420d80351e9e3ce40334837928220da481c947120525264258951114d23864a488e0995f079c10f4489879a1a5422143399aea1224233846f08da11ac6d48de71d160ce404b8e2c867337ac3c58195010201f402a8053195e1e5c65b8cb51e2e0ce478c4caf832a32bc6588f0f1e220ce681282ad0b861f1c40b81df06720c3a745cf0b0f2e3c4a716ceaf0f2e3ab26d4c46b08de36a4244878b08ce118482e81691c5e3c247169061207538be29490049c5741343e3856f0ad216440b180f5033e0e4c27688169bd3379422145bb8a5216ec3e385690b221d4424a84ed0986205c37283b505ea0be46f28443079a190415486de9bcb1a4434787149b5312246d48de5012a37a26f5c7910f263c326f4cf070f2e3c0a6f3ce2f0f2e38aa6f2cde90f2e37926d4c48920ca36a46f58de69bdb09cc01180829bd73a2c3c584270846106c29485bd0ade15a4099816702be12746f68de31cc23a24018809b1bd6019a6f6c095199d37ae411882712a225044258837023e0d5c05e4da99b52379e6ba846b1bcd36a68328d751b5202546f44da988de)) (q (ReplayFast.packedGroup 6 0x198436f50fb80b60c3a87cc4df093543de0f685daa1eb09b4138822f21e70e5c1574e2d88fe38b2878c607110943be2318291007e01c2876c28f00dd43ae0c08950a1d3034439f80d2a1cf1dfc1a450e5898a0352871c5c90add4386239862507d9437e7f883d68d131a2c3448714a1bb034406990db8e7e0b7a86cc73d05c9435e32a8ad6a1ab0aa413950d38bba0f5a868c8bd11e9433e1e3845b0885433629c8347025d37f622d8dfca197009c10e4dfd8c2637f278acf1505c1036e26983ee81ab036c00d80d4a19314b42978e2aa18f044c0f050c58316020a704c7a50f3a3b347048714a187062c82645fb88be18142fd8ecd0ade15ac3ce8fdaa11304f484450c1851e01b285bc44d216d42fe47a8584a17b120403f50bb881242e282dc48720b5131e14684c6a17317a41eb50b7894e0f5285ac3290e7e0b82859c0470c260f92858c39b0f0a1f627f1c6051fc542be2e9863e918317c448688c0a15b01f4029830ea15713241f250a9a11a09c2853c851085942962918099023d428e2428596a143149c84fc8c710aa046a263c04708b6184c1f2868d03ce425c110821d0652425225cc4b9098e1c5284ec51f0aa1426e45988a6a1330e5c715509788b6184435d873707c9425606682e0a1271cdc3d550918f8e1642756c5cb1d59423e04d8141023542363c38348a11703bc079802ca113026c08d508782d2118403750858b96076234fc4530f1e1ab234dc4a70072114c4278f3b1eae239c249869b0aad1a76253803908a61a7c34e855711da124a319c63307f9420e45390818a46221a455c48711553d0e2418f42a0fb38ac74a507b806e081405e85dd093a0f92832c4530f1e1aa2830c4e307f9416601f9058a0bf2074081505d91ce15422a2c4530a89416614580689ecf11747b35057882a10022ffc1e90bfd414e2e58518a09b056c7b5504383ca00b281fc15b1fed40d6291811ca06305540188066a03f01141f24f358d5210ac2aa494182b63cd230ac6030c2a1c5226ac5351281124e25383d8813b128426a809d0925151680188bd0a8a1aa27fbc0431fed406e49986c4a0233cec291811b0026221a7fdc5231feb026c08f4feb8c4a0fc245cc3f10d8a24cc45c4fe788b2011426783e48c5f149c4a8410d820e043418745ff8bfe18bc2ed4fe1890e02027aec48100ae020a79ac0a301a53c9e295852d0c061c5275cc693208240d41374e378d020a6c3634e2d8c6610024b1c48100ae01f24b0c33d12b3121c642491b8786246a4aac4832101254e3848e2c92a300c47fa4941890640c249fc48320f524f63a48fe09273018c7fd49378e8e4042498c47d1eb924a63a38f268c571d1c315462d8e8e18b2313c7470c4d18a63a3862887ab0f0c1ea43d987860f621e9c3c307a50f5e1e183d686870b1c1a144d98e921362487c7491e691d663a187588ebb1d0c3ae47578e861d5a3adc7430eb5136e3a484da8f831d143e047c38e8a1f0a3dfc7450f7d04860318120823f018c08f411d80c604721f6c3c507d90fc61e283f08237018c08d42d7858a0b5a03bc06100ed0fbe1e283ee80cf017c033490782b638da452ceb908d224e244dc47f203d224e452889290db22944364859914a2162424c8a51091226644d889890c7226c43148559136215241ec89b107922f64a988bc90bb254c42e48e3920e238a46cc90711b122ee48388ba921b24dc48745bb92aa16ea47dc9551219223e4aa888e90df256443748f391f6258a44bc8fb112d234e4988960802f250400b48b7928222da443c951110d23164a889289187254447946fd927e1bf2460c93d0df9124e4698492885b230c21648bf918210b245ec8bf08592226462842c910f22f421642f391120bca40cc88705e5005e40c80169e23113c7884fa58e9e3f9a7bdc74f1fd519d63a68f7a866f0cdc33a4599878e16627c9c74f1f25198e3318fa49f3b1d3c7ce4fd590063f527a8c74f1ea1100e1e4840287fb0f241fe47d18e9a1f42553c31f154d1f663a687d88fa71d343e9449b8796126a3b5c74b0ed50f7e1e383de8faf1d343eb40ab859e02aa170c2c905c119063a786409e571d3c79546458e9e191231ec74f0c793ca63a78f288c7f1d3c31f46438e9e190a1ffc3c907fd176e1e685da87bb0f1c1ee43e5878e0f921f1c3c707c50f861e383e089d31d442744f69878e3da2155c48705553f664028fd89eef0a347bb4885878e221280bc6c70b0e401649788f7926223da7fac05f027a026c7fa806684d3009c134812e9fef0c3c08682d901a13da60238459099a18541f24f3f8b8e398a79cc47f08853b362968ecc9e670f2420890169cc711647314f25885e10e42b5493391f624ca305c5fd0c161c52790c459078e13041f24f198f6e1b1a78bc4850a5216f480d4f15808608720f1c1e320813c4e34086c69e230f5c787cf590d4d3c3622c8f689e171cd43d448838f2e1552111c2f30dfa3cfc441421b8446007410d42ab80aa0aac03f4f098e6a1eba781c32706620342766c52b0e293ae6784847108e63c8a757d0270d55222e17988a511153ab63b2851a909b254c4264ea58516412a73ccea5028e054473c4ea59d6204e47464e958d2a41f2745c18b115520964a988249c97083412d4e098796110a6fec3c7008e0f826fdcdfb028e055c6fe4dfb9c0604fc70444238596) (ReplayFast.packedGroup 6 0xc32356cd071b12254468f430d861a1a962b68169241d0c362af8f670619039e07580e70059107e352841f0d590c3690587a10dca157c3d1852b0a5a14bc2948441086610e490983e52422185418683091c6a202c1549206a4271e8c296852f088200740239213242b0a4c1365213854e0a4c7158270a42318640f685d30fee0a4c36f8271054e38aa907cec301de14b4297856d23fe073c906d01d0dc63ae2905c70705963c141548c3d18c2023c62752098d9e2e82744c4051d121b3c2004ec381de043c7615207834a0772761c0ef0a0e2014297852d088210e42b681691d8532ee65d92059d12359a901c2a3054e0c3a900c617051a18728ffc4232356205a8fac24505aa08128d9d1f519a2023c8d951fd889e179420683d6a3eb021c8d94da79bb6023c6d351f39e8a0812854c7510e961452077c0ef02d211040b384390a5e14b4761cec31eff46cc730ce611efd3c1671a91f49d870aa403f80190046015c02a826d2082108c71586df05ee1b8c3728f9d0526190412f821f0e060b82077c0ef0dc647ca71ac44108721d3c3a686de9beb1cfc1714dd39ba636be6ec8daf011e37d26e9cdd31c433b940448e209ba702540438e34842b09f41418ec281e709dc6e940ef83b2085485481e10a5e14a4219843d076201ac0d280f301de00b40f38f04a1530764297852908824234138826f059a07b415381a5061a47f210ac52f03b2110400e8215215147f676687a1098615b2674cce9011e354a10ad1fd042a1b8c8ff86e5077d47fe7868292a3fb00740ec852f0a521104846904103c20a9c367880b034a43dc2b68303061a47ee2618ecca273207c37e50eb9ffe23fa7c1c309073a47d230dc2b5044e186a4a8c45712a132ee206840919753c163718292809b013423a80769ddf10246ba4e89881a102c6b24e61811e3e0a711c0871c4538a601c91c69bc71c7c89c4cbb9d12378c7308eef1e0a38a422890ea996f32dc2058cbaa3f311042198071003a09c28fbc44104ea09c40f3827f05120a146e751f5a0823a541668ecca2c7010c06a80d30592458a1fac4e907ea146a8f9c52d0a5e10e415491f3211a3ae4820801d207547ce0ed91ab190947c6340846d110d47be14086a8a3db05dc2c951eb80ae24c28f4c51f08d622f22b9c04d07e115b62b684330ae5479e1a283470fa547963bf8ba2a3c7006c0354935905a24d2810c4572042019a8f0c15f0f61477e02683eea3bb11840b490eca3b73fec8ecc0bd06ae155a8ebc7970aad423e291908ea3ab1a3413851d3851e3d4a8e8c8ed0aad23c644c88f0a39f215447851cd9046019a8e5c3d511da15428e4c4631ebd471e22283d490cf0c6c43351c585ae3e8408051c38452193412751c1843208743378fa2a37f1c6c3aa51bd8d9e46ee11d863ea373196c7dc486784a2219c1d751b78ef61df42215101808a104488051b58c9224a28d9ccc119ce025467642ad855a064c04051b1878e116422151af88c205a42b551ad8e3e1d6a8d5c38f1c5546a60e983b8a17b015c85e51a78ede1efa60fc7f7073e1b4c33a4c1b8e3a03fc7df875898331ce43bf8e2b05ee0e5c7bb82de974b02cc07f4ba382460d225d0cc19174a2e8c3248ba09833306c32b86511831306e60f864d18354696235848d1fde160a8d1c7790fa941ae28f906aa34314a42418442a33f3b343ce85689e43011c790519d8b3e12328cdc77f04e146661d087d8a32f16ac246516f8b8a45ba8cac78b0ad145f60ae917ca327244c31451918ad615cc28e878b231f221c48e86a8a31b21a443d512ba2563daa8c5c15f231314bc2b55187888215aa8c2c03d02d601c28c1c1611ed54606297812ea2ff044c085830ea2fb063c0ec5091890642428bdcf490a9d45e60ad818f1ed545de0c581d8a2eb012c8b9c485032a01f28b8c8871191218e4318926a2df1e8c2b44f218c263c828b6c4850b2545ae29188bca2d317042c950a1813642828b3c8cd0919428e0ca90a29e230f0c7884f438d263d0a8b2c49d07a944fe39e913ea1ab1a4c86a516381420c3a8b0d01b1111457e231806aa2bb429c08f50d1a1a216128adc77f1c55455613d9154a2b3132420b83dea2af177444250c188c643028aac681229644728a9c03d08c601b28a8c19b00f9453e2998697088545362998531224d452e8078888a293121403e51478a66110a8a2c03b0bda0f628a1c4e707fd450601e816100d537a6294816b1bd144fe10982dea27b05847b351218992448289dc46102c601aa84ec44d094e42dc476909ca2730c643ab4f118bca3c4289bc44f07a944d62b7856b0e6e1dec38a5133882a38b2898c3c9082a24c2897c09b221544b63c2839b0fa544ae1cc812ea16f00e485b51298a7214dc893c6010c221c52892cf49085942fe42690bea2471304890c41107bd447e23b86c4a23b17b488c511b8b7215a288cc6810d4d445e39a8618a22b11dc443511386560b8286fd0df00cd20f641e88f0a223079c146821c9b830a846e0509d8b4642722fec3df07c217f425c510f8132004406c910d85a2080a104c2090059224e44986fca21705ec834c527023504460889068a213014c02a830ea20f011c21985390a6e18541f24feb88e63faa882c6890885235e48688d689b3123c26c84b11f96237a881c0452203116c26483dea1ff3e5c4328250a1fb))) (q (q (ReplayFast.packedGroup 6 0x66c27280a1021203da95ecd8f23d635da95dc46d09194ae66838d1f225e361295bc46b256b149c44352b3859e0b2c097524f890a066403e4c8780ce493c1b947b182be062c64387b0a13309c484c826c9833088460c86baa56312140ca8080a55f007c0158218a55b028c09852ab885e10ec35d52a98e7a0b7a92ec7010e1a1872856d013215948763a880f5061d3c6623b8f18a177103485d51f5851248728f7c03723e9186e18d861aa38b0c5c8e245fd882e17f2808c0632021157e22b91ee86d70dac2af411f827a047a8f8c44923e1306e1928c1aa32f11b48cb469b88561a6a34ec42b0d3902761e2809c9f071c6c7c140ef8b9203ba8d4c32723514476227911c892700e42494df1890e37c2198c393066149661c1925c8ae711d42b9521f8712496290bc64d242d46b638f921ea2b301148ac5145889e45128c4c31923590ab624382aca1f314c487c4de988c237a2890c045224140c622a903089ab063c26a4ffb82823fea49bc64d126d3c3e2278f0f07ad0676242819d073e020a8c2c461230924963468924a1ef01048c4501d88ba407234ac69521ed32de1958cb68d1f1ce480445ff8d1e17fa19bc72f066d3c564a483d684373c5410d4e358a5e38d2953c4091fd54a96297815f0add4a8e3c58570a543147c2c24f298e7a185a498c3c91261199e2e986671e514a7e2de856a8b33183c2cc500d8082403294ec3a706e5447613d911ca23714a488d50bb888a11b485d929b9f8a123284ec14b21394a66304821ca52f189448d5295825610e403e529388ee4582948c45f0ad54a3e060802ca51b138c20a8632a517015c899528980ae44c2943c44320ef0f2c83b528588c246140b5803d014614bc58e80d30ae21ce4195828b05bd44be09a912ea50705846d4528180ae3fa293fc3c50a3e11c4443527d8b1a1f5293dc5dd07b942ae02290aaa2f314d48bc52798c0e2b7a93bc52f02be3cfa891c68d04d942ce22d90b2a11b11648914bc388c22f0a093c127211949d62718512a22b147c88a527388163faa198c1c90661483e2cf91f111ce483a938c0a30251410e1e4805b2085186630e845b0c311b7627285928db31b6436e8442a22715ec17440cb8e7e032c889526f8e36195c936c3230ead49ae1928950a4d3131417052578712495a933c50701a1499607080fea4c70c9c930c73905bd05b6062816ca3ef1c7c8fb525f873e1f5a92ec7e124b71dbc3e04f919f2203f292cc7770f810b8e194873d041e0b8a92bc7770afe1f0292ac3930771494e19682e0a4a30cb439982dea49f40e4414524d8e7e03347da524b88ae019a924cf57117d1ffe19987ff1fa5491e0c5815d20c601ac010842f00f9401636490050b05378613e8de0a48b058c0384c85990a1d5a921c4e30b21490604f80df023548fe21f86dea3d70f248f5523d807e48ee145806ca44f0ea491352398902015c4b183ff02ee134c2c2430b8616095a91bc485032a415291ac32b05b9161e02b88d10b0e24cc21586c2a0c311f483051e9888e47a2919cde70aa948c633883bea45f0a0c0335171a2e21232916c7332011212e00c884a9d2b008c2ec8400891318f4321870d1d2a122418285351c5548ae2e9863ca45303e42ce81dea44f1e4c1ba5225814e0624095522386520b72910c0571c59405e03e807f02ee0a5480b45878902234446489331186161c2c1817709a6020c20182950c461b2290fc31905ad48763cb86812041486e2368445216e3f148cb5219858e0e1c44552178452484e2e7862a924b0a3449248c18d021a14460521182a2168c907c51f08a6220a906c451006a0f5256fc41709822b7a8f6c4d323d9482e0f3826aa41301f40ef805300aa4092903d17f03bd47fe3308f50a3f3062c4b1516f832a258a7f4c3c9082224c2119c21d044208cc7f446f788be45ba25ac529202912be25a86f7095d2e9618b8ba485d3038c48741058a8e1c8c25a40fd820a0ba407e51f786321d62829c76520a543ee02c90faa31311741ef4bc382c646225dfcbbf07a22f0a8efc94f0eb54636294847d0b21407602083e49fe7009c00e80d69fcb092c7d7cfb70eb532be65782929f0719543ad4ec387563b0a79cc48f09613c168c682d69d870ea47514e898cae3ee271ac3c91e71088e2e782229beb015c24083fe9bb3038c26c463388fe18ca198c331077132ee3ad8c8591f62512635c1f503f20de25efc3311fca0ee25dccfaf05ad2ece22c83e495c711d48ef4adf88b20f724a8c71d0eb11c2e2b087370f4d1a962c683a10fad185630a804707c90dae1b2836b06b22f7a186c30d0abe2b7c1a58ae28abf0c341a783551769047e04d8031023e3fcc033430d95c22ecc1b08bb8834b08546ec40ef861a202c077830d0f4206942af81dc8abb15ec26c41a58a5e14a48468f831e0a0aa407481a4861b0c349058ec301de14b4297843308721a942ae8e35190a41e48ff91f9051e25440358019003a410415182571976042c28290250e16187c3728c6b24123a246324cbb89861a924a8c4331d861a942ae8c850a5e14b48ff901d12a132de0658df4990b1b8c3728ec30a5e14b48ff8eb90d9e0a8c077920d0872072464286a509de0c3490584c5021614147b1902507fa1c2c7b28c6b1d7214bc294851d241232dc8fb8cba9c6b044c0774951a0820074035430d8982) (ReplayFast.packedGroup 6 0x18d631a848ca5e71a0496548d391a622ba978c6812143018c850509f8136427a976c39307694b662cf9050a1a317b486852d5837a1232965c03b0bda09ec787529d9f6e093a911c20b24454a1641b80b6a44300ec85c518f81d20c3a8c1c02d01423702868c6811e1d420601d82451235066e23585a70919052e2c78816801b00340928c65080e3172092c481259500360a58c610336052c00688ad1e92229c79d88af201e04947778d571b12420433390d11be3225c8078d331a8e17b413d8df11b06463c20f4df1a306347c2308de90a5237c4683833d026a0b5494e51838552121c0cc8080a1a3225c6998d471b0a0dcc95c8f2f25dd0dce13d83a72422360c230852f25a237c4683833d02920b541b950819b12113c80783c31d4a3e1e6ba8d8b0d0211cc7c38d1f1dd2018c8408d829f0f4bb46c18cb184fe372a361c485033232c2213d2ed1b0504960cd814b001a229c457900f084e04946c48481080a015c20086312442188c1ff83c90786113c7c38e9d1dce3b0434085ed226213847708477256a1b0c73f4f87880a488433341258902101402b84010c620ffc89884e709c20492213c14b001a22bc8078d571b12109c1cc86679a8e44746c544278902101402b8401079e08cc0cdccd10297101c0cd800f25b104ee96a8d38801b0034630800f989e025c622400d8cce003c8688cd11b1200342278d57079e35d4699814b1f0e45142f6827b093a417468f80632306360c291813b06720e9c3cb91551b164a143728d831a6636343d683bb084d4a162ce85bf0aaa3634477900f0d3d463e3c786e51b19460e13d85b908c237a4294856b0ad2341c099878b074e0b541bc90fda072248c20f505d893a066429a91831a0e129c6c185b91785052e6c4844f0786052c68f80631dd2360c291833904fe1e5c75288999b160eb6340918e829700fc22781990a6a460c68392ed1b06124c0a585dd04fe0e9c3cb81e705163a941108d8b05a21a040f1c3790d522264493400d9aae0f3c00683ad1aea3e1c6998d850bda09ec8868d8b03c63cbc6c192110f2e2c7647788d3a01e107a0f1cd1f04f617b401d92b91a0e214c09a8861112e0aa41d382d506e6080c19e81e2875b355c1e78d751f0e34cc6c291450bda12741d68d07007a028c0b08b1d01a60cac9428d83255249840a8879716990eb624e827b0bda34cc2538d8308c2058c2978bc30ae216742e2878b1b1a0eb420f892311a61fc43d987b71b16121c154869320e643f41dd8a46801b113c6ab83c31d4a22940068d331b0a347c6c580630a4e1a0444388c711ce215495c905d25df48446c1505d88c205ac83c400d889e35d46998d851b161a040068d0725a24bac6c1400d8d0200fc227803925da360c28f85a320ba129c249814b001a15442ee88eb03ce0a2c41b822105a202f2976c03f22754bae13f8888a5a31314942524588c24912853c0630a4e429a91ec0630a4e45561e19154a0bb49fc28f85a30296129c82e50d1801e101c0cd4ee988c248f231ad1f11191066e0cd80971aa916a631a8f70801f199c02b92d919a244c46c48481080a015c20086310c460ffc269922107920f0c227800f1d3a3b84773868108ee139c27081251d8245142f6849d0d8639fc031817b0a4e231c21690d110aa23dc76f912f0b0a1184729859d0b5205ac2b592d11dd11b0e14286c2a5bb403c35546c388ee1a043538889123a3b7c46292dd0d861edc774400f801e3612973c06325cd4ba60bd85270b09003e240840500ae1004318862307fe48841e484e709c204946c5800f221944d60318527214e44ba886c4770d02113c1e18d471a3e4474814d2b51239003e2279135001d222690887972051003e23b8681089e0f0c6a38d83007645142f6827b223a147c253849d1242403c4448d0710be003c8868b1ca26b11dc340846125ba058c2978443226a13ac2b8878b04fe1aa448e88c50d861edc6c652e78a4e4582971c0a302c2034a96ec46102c614bc96e50d18a3e168c86852b580c64ad296cc6670902101402b84010c62188c1ff9221088a4b7c96c8d5f1ac211b4340913109ce13840928d410bda42f414a86c51256400c14286a6824b015c1e4828b007e079c092802d1b82095410e82190c1a0b6438a80ab0d2e4b8a96cc40525b24b9604b8d3aa5b3015c898922100ae12041ff840125ca188c273868108da111404b92e725b234aa973c681051600fc0f38125052a370436282551256087480185dd04fe1a9a092c05707920a2c01f81e7024a00b2972c0971a794b8e145803f03ce37cc12a8347043a183438a52e18bda09ec35352df9996025c66352dd8b8a4b6e89a8442a5b3447448e88c50d8a0a5485e52d3a5a6447296bd0032239199e6bd83990dd908ce145803f03ce412c11985d30cce185c39e821887330aa485e41259eba09ac1cc8125034135ee6bd8eef9dde361a6bdc40d080e35ea96ac0971ab938d62308e34a5a71b14462891ca5a347ec3d08ecca3f715bc8fd856ca59f36242068da08413085c10450cb8036432a956c175255a05c2966cf4b00cd45460299150a5971d3c3a8805708054b260c5812ca58f050c0a98cfa9fe3019c7f883d4a58b148c28f8d22929342dc4a4908ea58711b42348d7e9b3f167c2d58d9ea58342dc7f89030a57f34fc2d58d348337101c69840f780a6)) (q (ReplayFast.packedGroup 6 0x333c7148cc500c6149c04d812122fe0ab466d868123e208cc21688c9116a214424683ef0af6212e09f811a82433ba402a80530002171c61b8c3b0242404c18781df055a0ec437741218002336466180390dba335477480211c523314293806300ae333c029846b0b8e0f0c0908cdb0d024bec8f88cd7114e212a714c18b23c1212e3b4825505ee012c01180190072111471483d7093a177428a821f1096134c274832704ea0fbc38788b50fb2400c35486ef1c631e2c40b412180ae333c025802319aa11ac2e38445090e1ec4662852701363cc44538f571e7622cc46683ef091a15ec09082a91c613cc617b805700a600e466c84451c5247f41eb849d19ae177412a87691096145449d84e90e1e38aa774c00119b2330c01c86dd19aa171c61b8c3b20b6336c3408f311dd2044c0858dc09dd300042e38cc319b200e436e8cd520b6336c3408f3108d611141e18ee91e8212748e388a7256a33140c5815f03b13d067a0807d03b210bc21c815f0ad233143c580630a4e09fc1d64f41986e30ec0c88dc09dd300042e38cc319b200e436e8cd520b6336c3408f31052a3ba466b846b088a0f0c17d82f905ee1da47c38e291e82127420a851a9f0f0be417d8c37187622bc4538933256a3c646628cdd0316419a7a0ccd90002335482d8cdb0d0211ac2e38c37187611141e18e29093a1454274870f0fb21bbc812881703be1e2c0c5827f198a40a43544f3188d611141e1807f00f605dc0c58cc500c6149c04d92b5085a229c4288e29023612740998f249dd311ac22283c323fa229c82d8cdb0d024bec95a8ccf23f233122d4c5a91e611b762e38c371876111424281951e2e14a436e859709a6138c667846922e64ac400c8023009601541cf83ef061e45fc45a887303be22a419390d29be3032c17087390ad9242611782589113167c235929a82130e441db400da4c20352000c00d0212000495148599eb21aaa233c3a91d75061e85b88ad1e9220e44538f3b094e113c0a0809b0a4625247fd80b90aa2155c92083870f1e061c2da88591211109e19e8df286e71a04239888684671a0423988bc83c7129424f8f4082d720541dd40019aae34cc6c483cf1dd2229c0b5803b1a8e0dcc6c586810002119c11940018076351c01c8d070002113c1e181e3110e361428f828b230a360a1b9c03b25a105ae77488af201e355c6c483cf02d6119c1b98d8b0466199a1b9c4251b12109c6c28ea508e2351c6ba827b25160dca213c4251b123a946a38df104f60dce7888d8682d73ba4457900f114e36242278d571a660f0c0b58d8b0cce1a041b98d85256a347c13f8889084d3cd62e2856e86e7403c3338d8b089e0f0c1b98d8725123e1a1b9c48525f64be49848d7482d73ba44568f49114e3cec457889710c236246ab8d331e6a36147528d470bda09ec1b98d1f25724bbc01e816b098a443c09c910a9e6b121c77488af1b12113c6ab8ea51a8e37c42f6827b1b0e3c44840867f0552188c6d4cda90de53ba66ab8d89079e3d1c6a38ee908ce4b446c5823388ee11cc6c282331ae93ba66c48f471a8e00fc2278d3307863cd489b92df1b161a047748d85214e360c797913b20b93cd67a38d47089e0f0c00080391a0e078c6c28ea50516362c8c286811b06168c88a891d11ce3cd20f1c0391a0e00046a3803f089e0f0c6f492831b06347c2918ea50516079c6c58681110e078c48e82210bba09fc88c50a7889e4baa82ecd851a3e429c95c4ee99b123d1c6a3844f0786417468f8ee900c6360c989c523261f09fc986c79707594b7e6c48f4725a33a946a352a38212334287cc3950fad078e168827f074e1e5c0a881e29a6f12ec69b4109801a4b7c08490f9261a11141e18d2d1ac211b4340930f1ab6066c46492b51a3211140cd88cb1152400c47492a324223562951cf471a8200fc22284610a5e4b440b18d0100e238a413a849d25461aa2987c681261e35649898ee91a814c4e01d93118bda0a14787530f88da11141e185ad091a232c46488a925ee42dc68c92831a014c361cc81091a5a43e42228d5508d23a946a08f471eae2334986819b1ab54c367a38f57119a11149868d590b5a1232986c48708c214a41549073004a01fa87cc1091abd424631d84029b531f1c36f4d37814a43e2119c05709c644c41198402988b07a42ed46cb89be4242084c109012e3122084c0971a7604246958f470bda09ec96588af114e109433f8681201e22cc69e841f0552121c85e807f010234c4011802500960fc482086230dbe049c365879708c234d2084cd3b088a0f0c7748d351d4a34f42368681261a42dc67e8109091a167c69b827f0f2e1aa448e92f725063452084d0b719fa1a0401f8c45088a0f0c46588c925ee34540b080a31b5234dc8f4800123fa44dc1eb8d39093a177483c902d01a610d412a81091b8241c2986c68108da22bc4538f5712662334246859d0b3e34dc24292f71a2a14d40cc80810d8f1b1c2cb52f780c64bda985c59f1a6d4c26311805709c6100a983cd111a124c1613f879726071a0435446c78f660a54363502d807e0a2c8164f3584fe1e5c0a88f34a603245c4a552b780c64ada48ac5bb122a24da869d0d3043d4bfe243874d0e9e0aa434986dea5fb06644b152fb8c4a4be62f28681089e0f5c787891b115e0ac480d52f78a4647c297ac1771291) (q (ReplayFast.packedGroup 6 0x34949678d7d18de31cc6878d9b00c6149c43986370c6212044b190bd07fe188c809817703220a5427081130ed2458433f855b1b26167c8aecda1239e423a2adc4610b8e05a48fd84430ab60fd2718c553080e101422283c3248e40ec6a88e31233a457402b848112c642f41ff840102ee0a54269862322ce471c962859f0b0a23d447c893323e2349c903c6810d8947c64748954a38f3654690868125cd457622283c322ba35da8ced03b248e15d48b792bd22bb35fc68e868125ee24746584e318aa610146a8903b248e101c2228da31a4a4b3c6be8c6f18e6364c2918057090245bc4b190bd10e60ffc6cd81770326064414a86230c6e134c90e859f200a4a843b487b30f6e23d46d288e9028e172c8128e310aa9154e206840722ba40fc923903b2036467496291c72076467492382ab055a0e6462e8c5b22fe34742cf91f102ca01a413a8ea520b6351401085ed01a61e5c0a3849d163a154a8f8c59f088a34146d088e71e76423c7fd896182ee25828e3cd79251636628cecd91251635da8aed2cf251635f2774c0630a4e1a04774510f82ca4162869d0b711da368284fc17712c5419e00c801b0316057494a505580fa0084068832703ad368629184a702821542638c5cb20cd31b626992a0960f0b6406a491f923e1232444c001024222245838d5f1aa235843408c6d005e00fc9888d4098db11141e19247207634646ac92f7114e232485b848d0b5234042ce8d5b021e05940ca81d8960f121c6af90571ab22c1c00c803d00fa34040bb818b12923462583c445248e34642918ea5055235049588f471ab61e5c0a392d9115922262228c6d11122c1c6388d5188da11ac961916f1b392c1e2228d7d1b4645bc4b1846d1b3605dc0c58b071a4a364c29389490b3e16a468788cb119200f40b288a9118601a491c828b082a353c9108da0911331b42228d511d4a0aa482d92b1217a00646bc8d4520763d1c4448d769aa30e646be4c6d888a11a463690d318e331c400c803f007a45cc8ae8d51221e16a446588a91e8e42dc67f4d5198e200f401f801f005e006400d8445210e11842e381691c5209d482a84391e4a15bc24e878b238e22bc80786a9083e1a042f68d50a0ab421c13a816908c20f0c82a807f02ee064c15082670886147463b86812596345c67f8063027e427a63bc5c718ea31dc6938d511a2245fc16a9080a2bb352c9798d9c98e311141e19247207631c4034806d0266059421a910b22ce4674887842722b9467622285a91196400c45490b7260d45766ca8d211a121a040318527013645728b3cd9d1a46363c89bc27f226d442e036842f248e06542e091730046442a638c3c304ea0a2c88791671e8e17b4457900f18e1459e6a88d17226f018c291930ca21f36549798d48a21701b421984350b2e09c43c29098a1a711a41f38445090e0ab415592ff05521a4c82d92b10102008c02580530316410416584231c5642b48bf86df0e1e254c3b486230cd613a41f88519116e16748b350a78ea21d342ca505d85560ab424382c9064e42b2814c27f18e31e5c20f4c6d88d211140d383c3205231b4638905d1b462c1c6c9859f0a3e16a446588c911d222a485b8d0f007a043c0b292471a4a4ad40a386830d0a15542a887930f2a127c6d285bb0b96210407e8a98960f31cc637903b210e3cbc2e3816900360064017803f04ea343c7148d4f1a4a149c09f82d52102044c0858df11b822c1c03f85051e49420609f809b03b207840bb83a30236214c4278897106e0de405e878b093a15b282ecc7318de111415682ab22fe415c6c9859f20ba232c246505d915242dc687803d02ca3a9482d8d4f004200ec069849d238d415e81d903f8032416a814cc6f18e6366c0ca92370b8245cc9588d932036368c242915100aa3e1c6398c6f03be076481281651b4a486c687501b85524ac2090c001079e048466c903f08d640a420283cf207e415c02b84810802188c82e8cd319b6167c28f8681217a48e414a901b11f1417624080570802188c22283c319b61a0485e87b1052a4b9c6625057879e3de281fc4051ef2015c4988cd4a0530f3c1cc8f789f0f044c6e04f3182be3c943d841218242332a774d2491e8d30560b380d292ab1e5c0a3855490e7120482b412199b2048466492cb0cfe1a0466d905b05521f2601192148243336461b8c3b088a00040908cd312aa330c79880210046012c029805500ae333c234887319aa16a446588c9200622cc1f886231dd2121c154869320821b7c7cc87c9207e108a439c05700aa014c01180430002043c6698c3719b230ec1e78485032a170495881df072240948568cdd0f5a0b6443985ab0f1e08646578c151e8319c420c4f31a2e633542d488cb2006416c774d30519b5255661b8c3b088a42dc4538f57116623342d48cd5090a06542e0917322a245bc958804b00aa333c234848d07de16ac2698cdd0b2a40941cf92068b5311ac8ce412199b230dc61d844500020f0c2e38121120e059c0878043098a3314792856d01a60354031878b04fe008405082d905b6255466a846b0a4e0eb466d85a9119612342d28cdd1eea0aac81245a9986e30ec801841f0bca0aa48258cd7041616a24aac1950a5225542cb81db033a1b763fd86748243336461b8c3b088a00041e18cc300721b7466a846b1dd20084025805500ae) (ReplayFast.packedGroup 6 0x442425c47125691dc60488d328a8304846c441e9879a07a401645258d0a149444344258476190a090c00108a20f0c2128405081a101c0908d551abe357402b8481080224c494586231ab6358434085410d3917ae39a861e8bc31f042a2d0eb0b6512462369206884b000409088991abe124414484251ac21a0402b8451006a0f0c7888d5d251221cc6ad86230a83258c85e818b052a212c68c4425a5163574460803523fa3d5c46688b1105a22bc80785e508a23c4421288ab0919124609080011132357c6aa88c71aba23d46b082890d0211a4228803500be0f0c78785eb0bc2124490688af114e22c47ab900f06e620b446686a90a3a019c246878b0a9604cc2ce8d590ada15bc262842f1a021ec409e8d1889231a042348c51189a069c02f849d0a8a019c8108823104a1e2c1b988cb092215043b8848d1ab220842ce88ff0ada057c3c88d19030e16ca2a2c49d00be04cc2a288cb091a16742a48d591e4a22922a2c133200615143548d590f1631de2e3856c91eb23041568c4f090e314c15590ad22fe11a4228803518ee483424e88f498ef22c47ab882d119a019c2468133114a16740ec81e11ab206541d98d9e91eb0ab46298c4f090e0aac856876922fe11a4228803511ea019c41188251166232c246859d0a2a134c1f7804b22e61b946ad85a51ac523d645281591ab1231e0908d5508d2000444c8d5f08a200d432385e523fa22bc4588f57201e20b4466848d0dda22ae24388ab118309d4143904b1a8122ae20f80670a963564452c7b10286346244cc1210d3a0002362c6230d891a760498d2c8aa71a0c4604349864e0c3a090c095000101e63b48518800304846ab80010aa6064c0908d1f00f200042a9812111ea0d2434e484b80c6149c949469d889e018c1e18d8b1b06148c13f8797075a0ce423b916f1b090d260c9903b246e00fc6c5910d1b0901e600085530326048468f903f024201e400084050aa6362415582ad090e064c1e7903b25fe0aa482d8081256242f401180531dde41041658349061e45fc38787010ed213a428b84d1015a121c040903b1a96360a333c42f0add064e8339246830f11dc95a4079824200042a988f5089e01e40c38193003200fc833807d1cfa39fc2438f470bda09ec74888af201e44620c9c18700f223d422780010aa60484923903b1cfe3a340c98e91111239147b0810f02ca381c217905503ae172c0848080830f00042a9807911ea04840318187003200bc01f803d22e601ec03e842f090e2264425869d0a46393c85b88af201e199a425d0870b8e05a413a81d91096044c0858cbd197e37020c3c0630002154c03c896311ea113c09083c32076064c0c3869d0a46229419c81470f2e09fc1d68ed31e8e22b47a485570aaa129c2ce8e071cd5229622783c31d823b9c76d8f4706e6229a34ececf1e3a4bcc76f41878326045c03180010aa623d42278121034e0f0c0398d170a46051c3cb81e720b20a2c0b2806d2216367421a8039030e252486988a504e242642bf869d21621dfc5ec4193915601e647a80010aa604840c580791cfe064c00c803f1cfa3d1c457900f223a416c74841938316113c81d8e8d03263a4434092cb1cfa22248878e448327062c81d8e8d191a323c0c88193090e0aac8bf8ea51cfa3d1c2f6827b115e403c34f8e9305521a4c82d85cb204a42f401181e104e62e8c21186e512a522961e190b702ae106c9244079800206540bb88f50aa604840318079003200fc01e88a51292148c729905b1c9d22962a98079007a00fc0178063000206540bb88f5089e048481f8899114a3c6c7678f1d0a4e38c2452c5c71149226622783c311312296843827502d211844258f231da6149c63b8e6a9097018c22783c30d024b2c7688477256a4644453916480f300040ca817711ea113c2a98121078640ec6a8884b1292368c03c88999dc23b0477384771dd101e629181771292018c0ca844f0786393c7b08165086201a413a81470f2e226403c8263005a026408d884f1eae3d1c76888c71da522660348275217a229444c4e4f889e39a47278e6b1c6311dc8aa4da38a46018c0ca844f07861e5c8878d9d9ca639a4735827f118f11dc1d6484b80c6113c1e18edf1e363c74293868108ee4b2c4638ecf10aa212c8878e669097026c4254d5191ea00042a981211aa135f60b280d09aa3345c0bb89490552352e29182ab090e06440c9844f00fe31846328d07004245fc0b280d301a23fdc24e905d1a8e45140f088ad0b3a051c3cb90509a2f40ec6c14c77813604fc16a811b2102213c07c928491eb04846c448898d0242dc7ac8cb08aa73344090c001078611140908889080a1034203855311ea006483391731aba35546af8d191ab621cc94590bd00c611ac29386231ac20a542ad48f5a48e40ec68c8d5d1aaa357c6ac806300ae1204945916f217a10049628d611aa20a54311855b8d0245822a9c553080e101422283c31c620064017801f007e00f483391731aa2156c6be848112c642f42008193052a188c11d8d4b18ee471c962859f247223d48018d9d1a4e447468b4d9d91d20f0c0318da1117a1a046884c77852a0f0c843846102d209d413384430a3a31dc34091610d8a018c49592d71a2d352e6ce8d4b0d024b4a6becd791afe347491e8d448ab7154c6a89173080e101422283c31b46))))) (q (q (q (ReplayFast.packedGroup 6 0x196478ec1f91a9932f618282f704ad14661e3914d2209132e271847d021e170469b841522623c748308519099618c43b4871521f614cc65e46af8f3a1abc3d29286a5a73e8c28d52d187260eda6a8c5c10a6a354242ad08f10aa4a82951c041254611742419146a59f130c88d52cd8866451e1e391470bf94a8e21a92a2a4d3089c15b8250a43b0ca493051bd845e48725e9c32d24d12f4633491bc979f0b24194830e96cf19948574b638ffa492221dc43908761e225b0cb61179e2d8c2c08bd296c32f445b0857916cd2f462bd857f17a14a6e231929aa5970a3c8c1522988b248a28aec44d22b9431e2e590c69eeb117c7ba484b878a212a6d0c44d1b4144662249118a35f11249814771812a1dc234ec0950d39226626288988b53111c2d4512b838a4bb204ec51f013938de23d8e36922b16f48d7472b814644aa29bc72b122902a629b80a890e7015c4394493889a124a649c00f192532e66378cb8a02f11dc80b520f888e483a802c4772009161e23b8586a59313d42cd52bd808a043c2648940a35f14a48d752b9821e00f44a052b5890e0aac15690aca18f0ecc8634373878a0dca951c6910bf94a2e243928aa53f05747b3529b851e1a340368443003a049c13852979e461aea94ac45325271a048a59118a517416c34982a9004600942218081024e4102942c49d232149d60f38f22a3ff1b3c8ff51178d62445a4a4c039129147b6219842f009a47b457152498da60e7c3e9421585120852476c8ed2289438e8718d6ea48f0e441ce81dea4830e74157521d873a487291ec32f021122ee45d894c9e030f4478047038e0646f2871c28705023af282acd6f1baa09ec6e846d780fa020400c8239021a415485645d78dae08ec2eb4f758f46438a79ac7a31e691b1e7ba816721ca498c3634da9890636a291cc5d3097148a62678f10a4431a04658c453196148560c791e0a3bf0064846518380da007484c4b0b83ce460a581c0df2432477a48ac31701660b5a1b5c7470b9e2452186c27d05063af2075c30d06d603ac581834d160903ae1af8353161503a607480eb00f947f6276850307fd125e03f839d00f903c624b80f1015532ae0078caaa3eb0e3c3c451f3886e01fa8cec05709021002872c167021e43926bec45d1ec131be6378095189d31be637919d186d0b3e16482cf007a35f28f8c4631ec147a613a91cca08b105c82251d7808e08828eac2cd059643528e6c2cd059647528e3c6b90c3d09ae18082ff059a0b2c13582710d260aba8cec68d059a0b2c1478270a3370f1c0209022840700dc10150f1882e43c2868c45b08264342361c5350d85465e069832b01b14656229891d11ce1a9c2a885dd093a0f8a842c151210945b61e19114a2cf006c0985165808e42322ebc5d70c7d02a627080a8a2b3116c8ac5151808a132420b83e2a23f184c22d90aaa23b111c8f488cb0b51443624e8bc2997f130420b90f6896f32fc1ea40a9815212da6f8c32b1be12ece29a819922d9180e22c8f69008e2ecc2ee86030d463b348ca510b80621aaa875c447232d433e34690cea1a7116c20b90d18c0e0f7285fc323049542163cb8558a1071ce417250818bba3f9a833c8630d4d23f647e912ea0cb149c85f9088896b121425a505d82864146019922e91fb4ba442ac85511f940fe0049272a04327940fc89f29fef00dc0a482d5016d080e16a82029fcb12148a84fdb807643427c3c5e9252d3d3e91085e923e5391e0a181591c8d12fe0988172814b12fc05280d2896f12dc24d4949a16e22b47a48839094e252404d8da102ee48a405c4f23a33642623d5c72d0f553c7620a8e909b3f367c6c785a51b2d3c6e34690989e2314a40b3929e9ddf114401a8ee982b24b347694ee7909203fa769c79320d53a462e092749cd7028c0ad80d086930b241a44e4f812634fa042cced010a34ca6c0cd8d080e360247ac15b11e938c63c893029b470c8c7f24d9d8b4a12326a8c18f0ccd352e23c88869a2f3e8c10f4cbf915a20e405f4cbd832e164a647c6310d29323684190b6982b059c36348ff8bda17946a6400d821e059c262800d0d8d23d60518ff6918f17b44698f46918317b43c8841e917b054c03348b1a1f624c2455c17700991aae0ac91f48ccf138c23e85928a8317b4355446589863f6a090c0350ad215bc24e81331fe1029e09e8187239900060908d5702420004228805f0786029c3b8916f12c642f46c48d8503160a541408d1f0a4e11943408477030e22f448e892b0a81157e253851f23ad15067a780571b0e21cc9448623223e3612232c05720b6362a053c1210002114401a805f0786150414084650ee235d46c58681014e2474411855f00ce1e2c09986671a0e043c3638d83028a419468f8d8d03164212363c5c7098a15b2333c133206204f46c18d1f0b8e1ec42978666814f11cc3408c6118ca23141b9851d0d8e361488a81871b06347c2e3818b1c52029c0af802103b23e1c03d46c7890a06542e086c725611f260b3856c88cb0004032846505521a4c3e4905a9133043c2e381670ada076c93180d48d5b057c29792c888cb2264243800100ca0f3c356804305521a4c82d8895010200840128127114a119422148a5821e131460a46ad9132121c00085410502048415492b1010236140bb818b0d5a149c68f4899800204843b841118086) (ReplayFast.packedGroup 6 0x32671980c90656380c1648b6106124094707842f04ae082c034442f85922d841849025085e38cc0648e031c1e06a41c9837b175e30cc59b8b25102a2c9c70792fb00d52c9e19580cb1c1e2df48e48b390eca2c9a59cc7db16762ae427c8ac11bb22cd45a38b39175937663a28dd916862c3c5968abb167e2be45908ad1237e0c8c16383d1044e250c7cb817d02fe39da6ecc57f156e2ad455e83d1175b151c73c4ac1968a2b042bf8b589677363c59d8b55162e2d645a68bad237d2cee3cb8d9a96732cd459583d1169d2c9e6b6800111752c96195913f00d12b3e58792f9168910be7198e0305922d8418490251c1e06a41c98baf1866191c7b18811015a032c21785dd1d1a2c8c28584f91c0a2ae45678b31157e2d5459d87271bb12b3e38d8657159a2ab456c8dd9159d10be32380c9015a0cac0658b7d1c420b6c877842f0baa3ea47468b228bab2c94593442f8c8e0cac0658b7d0a1613e455c8b39227e185c7d480710baa10bc36f86ec96732d2c55e8b2f169a381459c87191bb3151c6ec4e218c8e032c19592a91d1a2cbc5a68ad316464b5c2858e209d432afc03a8afc9d1b3a3432c90d69d1b2d2c32d8ad29c670cac1648b610612409408a4e1fa0f248d2707c0c502dd380e5b08393166e380c2208b3d025922ee45d8e0f0116023c75a4e0f9c66025c7074e03967a380a45dcea11c3e0234771440f9176103a73ccea70b4e3bda73ac755175b255c90f4b23975a2c8a710c5471c0b2d0c59f865715a1380e5d78b3716c20e4c9389033246906a60d4816b83aa05aa5c1c03f00d106a60998b6107262ebc59b80cb06563a347019271035236ec2b68205206649825bed01d227e40320d4cb3716c20e4c0998e0324e23a341dd8baf01963cbc7af842f0102202c71081a9028e39e4702808f1ce906a60d481b916fa15345c14e219c4206a40dc8b7106ba2e0a710ce9f1d62023c7064e039d1a480a6f7ce031c4237ba6f8c1331be248d483f92fb018221fc0388207005a10dc21e85969d1b2d841c98baf166e043c0998df1246a431401f806b085e10cc040812d1bf74c5498b8dfb1d1a023c7334e8d9bf604fc0478e8ca62f395409f8e80a62b4c546fd808f02ae051c720531582ae051c72250c5826637c49778129025a008421c90c52629380e701808702a63952701c1531c054c5698a8d5919a6021c677531582b2055c66153119caa054c6eb530d9a42050c66953099ab24c1e677808f1b054c0e0a38d1925ff347c0478ce0a5f710bc219859696c30cac5b04baf86560e445b0c3b516c20d220d0c3930341030619580c1175d4be61ad8ae6a5e71f745a3509180b611fc84852ef826637c443f52ed829a050c73b50cba4e204a48659234a17f10c421e856aa0c7043c43f4faf844e368a77fc227217e0c8c38e8fae99833304668808d198d2b965728b0d06b62cca174c58105d1303677f835b162a2bcc6068ac89dff2b1456e8aed181b089c6064b298f261e4477f4b1f963e2ca42a38b209f6f20447d14b25964a193c32d8ad4886b42cc21a83de964b2b2c3288b249c8f126c3c487149b870f1c6d8c6b10c2d30ce3a683950691092619182491f6e1d625d8c3f900ba3f843214b5187221d3c11d8348964f2c9c56b865316a12cf619581cf16792d8637f86e9821e0b8221ac6e9085e10d436f487f96c221fc6d881471b6d21fe09f887e96c3054c723437186e22b2456c835b15890dc62ca8dc316c20dc41ac8b9c975b2b2c32b8b2697432eb45d04baf85c21c140554bad975a192c32c865517612eb65d6864f0ca62eba5d6cbad0cb630ca7b5cb510c9a2b5a574cb0f162a1f8c58c423d969a2c441ad8ae8846f08dc11e4db9887e00ac1394b37871e2cdc91a832b05be1bfc1a4870103d646ac06280c101920ed40e490631ed610f46dc8230a20f15342a58a62847b08f41184f719af635b2606d0bf0e323edc3aa4b3786560e3c59b83b4967b031408a4b37821e303255ccab9167a2cdc2c08b46967b15fc2bd8b3c95732aec55c85791585388e3bf91aa9c43375c0478dac811302246d3cda7012a388a044cdd51db2022470b4de180aa01ea6d9c45308ae3772606c32b05c21bfc1c781cf181a09941059059069207246f0823d1b6537867b88db980aa3dfa606c1cf071e0cac17090590dfe0d2439e81c9181a0084865822f1b6701ec7bf4daf84fe3782606c1c9039e0cac170873d071e1bfc1a48701235641643828fc703aa37c406582c9025610e421984410a6a441c35d8f73181a08ec6e08239251e36e47108daf04fe375c6d98dd50f2e055c2538b329c4309f41448e209b732d846c792ed02b2055c6dc52ed95ce2bbc2a38ae4a51f13e420084e8a4070cac08a4c0d871e0c9c164874d21620d240f592031819451e10492a884630324947422d846208b231ac4490c691a5e2fe8697228d4bae2698854885b214434d842ca5d342dc7ab88cd0b514b9e3c7906aa5bf129c8e54f11898a3c422dcc44d0b7101e68bf8078a31b082c90e5187866a19ec12f422d845a00b27d6c03502b2437a4a4c22f055d21c6438829c8b7305044a440598b7214a427189310cce463402c8fac840b10d48c341ff8d1a09ba002c205000a07fa96cc78721314b5e6a48d91048a356284dd09b1e8d4a1e389870d0a7549961929264a2631c04386861ea20b)) (q (ReplayFast.packedGroup 6 0x30418283b70fb60ed40e781c903aa2cdc065810503d2085c0be8b0d156e2cb45988acd0e3249b44a18fff24ae200c59a417d8656030418283b5039e075410b81e9020a0edc0e48225166e200c0be42618eaa08f648185b282fb1e2c59387db047a2acc58c8b0f162a0e340be423d8f162c9c0d382c70ee6098455d8b43168e2b441c38743064649b44a1888d1ffe3e5c11e87c084c3151c1308abf16ae15fc2a2925684c3151c3c58b270eaa253448285b30b6e2ae4245826109f22caa130cab90afe13e455a421783d2041419580c1060a0ed40e781c903aa0edc59b80cb10162c5c5998b2710062ac20f4c32b01820c140d483b4820b0cac0608305076a04140d4c7330dd10416082832b01820c141da81cf039207541db80cb03d22d446f081a90413043c7e341a99d1a2c8c702856d042e08245638ad9155a2b342a38075100613e421a85951c75041619580c1060a0ed439e86e8818304143238fb7020a0a7c060416d933e00b2064c9970059030613081050c8e380c064816d03522d841c98309175e032c164816b0ada03047468e05164607a45d8807b042e08245638ad9155a2b343f4854700ea06c471e90251c19082632b8b4d15f62af4597854700ea082210bcb3116aa2bf47508ad70a8e082615b8e1a83d307a47b58b4a83d307a4569864915a907a632886571691030670180c902da0984065816b0ada041432380c103522d841c98309175e30cc59b832b255244fc1fd83f9041207a410b808100ba0fdc59d83710ca22c4c5a9835b15d5085e1f9841921661bb20f4c32b0e7a4aa410b80cb0592451c0f4843d087e13e4723420986564aa470180c116c20e4c1848baf1866032c21785d5041219b621b923e8bab3f8402e442f8e7a0b241e4847f0dbe11046f2820907ee126a1fccf9d07920fe48a343fb820a191c70180c902da06a45b08393175e17547ce8f5d1efd0a7e3238f6284c33f1c4058adc82f3098414f4105820a202c0bc41ff998e1dc434e8e9c82f3041456e8fc6820b380c064816d03522d841c98c33166e032c19581ff227e05ac4ab810502f105f62bf817c82f32c4455e8b4f165e2d2c59f857f164e2b12082c95702d6380c064816d03522d841c98c33166e032c0bc810515d22ac421792f31685041606581a91c0603240b68957020a05e638d8727166104160658b3718662d841bd83930352380c064816d03fe05ac5d7832b227e23844ab866d07f60eec082820b04b21b9c1494105819604140bc881302fa2afa409c0cb15822c344098b32958305f458a8b5524ae151c4af8905036216ca0bec755158a250c58b8fff24b505e65ab8b3516322d645618adb0e861d541918547058e1dcc1138943129a22347cb89050b6605e41a14105819615b45608ab909f210d411381050afe2d5c59a8b190e861d541918547058e250c7cb817d02fe39ea082c0cb156e2afc55a85470eaa0f444a58945121a3f2c08284ad015a1bec91a81ef0be910d656d857f15590fee0658b3718662d841bd83930352380c064816d03fe05ac5d7832b227e23844ab866d01820ec40878d63246a0b84108820704161c1421a83fb159d10d615b8ac887f72ae41fd84f9056e19f421a8acb1e022b32567c2b715b62b1456b43fb8aea2ae427483c907f600b2336c32b165a2d0c5a28b470e4e1d544a1894b1ffe21a48d386c1168219b4568832324d119b6105866d04b1204e598881315992ac65ac8ac1168a2b145aa4aaf88b6407a4abc16b0656380c064816d03522d841c98c330e660b8459e8adc91c32bd45588af316022bfc57d8af90e4e15fc3ef925b158a257457e88e1222613ec57b48138ee60b1c3a18227064649b44a1888d1ffe3e5c92d823d82fe0d0a0ffce03019205b40d48b6107262ebc6198b37047a255c0b580cb15ca1c9c2b68acf15ce151c0ff8aaf15e22b842bf8ac510262bb20ffc6a103fe3baa573cb1716b22b04562881316a9255e59b8baf0352380c064816d16720acc4ab4ac58fc639d24abc23d01962cdc0d48e03019205b46198baf15ca1c9c5b0839306f62abc5628b3b12ae05ac573495795de2bc43ee857f12ad2b7608783ba958b0cac56e82b7158a19e412f4813a416494211ece03019205b40d48b37065608f439e82e1021e0cac954820f0352380c064816d16c20e4c61983bb164a204c59ec76509f6165455c8d98964b0eec0f780cb166e06a470180c902da2b945b0839306f62ebc6198b2716492cee58a8b5506b62bb2592c7db16722c9459d8b5515b22c7c5774b3b8fb6303459d8aaf15e215fc40a8ae696770d6c1588ac896732bcc57f835b15b92c964ab8b2515e60d6c57f4b278e3a1c8c5aa4b2592ae2c9458a835b16a92c963aa8b1f12862b2456d8fff243d255e5778af115da496c4ab875482db073c0b640c9967a032258fc2b11f5d032606484611e5e387a3bdc32312a103260648baf0656498439c868f21de1ebc3bd9070819306a45b08393175e30cc59b80c90776073c0ea81a701960cac5928b0d156e2cb457a8b33166a1f7c2bf92571ac6257c57282b7120a2b342d985b50416096433d848b163d2c961dd81cf03aa0cac087923505c207bc01f87330e7a01a41058b2715fe2c9457c4b2796722c945aa8ad9169a195c5934b399c0a2b445a18b27856e3bfa592c5471b2e10be3f487df16ad) (ReplayFast.packedGroup 6 0x2c32596c523028e0a1458e855480b347ac02c4b239646347a55ec22f15792c9e7f38f6d1ed23c9a592c52d236e15c2382c10f09921c12591c0951a312c6605692c68fb31f6440b413d82aa04f46904b17848a3e1a58ac5e91235107e2f3841e96273b3496d43fd8ea21d3c1fe45db88b214ac296860b07ba133421c84411d9a18c42ed802308012c4617d82f703452c3e5878bc70fba2f12587c7e50fc22f52586cbd917921fac5eb4b0b871e2c061c8827295ff0a3c57ec431003e01b23ccc7990f3e41da57dc28f0d751a8e1c78f4c84df22b47a488af201e055c3cb855708561a8a0f5c1eb0542448a093c28f0d1a121c154912304de008c0158083024e2b9257cc73905c12bde04d8523094e42dc45388ad1e7620e47a491da95eb46dc8244af384561b044944af18e363a22577c0c5246903b6076928e95db089c15a824a95d7114c3c78b1d25cd2ba624e927a95cf05848e44ae58d1a118c2214ae1846e332a21dc5330f8a10ec2cb4add893a2b3a56dc7711b9a09d47a98ea915b600047084adb811e3ada56bc32f07792b46346845b124a079c3098047183118ee02d863b08012b3e2238deb09192b3614791228d3f147c229869f0f1e1684565d17b12452b2622692de958f00d40a2852323952b0e0308d4a842f010c58541ad8a8e06b43ef821691bb1c7417488dd0eb12b06199876a957f1c7424785ba957b0e748c74abb865a1ccc10d92509573123c05984b2956f14dc7d08ba4956b14cc2c8495f81c2040a1c6c581071a0ba492d88e312bd2ace399925295631c6c3ad487b83f61c9c29b85f5121a21ea080c0e102012ab639481f91e0a093a4cfc797235d106e09f844f07861e5c20d8c8c92af188c2484705882e3ab234ec5bf24850b360e6807c84d7267c4ab869d04ea2ab464c82cd04d6327a166c705133e329434e8275059a0b2430791d6955b267c4ab8ca7050a1a724cfc69d04ea473434e827f197109ae000826a92af47a434e47058d3a09d48e686470d3a09d438286ec920712142de8195209d238624080571bea19ac20148138bba44623eac64d1e391dce3ee8a4e8eab1ad43ee8a4c8d3b3184627869d011e30f234ec69d18c231bc34c800118ea18642368c6f0892003c0c98c4118aa018c786919b18ce015c2918c5b0f2e0f141d64705a3aa09aa37dc64f150d1ba636790bc8d3b313c630808f23aa30f230ccc4f18c2025461b458f8b1e0e8407a87d50e1e13a22f0c38b01be3e5a28cc6110a3108266ac8ccb02aa3402048c091041117563c490768adb1bc430486ee877b0e441de45458646196c3ad44ad8c3a18641ef4085810a330221ac485025110be6de8ddd028236d21fdc0011efd0fe604a8cdc81230244648809519290fde7b88d7b24090fce04b8dda86e30fac76b4359928a1d6a14fd1bf120616da130c1c900f908e64a58945121a3f2c2fa86fb095908de34e87711aad02167c4808482fb32b404a8c7c812705f474f40918122024c651423580fa3dfa118c18122b9082663c8c7b012e31fa0f2cdb71cce025472a41a9886210fc35d417d9bae024c76f412d88b60f92094c05500f90416048808b1b5903061958b3701820c141da8105045e043c91a820b2415041619580c1060a0ed4104832b01820c141da81a90656030418283b5039e0754065856d020a0edc3ed81c9034e2cdc0be8129025a300c6038b75173a15243bd8943129a3df448291130b6616dc2bf81e4825b041419580c1060a0edc3ed83b5039207540d38b370a9a04b46008b731006085c604412d820a153419580c1060a0edc3ed83b5039207540d38b37025a2e6c5ad821710062e7a10bc76f0afe0e342f0412d8a9a0cac0608305076e1f6c1da81cf039207540d38225166e04b411b8a33042e0af415b8bbb17b644fc4018b51047208d45fe8c0517fe08c432b926f071a48d4170894304221c144898fff1be2484c92d83e70b0213a45fc4237966e0cac0608305076e0ed40d381d50392153409687db0ef6250c4a68f7d120a444c2db85b30afe08da10bc217022e043c98b42378656030418283b7166e0796245880317d613e45fd412d8fb62dc43bd894d120a16dc2d9848b16d6200c5bb857909f22dba094c10506ba0cac0608305076e1f6c1da81d5044a04a46188bab021e0c8c195923505c207bc39e8c2f0cae4a7493741298656030418283b5039e075408281c9166e04a413a810f246a0b840f2873d043a432c01f92ee825304140be85490656030418283b70fb60ed40e481a702522d945c38b5d227e1c743bd8b85129a195c48282610b6e122c5bc8803171215e427c8b80825304140be81190656030418283b5021e2cdc19580c1060a0ed40e481cf03aa032c2b68549246a04a49778f671eb63a1c0008dfa82531524094812d0036008421c843300fa01ac6f742179d0249c4094812d2622006c219806a82fb041419580c1060a0edc3ed83b50392075459b80cb02fa309c6158bf516fe2ea41ac8bcd227e30a493789431ffe495c4018c2c82fb0cac0608305076a07540658105166e05f41ae8bec82fb041459b80cb02fa0d745f9417d820a0cac0608305076e0ed459b80cb02fa085c32b865106ba032c1958a2f17de2fc439e823705c1085e38c87db039249b44a18fff06ba2db44018bf703d315fc1c6925a82fb0d745cc41058656))) (q (q (ReplayFast.packedGroup 6 0x1acc3588ad716f601b45cc89df13ba1f744f086f117370224369807e9733191c1e383c908322c325c2c0b31c992dfe059822c961b19443298a5a95af2c345bf83370d621acc1e38025086e3d6c5c283c70da6354c33a83c7004a10dc5cc8a9313ee2a546d382bf0fbe01f45258a7f039a2b5a5ccc6470cea0f1c1e4864f170f10645c04b0d96fe0cdc35886b30c4619d421f8431078e007c21b8b870dbe48f45868b8980da0c361868dd504ee37425c3c431078e007c01284370da601b45c2c07f01112e0652d8a5d0fba297a5bfc6470de12df61958a0086db0f341e5836d147629341af87e5144e2df454b436d879a0f2c1b683670fba285c5158a4f16fb1cf47c24b7196e2277a5bdc3cd078e00ac00f91c10e5e18725bcc41913a12dde3248a5a96eb00ac00f8fa3066e08625b7cb6f151d2dce1e383c907ed2dc64e787eb13b92dbe54687eb14912db61f58ef296c328fc52d87eb14b912fe21e8029038612fa5aec10f01ad2cce50f87e714512bfe21e84372592165a4d0c9a107d6266a33acaff0cea2ccc6c64b4b8e72087a599ce4f19b92bfe5998aff0cea3aec5a58d630002022c71c4b598e7e0b925a5cb33078e3bf2599cb331ac52d265a4834d06a227e25a4c9e906b629321a9c9e513d20d4c50b49e5869a0d2c4f24b3d92f20d344b84b3395fe19d41e380971d560004595c08f19c52bb600881fc8ceb358c0d38431078e007c1e48b2b15da37e477e903b1ec201ac78f8e6d0cea3a4c6c08abc95db0f1c6b9843115da0fe47b08d1295db2cac66e80ad166610c400f903b00d605745764b33878e0f246c08d72965702546c64b1d8aea13a2576cd131a52365c55ec13f089a00e457b412188a20482556c99514560d74526451988b61462555cdc1167923560a99050899b1164260841107b912f629483c7099a12f459948b9831e41fa437c60919ad201e2358d9c8feb39b42d08e68827b04f47f68e5a8937006400d84e1093610e41ff4763900e2b02288c74b0a211d7e18e8f91075d1be692880d68d73114c87b8885093a177458e85568ceb3aec0ae8df88ccb1ad440287ac8c3711cc45c4335866a2af22e9c7790e5a1fd43d4455d8ace424a259c80b092b0c9c08443318efe1eba195ca110fd6283a177c7f70ce90bb6332922a81f70c5c39481f90cb20b5c556887d05e2207407d42e38e3a1d6a170c0df07023e5a14ec3210e36195c3ad422d891e040446a84b28423236c42480fc840f204480041b3836201d4705419f81c22e92062c72f183a1ccc5f38731181e1cb461287010ebe1d8c0d98aab033e302c1ab836f17d62cac1c78ba307722d645bd81a7174e03140fc8ab683671ccc5f3872d184a06cc1b18c0a83671cc4607873317ce06cc5bd872d184a1d7c2868c170a8e13ec6088717018a157405a8b2b039e0eea0d9c75f033e0cc4605419f8e5a3094399836317cd031606f80e3155613ec60840c38186302c61180c5184a067c595834f06c22fac5f3877f0e7220247d9419f9846302c06180c5184a048e2b288091f85045635c8f0881cf06ec07e40cf8fb63f0a062c31f0fd60da41b1835116562f9c5f580c51556033c5d383292446082c06682df181e1c049358ba3129a2dec40e8114819f0c7c0678c1d0e7a084c89f82e505f60bdc0668c0f24d6250c4a7886f1146039a08ac0df03563e9a067c31f24de250c4a7886f1146033c17d82f701cf2d241bf82b5044e0ebc0d381ab16f6048c0cf80730539033e937894f1146252c4348657063e09945ee837f056a2bb41d781ef03560b7c5bd87011745031652f81d1065603145778211040e039c08a40c39846302c18f81b317ce030c4a58869019e0cac1168bcb227e30741708c2506d20d445958beb018a488c5778ba703de195c5768b4885c30cac89f8c1d063e1a3c8c6926116562e9c0f7834f0cae2d2a12ec2ed049d08b606781b317ce302c1b38365184a1a3c59540cf819e2e9c60b8c0b155606fc61181b317ce030c4a788a3129a20743f7831f05820ebc1778102819f305c6058aab037e308c0d98be70186253440e8329019e082c5e5831f06ce2d746128b7b0e72037c7d382e0819f06cc5f3832905be032e39f851a8187302c60b87ef063e297c4a88c0f01962aac0df87590eba1c6c3238c1d092a2e9c1718329041e030c067822d04b9125618f87590e36307438c8c250eba191c37c873f05921d0c3288c210e9e47fc2e98bdd222e186c10980e11796304424a834d16c21c52065cc0b063e305c3f789510196303a0d9cc0b182e308c3f7831f06be0d841b1834b17962cac6128beb04ca47945ee8b7b036647dc4a788a316b52dae2b3862096bb0d9c5ae8c248c6b11b431a4b6581c22ada5b0c77f17d52d761a6836517d647945954b5b85720dfc1d74b59865e0eda5abc1cf20d92d5619783b496a749bc4a5886904a52d4619383b4969f0b9c17683af1f8249ba5a5caed17d62d261328bdc968f08a4329824e968b0fac6bb4b418e920bcc47184dc967b44240414137816a02c44ba4135826e2c646e381351b7917863a385e0847b08f43ac45e18456178259dd3010c512ce606f9218966f46247df80fe966b0c9c1db4107820e030211dc74f04760c3a599d14f1bed2cc61bf8227063643fa2fcc20d1ee517ce2f986f50bf12cbe1928b02961f134428d4b0d961e) (ReplayFast.packedGroup 6 0x1acc52381f91a9a17cc370835712223b2c515886d04ca093c14b8a00849b094c173824c97b340840f981f514412f561e38d5297a319c43378b60979b2ec454b87e715012ec63f687e115052e263f687ef15252aee5d88a930fde2a0243dc675078e0ea46a946db8056007c304821e835319d45d78bcd03521b6c43d8abb09fe19e45bfcb7f13ad2aee55d8b890cf2274a55dc02b24a2182433c86b515752e2633c83c7003e00a44e58b7f13ae14344b780d701660ea47284b7f8fce307c4f0487b83522f3460f8b890db606a45e68baf018a1a6433a843d08620f3421b83c904d61b8435a8f2b17a2277454389f7151a2a5433d85cf0fce296c53f8bd50d5e2dfc1f58a7509ea13ac4c38a6910f628947d5877f069a28e25eac3c707921d4465483eb14e92f4618f87e515162a4438d85cf197617ba5c4c6b103511b6e0d48bcd17122ebc0628675139e19e460f8a4b0d320f341e48a4f0fc61ac433d8f7b148a291c51f8a490e36173c2f7890b11f6244c4a286da95630c9455846db8e361d6c1738325242625e41f584f5148506a65e68b89175e031434c8675079a0f2436d81a90cf21b84339867b1ef62d845b78bd114961d545238a4d1796497c39085cf0fd226cc2ba85ef148a242c2c48f7d14860fac07184dc97a319d45d786db0cf206a45e88bd517af2a543f08a9297a32f3436d822f175e19d437083c7004a0e7c92f82af22e62f1a5bfc3c707920ea476b46db979a2e245d780c50d3219d41e683c9139e277c5b88b7f0fda1b6c4eb89db0dc219dc33786a524be27444ec89a90aea162439085cf13aa17bc1f580e312163df426e4bcd97122ebc5e889cf087e00ac13682730d6a19d45e68b7e8f571d2c21f8431079a10dc3bf8e090f552f465d78679087e00ac139826d17122ebc33a8bd1179a1d565258755149d2f465d7843f005609b433a8bd117aa2a543f086b515252f563f587e50d6a2a5a5e8c43f005609cc5e6c4230dc2479a5e5c675149a292c3ee87e9149e1a945224bc980ea385a5e3c3a907563a6a5c4c43f00562e241978908835319cc0d4417d82fa32825c4cbad178e0c9c21883c7003e1ad44e392af17112f1e5d7867513be1b845e289dd0fba27841ca87d30f0a27347e9832706ae272a5e2c33317592eee3f48a4497631fac3f68a7e975f03141e38d6c975b10fc015890982120a441db476b804a47ca331c3f714a919061fb8a3e85230e3c13940c58c8e0a4406286630d6a1ac432083cd078e00ac00f83c9151a2a1c4fb863d1f4a1b3c4ee821d141e07d41588ebc8c83198c35886b504d60a44323843f08620f34015801f086e0f243b586570c821d343bc8e091f5608844848ba78d9a18f2484c431078e007c5c489f48c831ac435a8675170e1f9456b864113b6242433686f092130cbc015801f096608844844641879a0f243208b9b85f23d525c3c3cd07922a447d289e095af0f341e48a491f4a273a3b5c6b10cea0f341e48a850c7a190436682f9060a2a2c1db87e5148d198e06282910c8e19d41e683c70792198c3b5863d0d9a2b5c5c386590cb62a1a56bc3c90c8e0f3414880c50cc61dac31e86cf078e1acc56b8a0f13ee0ac476b8ed90816207c52d4ad78792191c1e68291018a198c3b5863d0d9a19d41e3865b170d1dae32383c707922a3432d841914b1198e06282910c8e19d43318a8d16de2a3c4ed87dd1faa2a42331c3cd079218f41e683c91f4a1b344ee89df0fba2782062c6470cea0f341e48ad70c7a3e943208bd10d9a198c17c83051fba1dac06283b717352e7e20c8a5c973729344e78a47149e19643ef8a3f0a122912062c6471f46007c015821f0cea0f1c5bf80c51512284415a8ebd03f2289a062c6750fda1f845418a8b0a1219640624b7f93be1f844f04ad78c8e3e8c1488a2315ae1ad439689f50ec60d7c5244ad78c8e3e8c1488a230cea2a3c3928ad715221f7c53e850d09fe13cc4c28a6716fe29ca56bc291151e191c56b87ff14912b5e7d1836314450aee3a6877920ed0a4656b82bb0c8e0a440d48f8f0df6207e1e383c9083117de5258649148d0a4615d8ad70c46191c33a86b50522192454487eb0de22ea4523429185762e7c10586b5174e0a4416bca9306c62892148cba705762e7c10586b515ae0a44544836314410a4632382bb1ffa1c5c5d386f1173e082c14886b503de2b5c34c83c7004a10dc32585cf0bee244440f8b9b05ad2eae1b18a1885af191c7fe87310e2e19d416b8b770fc2297a16bc6750a12143c599831306c60b5c53580b313112e9e31182bb173e191c3788ba9041607bc56b8a4b148e192c2e78ba6975348f47ea866c974f1a6421f84371ffa1c5c39885f71222207c5d387ff247a1b7a5d3ca17147e290429b850f12f12dde544864b14b91bee5bb86fb14ad2dde3258b76973f0aec323825a973b29443258a6497332884532898314e22dfe18b8b7e85772b5c32383c707920aec35a8b990c9a194c20c8a569733191c015801f13b2192c32489d113ba140c7d1821f1396274c4ef843d08620f1c00f80290a12143c2b489d70df225bc2a380b31cb50aee56b86470056007c0d4821d17320aec4ec864913ba3e8c7ee89cb06660d7c4e742bb8c8e0f1c3268651150e3e8c7ee8a21066607cc52382bb1d792e664f9864d138d2b5e323867508620f1c00f8025086e)) (q (ReplayFast.packedGroup 6 0x292c32b88d697e30f1c25782ef17b62934485832b0aca29145f78a1703f2031439687a90efe28ac1a982931d7a05a474c80971d892fbe17780c50cea1ce492887a914961de45f6c7e3149d2bf61cf86d3129112be17780c50cea0f1c2578afd14992fae2e785f4895f2fac195853d12160bbc2b28567148a29041778a4703de00ac00f84af17da292c7c78d1697db1c9c17780c50cea1f8c5278779085e1ea452487390c92285c46bc239231112be1778a470e4e07bc06286750c8e12bc52587e3149e08e43bc91890f521ce450b44af8c8e291c39381ef0056007c7ec8669043e292455985cf015a17d446b84ae97d70cac48582ef018a19d41e683c717d6159439a87a9148a185c3bc8a4f0fc619bc5254beb85de2f765268bdb818a19d4594c3c715fb1e446b7432b86560bbc57e8ba714990cae1e38675018a2ca41954bc9878e0f2477a878f1de1164e1f584f314e10cae5d385930656242a5e2cb4914752ebe35289c297132ddc1364b858e7a187a5bbc43f005649243c28270865719d454987e5152e2e245408025086e2db4195839f0da608bc352807d055d0cae33a8b8915020f1c012843706562ddc0e3807f13860ae45e44b778cea0f1c5e34b75804a10dc03e807f0da61a925b6c9df078e2db237cc3c70df2277c5b6c2c11aa51be621883c724460a4c7b08bc68b27242c5d38b75045a49441168a270b261be4800476181660fac72c46f9818a2ae454483c7003e00a43988a6b16da26245bb86f90166397c2f387611cb92db61e683c707921d8428784fb1f4a297453b8a8f0c962db22c9ca27018a2ae45448729078e277c0fc8ec7170a19d421e83c7086e143454084fb0b4216bc7648e990386164a5c2c3c7079626245bb84ed0e62134453b80ad01c247125bbc989078e007c0148a6b0df22e1255cc3cd078e2f12116c0c5079a0f1c116872f8e5e2366337861690fb0d2c51d422d83de00ac00f8a89045a289c10f872916ee2a0427f8a6b0a1a262429b887d11b213cc55c8a7696ef19d41e683c707921f9c54b867920023dec3808731151e2d8c5088baf0a1e13ec52e8b7716da29da5d7ca6b144e0f1c00f80291312035c05982b91ca108b60f78fa304162acc91689df015a03344c4831b14d61c9c1168a81037e19dc3348a5d151e03f47c58b46845b2624279822d14ed2dd6015801f175e2dd41108fd704392dd63378b74975f49445d74bc58e5e187a5d7cba713f20d7c5134ba7818a1eb25a5c50d0052007c27f893b81a62aca485c93b12152bf60628675078e2ca2573c1af00ea338a49dc2ef132a19d421e802912762bf44d187ef0fca26744d3874d0ff21de4135812b20ee108c39c8ae695fb0bbc4ca893b018a19d457e899d0fce174c4d34afd85de265449d872d0e960f1c00f80290ac2143406985c7195641dc559877f15cf26441a58992927719d421e84310ade26942b887eb09fe268a485c0c50cea0f1c3d68b29134924265918dbc90f7037c3f8c0b3166d1ed6015801f0e6a2d2a3b9c431003e01aa177c2ef07751dae36986ee8c1b01fc04242ef978a183457e80c50cea0f1c3b9876b03520e4491e8109064e4abc25089f713e21f8c17786d313f50bbe3f187e913f60bbc4fc47738c1a2bf41e380888c1b031430687ad003e1bbc3b9876b2076099449d4773818a18343d683c7003e40ec04446db81be2ada306c30d018a19d421f84310056007c37786db05620e547ea86d3166a1834035815d0eab108c139460d887e0f34015801f07960a4c65782730c1a3e1236dc3c70862007c0e981a900d60222367c58d1f311abe21f802b04e117ce1e385ef026b04f42e381348bdf007c01480d10a020362250d0e320a910be1e683c9174d0c3606286f2859b277c52e8a89220a289a09ec13d085d03160628bae85630ac41668a830fba2a02166c7e30fd22a5a158ca93152a1f7c53f41a9804a10dc16640c5818a10fc01581a9064e24220d4c4a10c0a1acc0d482410db60c341588bd50cea10fc1e6802b079609c47c285ef04ee27e44fb87dd13f517be1e38d4289430c3421f84310d760a3c5ea83c706db333404a8d66861b0ac4370826b018a21ec0d482410cea10fc21e8431079a0f1c0158025086e0f243c586b50d6217bc9318bd9193a3b1476586af17363b1c32285ab0cfa101487588d111e61fc43db8ec904da3c8c1c8924f055d0ac6135843f00560ac435a87ab04e10ac63a5826b05621d8483b42b1818a0ccc21f843d0ffe094e8fa83b683eb0af44f440c58862094c00f83c710f627a40d4824106da17bc186807117aa1b841588a0105ce29243a3826b018a1a6433a843f005609c43678a470d7607d42e785f3183e3c8c3bf87ab19363b2c4858a4f15ce49142ae8a4b0f6a39347638a410e36128441046cf879a0f2c33786b10c0a292c5268f850ee517be015801f25310db643d81a917aa094c4f48241018a19d421f802b003e09dc6a691c1043a09c452586b1067a0db2129c2530d6a0a3492886cf10f619d45268a4b0fd2291438c81a906461d0c3598a470eaa031434c826505ce0e7c3698a2b14921f5c5e582c70452173c2c489b30bde290c1c3890d01c62062367c87b17aa06a415b8a0085cf0f341e486cf1e55094e35a887b142e06a4120802b003e094c359821e84a721ec52681a9062a2f540628699078e) (q (ReplayFast.packedGroup 6 0x1fac0a68029045a04cc21e824b025e01c417780c5157610bc11c8b6f0656192454487250be50cae18680710cea2aec11c814d078e377c5ba8e26861b08b4099824b05de2ab41778a4b029a09ac15d87390df104661168133003e00a408c8754829b00a41168133087a092c09782ef0cea0f1c1868a4b149e1f745268239065605342f7813c829b0bbc186832b142e292c33a8a4f0fba29341a7822d0266007c014856101b20532195c67505de0c3411c8a4b149e1f74526811911b108e611c822c861b19d4116824b0f4e08b416b824b845a04cc17780c50cea007c014830d069e0d5409a877f04961c2c06c856506550d5633a82ef061a0d3c1168133018a007c0148a4b149e1f74526877f04961c2c50b80d906a90d3e5948420861b0bbc33a83cd07963e14186834f1576292c5dd8a4c869f08b409980c5087a10c439b856b0f590c361168133061a108a038c2ef069e19d403888d714990d3e11681330cea01c455d8135061a108c116867500e20d3c3f582d6869f0d3c51d430d887a00a409786cf025504d65eb87eb0fca2a5a038c647045a04cc0628675087a0f1c014830d0df20b2439c824b025e0aec08c8071165204d411cc1330ee501c61648739057608b409982ef018a19d4218801f149e1f8c52288d900e246344e787ad05ca0c8c29e856103de084c5208a4705c61c7411c48d985de19d416487390576293c3f18a45005208b4099843d018a092c09783c702690466062824b045a0bbc33a87ad05921ce415d8029026610f4097801f11b2293c51587e3148a15840698a45026610c47af83c702324bb46e381391b7904661e381cb1366046448448d985921ce415d87a78fca0d3c51e46f9845a04cc00f80290df21d5606c84c50bdf08b4099801f0052036439b82ef018a19d43d385ef0ef22ca45f68a448df30bbc0628565142e0d563d6814d8cea0bbc116826b026610c41e3801f06aa293c3f18a450ac2290405a85c71c9205340358db486ab1de43a68133087a10c401490770e6e15ac3fc812b06aa108c51545658cea0f341e383cb0fca159439b84d10ac22ca43a6877904d611922b2cba7045a04cc33a843d08620f1c2b5856507560d841a78e49145228542de8f988acb04cc21e8029095e1fe40958423069e285405a8a2e895f29b405a8a28861b08b41778a4b061a0cae1b08a24861b08b41778a4b018a092c16bc34f1471092e39c900a845b0bbc0628675087e10c41e3802b12160cac257824b045a1be418682d70aca159c5948c1f0ea90b5e32381ef078e00ac00f8abb1ade158c16b8b71043e19845b7822916da1fac535871d0752368a16bc647079a0f243398f7b16de236447d894505ae1fac8c48a2691b323643f58a6b1512173c38e85f491b32a1c549872117d51d565e3918b0ea91c961e683c71e511be60628675045a242c19584af17322aec1e386f8845b092c257890b018a19d41e3802b003e1c946b791c111b2174c3c8822c8e5f0f341e3872e91b323642578675121600ac1258725003e470409188d704592366015824b0e4a007c8e084af0656242c0628675078e2ec4116872d11b2087c5598167178d23661e683c711b11c96257832b0cea10f421883c71fb2400439885690df3171c5e3424b8496494412584af0656242c0628675087e00ac39287eb0fca2e6437c8b89152d2e665cc86748e4b092c257832b1216031433a87251733159439c8fbb16511c9633a80c5078e2db46b7424b818a19d41e3824b173235bc3928b6c8e8310fc0158bda8e4b092c39285dd1732242c1958675095e2aec2b18741079a0f2c3f587e5144e2a5c7c2887c97b72bf41394b998cea12bc125890b065615942b38725018a0f1c5cc87ef144a2f6c0fd89f7052605a45e34bdb965210c41e383ab06963a6451c918b08452e66135867516521d343bc90770e2e307c50f8a7f14122e644eb81f90cae0ad47d74b99983e2824135874d0ef241dc38b80c5079a0f247bd8a7d04560f341e48f7b14fa1924189875b1286244c5f891b496532ca454187e514fd2ca63f787e715291d864eb87e713c1092e125872d12160cac2b284af018a19d43b087110f511d86396874b20ee174c3bf8b33069628cc3f38a3c84971c942ee84af0cea2f6c51383130e522ca452e876113be0b340fc86590cd22a3c11485cf0bea244443683a904952ca6195843d0862140c284856891af03145944761818a19e43794725895e0cac48582ef018a19d41e683c7003e00a41e485eb0e4a235c55c8a89144227643f68a7b1ef6158c28484f3150a14345328a5714e2260c06b876091af0f1c5b888d715121fac54348d78ce60efa2f5c3cd078e159446b85eb14f61fbc54348d7957229ec3f385d315151c96257832b121619d446b8a8914421fac3f68725150e29ec2b184f30a1a2e6246bc0c50cea0f1c55c8d6f11ae2db63c88a9291af19d425782410fd62db2257c2ef018a19d41e683c7095e235c30f9131077e2ae439a873d0c8e292c5268a170fba19cc18c9189149e273c4a5924910d249a450048d7895e0cac48582ef018a19d41e683c9148e2f6c5268565148a235c4e78f7b1fb2292452585f70fc6293c60f8a0117de08ac50b91891286244c4948bf18d7a1bba46bc2ef148e0bbc485832b17b629342b38a410e4e159452284af0a7a2fbc50b81f917e2) (ReplayFast.packedGroup 6 0x2a240df8b6109e229dc38d87430d4a44b44e18a3b07020b1c07188810cea0cb45b8867b0de106fe54980710cea19541e88a6b1f06250c4a789131efa053435289c3225a28ec0df84eb14ed06fe3a180e3243219d41e683c9044a19145b7822b07d62df426e857524bd053635e86d30d9a2df45b7822b1251020e0418675074605b408c8a9706ce2dbc55d8a93063e06fc1868b71065a2d841cf86d324921f5c35287850aea16244e18a3b14ee0e0416383eb01c62d02041c675074605b408c8a9706ce2dbc55d8a93063e06fc1868b71065a2d8432d8025086e2df415a825106d61af435289c3010605321b5c86d129e219448986290dea1d6a0a6c071079201d40a68cea86cf1984217432d8452089c5b782e716f90c3633a83cd079219cc7bd8b6f061a08ac5be86d316ee1acc375430d952619d45b083cd07923dec5b7832d06ce0c3453543678c9e1c743ad894312263df427a8a7707d618b449e86bd175d0cde1f58a76865b2a4c33a8b61079a0f247bd8b6f0c9e1d0c4c4830d14d60b8c4a78517079216242c78f9913862ce451d430d8ce60f341e383cb0e763d947c286b3178906fe1e383c91e8105b60c28119151201c40b68a810a1229741e884ff14d505b608c8a9704462a3c5448071079a0f2c18686790cee277c52e83d114d6141c39889891f0a06fc0b68a3a861b046454b8223151e1d1c7d18a27058a0c4c1668a5d0a0629ac177900109ee143c3808a7713122d8c07081bf14222e941bf822b1e790bbe5138a890056007c4ef821f0fa90b367d18a8900e200ac00f840507a229ac3989001043e0b32111c669085d05b6114874706fa0b1c2838989063a13b453b80e11e7a257a09ec73102d9046633a87ed023204f45e692490f0a0d44519416d865a425209ec119027a01c427f81850a120b9c0d584f3073e1b4c92486a50fae1c043b687850aea1434800816d04960e0417789d314ce25f45308223145d0bbe1e889d9150a260c5388a3504470c6c11480e107d60b1c5a0416d93a2294452b897b14a628b452c831b04521c8c0708749091e0b1c1be8222823304f4038811902da13fc177830d0a1206140d5430d80e213cc36786a5026e1db42868509030a1af418689d114a2295c5298a2d0d9a1c8c24782c706d62962186c6cd066e0f4450589d9150a260c5388a35056a1d1c329830c866f28144e98a6712fa2e745308a2f056a1d1c186c0e107350bbe03883370a1206ac09b8701200106ae52f8a8b07a229b20b6c6750fda0f245e68a090b1e29bc0d58675179a275c177831b044e0ad432386690cde19dc53e8a7b14aa0fac909891910da094208cc13d0cea1fb40b68bcd141226ec18689d702320bbe1b38a7b030b0bbc0c24119856a19d45e683cd0796191c334867714fa29543a381190a0e1cc44c08f8501be28cc1cdc2c716610d9e2ee89d70056007c7d1842f043e287c3ea8a7c861b19d43f681ab9fae0d8c50f416d86ce05b20c2c3370cde2dea0b6c369027a01c4015801f004a00a42848185131e265c177816d07a213fc4cc4185827a14240c281aa85df1acc39741ab80e208b4177850d03550bbe0128437010601c419b84ff04962b9c50583d11409092e4de83d1136d08b601284370106280c57389b48357009421b8083079208b44b989ad035608e669884071a6508b61e48ae7057225b44d484f3037626e46238c431a6203842048b30830b04f40c283cd0796284c1b1835113fa27fc3998f84830b04f4284802503a2069c21b808300e20f241bf8185136a25b4279822d063a0ae44dc895f13521d24070883f044e3e5c7c6840918b108b633c8d7a830b0ae403a8ce682f30f341e48a591ef627420a6c40719d904f633a87eb0746009421b8abb026a04f44e0838106a228e43c28f99073649242ba85890fa62df40418a750d7a1b340718b6f045638ac08b8ae7034e061442b82b902f104f633a813515761fac3678351147104de1d0927c823301c4531866f07a229ea062c73f09a102be09b8a1b015e25f2038c675078e0314177822d026601c409e811904720c3412583551ade053454b878f1cb613fc257414d8cea0c34210822d02321f840a64421845a04cc038830d0472092c08c82ef018a19d41e38a4d142e35bc3c78e5b015e02d44bc850714810d565e68a4f149a1f7c522430d80e21cb411c822d0266031421e8431078e007c01487a90efe04bc035830d163204fc6de430d9c86050c6da4239823201c41168133003e00a41864119818a04643d680710e6608b4099843d0862007c0148ab317a6034c286856a823308e433a813d023201c47d186690cee0f1c1e48a9714ba2a3c3f38a8109e63e0453b42398472046609e82ef0cea293c52687df02322912186d26701b104f6177830d027a2f72186c0710e5a0b5e13582ba827b08e409e424b887a10c42b784ff0ae108e61b4822c827b08b409e814d86c2289a09ec071045a04cc0628675087a10c41e683c7003e0f2c01483c90e663e8c7c2812f023215bc3348677049608e409e80d309da053453b8a5d1f022a3a125c22d026610f4218856f00e2031433a83c70792141c27d814d14ee29ac52e8a81151e0fac2a48ef0829b1fb45e48a6f14aa0fac53e411980e208b40998b4a80e308b4125830d05ae0c340a6807102321594164832b8e720aea038c30d0cea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ac3f48083035229140848a4f0e86069c1e48a2b058e08fc5e5858f03961b4c3668a4312f22df45b780e1064a0e14115905f05e508fe04181a914560b1c33a816b0fd229143a181a713660e1c11f81d112f20c9406f83571692285c129883f1f2e089419689cf0652082c12b4253864a040a11fc083155906a633a816b0fd2009421b81a904a608fc158899d072a071403e8db90da62e6c157423f8862007c0e9823e84a7042421e8029037e094c0e681d30256108c4d342538e8619d41588a1f133a1e1489682c50632073c0e292490d9a26044dd8ba9141229f406f89d700ea0e2c11582b710e106a633a816b0fd206a40df825306de287a129c133003e10c411fc06b02d906fe1c78b34835310c400f813300d619d40b587e906ba28cc0b6c1a91efd05ae084808314962a541ca8b35144a020c5258109152a19d43c9836f06ae3f544d18a3913ba1e14211924902be283c15b8d588213020c33a87b302d60ac408487dd149605b451283bb03a60dbc4d1416d82d6020c33a81090fba292c3d982b1087e00ac193816d077a1a8c139416d864e19d43ee81d313460d740df8a38821319d40b587b30562020c21e8431003e00a4526816d047e142c08481cd03a601ac0958571134a034c43f41098cea05ac3d982b1010629347fc867502d61ecc0418a4d02120c9c158823f02da10f421884370ae2173427892550b3508fe0b68a6b0106293408483270cea05ac3d9826b056201c45c083d115121cf410391a9047e07541dc423f8e7a007c01480d31f69081e21f843d06120e3c2ea416d8cea1ecc0b582b109fa1ecc084873f01062934193826b087e10f40b68a8f0e9e094c83b41bf871e0eda0b6c6230cea1ecc0b58b81056210fc21b83c902da284436f86c11afe13ac19b416d8106293424a810982d62a4c0418a4d0cea1ecc1e683c9144e0c640df8f7b151e042432386730cf62a245c08f831286244c579923d142104260b58a930cea1ecc1e683c9037e3dec54782b1021229ac27e8b810c9e020c526832f144e1c7c18c82c502da089412f41bf821229ac0b58a93144e1c7c18c86750f660ac41e489df037e13f45c0865b09d61d6c53b894b1f3621a454782e724d228420dfc9df021229ac0b58a270cea1ecc15881bf09fa277c544864715260c645c0867d1f060b9c4a58a1110d249a20dfc647021229ac0b58a93144e1c7c18c82c50cea1ecc15886610ce22a3c5c0822902db1d1428084eb0eb6262453b894301c20fac4898f970f7218b2084c16b144e19d43d982b1040e2a3c084816d13be08fc33881be847f277c54983190e3e191c3ad894510ee2a2433e81f90a1614dc4c4416d8cea05ac3d980710ce619ec54483d1170104261038a27010629343d9816d021208fa0b6c207151e289c0b58a930cea1ecc15883c713be0bbc328816d03de07cc1df86b313f105b651383190e3e1d6c4a2887702da46b211fc083149a19d40b587b305620cbc12c81ef0776069c0e681d513861b6c4c44109887e10dc084822f0dbe1bc2084c2f900560094084823e840f05ac5498a270e3e01c41e683c707923dec173820713be28443308227056e46e45cf4207879a0f247bd89df144e00ac00f8a89043e0f4432b81f914ba19ac6a641bf970205ac549871f0a8a252c43483190106293433a87b3056210c400f8b4703de07cc4fc86b305263fe4035416d8106293405a80b3134a26240e883ba82d71ecc33a843d0862007c21b802902d605b428785090cee140c4c484f715023e8c535856914ee164451380d70af203840598317121e39bc47285af1dcd05b60c2816b15121ecc038843d086e0f2452e83d1059a29ac15a866909da2a045478a770b2215e41f58d7882d70614135816d0f6619d43ef816b14f613fc1aa850d030a28842848a5709fe299400f80290792260c06b80b3037e19a454285931a0906fe27f8a65130602cc52b83c707923e520b5c76f0cea1f7c0b683330f661d14038843d0862007c21b80290e4205ac28785090cee140c4c084f71f46298c2b48a6f0b22287c06b848f016606fc7398e710b02441c4dd912b133905ae33a87df02da1ecc3a2843d086e0f240b58251056a298c283873109da2604560820714de164433489d701c229f419083eb0452485c62c8d7912321eec44542b584d605b43d984ff06aa143427f8a1b056a07bc0fc89d30cf2096a15ac4ff09e6298400f802901ae06141e683c9056a274c33c8f7b14ce192c1f58e65015e3fe44cc42b5943600ac00f83c90482087c6a2910507d619a4533425194aa13fc528416b8cea1f7c135816d06661ecc038849d07a2295415a86470cd229641aa8a1902d613cc529416b8cea1f7c03883d114aa0c34128816b12f50d563a5843f087a007c014850d0e6641dc3c4838f235224ea186c91915e6042450142b580e20f4439086750a1a3e8c279897b1432294c059825111b61e4c79c42519092067c0d383ba837f0b142f485df227214da0b6c7b3010601c433a835509fe290409ac1850a12291c08cc3d1147d020e03886750746020c3d987e106aa04d428484ff030a297453583d11511020e1d1867502322a5c0b68a9301062a240df86470c9210bc5b741bf82322a5c33a816d07462a4c18f808315121c6c0df814d1226250c3ad41bf82322a5c33a816d15760e8c549831f0106) (ReplayFast.packedGroup 6 0x3f041d74297840e020c37286e70ce619e433d83cd07923dec5238a49147e0a5c1ce83e9077a0e8450043e9878e0f2476b85ed1db90ef61e383eb1486052c4d980750773385c2038e188297020c1e583c902950e761e380011aa50a5e33d8a3f079a0f247bd8a4901061b9c33c83cb004a10dc14b800100fa0bc41f58a43029703d427485bf02950bc61e383c91ac90a5e3398a47079a0f247bd8a490b9e19ec51f86791496020c37287db0c8e0ee452183eb237e250c4898f7d0c4e18ac14b822505e2280426e8afd055e0e74527858113650ee633d8a3f079a0f247bd8a490cf2292c4b38673148e293410380830dca1b9c3ed8647078e32f41dc89791562250c4898949140208ac5799213149e0fa44008a45091606f414f853f1ace36240d48d8a8773293421e843109de13d42b48a41148a151c983439f840e020c373867b07720e7c51f83bd1a8e023c67243b9878e00046a1439f873e081c04186e50dce1f6c33c867b0772296c1de82b908430e8450743bd878e0f247608ebf080e3af21dcc6790716191c18f8757129e228c4a5890d06c619cc33d83cd07923dec1b883a113fa28345058a030652173c2fa83d121b628121d0c22f197a0aba1cfc20701061b9437387db0ce619e433d8647079a0f247bd826b087e10f41e58a8f14ba2a4c54485cf063e1c6c3ab894b129e243445185f500020f445358371142208bc57e82af04ca1e241848a3b0e2a1cfc1a58a2686e30ae45ad8ec1011a384a103c3710416081c1458f7e840f009421b807f04ca0e7c5268207142d0e7e1cf887d144d0e7e1b1835114290dc612a81ef01061b9c33986790cf6191c1e683c91ef609ac21883c7003e009421b806d1efe000403f807d1ade46f41cf8a8514ae27cc523837114e10e7e04187db073e27d44fb89f913d2173c38c831f190a17d21cfc3c707921a845268a8f14ba29dc1b8c2bf06e1020e04180c514990e6e0628109152d0e2e1e683c70e2e1c8438c861f150d0e1e4d88357135d0e160dd80e11f190dbe07081bb02050dae1e383c907ee2de21b3c2e7151d072e0ab81ca86b300ec85d435590022dd219bc71d1e710cb639f8bd2862f195455841e98fbe07a2171c32505c50c361468ad085ff1c742a242f3889e36ca177c22f230d0b3601e92e2856b1cb43b142b188fe18ea12cc3950db903163c580c484a7007486040a78062029a119c51f241d088e01c84b6842300ec7a741db889a472a0e5c4530abd06d622988888353113c8aa416b88a642120a6c4770a4904f622792e0826f0f1411940fb84ee47ba062c0c502d60eea071cbd913b2272c0fd89c6818b04240418071079a0f2c52780c5142e038c0c28a4701f60f4452087311f0a081a07dc08301c604dc522823f12f2031421e8431147e140c2b481bd01f504de0718083026b13fc520813500e1038e04180c5142e042452780e31f32081a071c0830cea292c3f48a45018a285c18c82c50212293c2ba85890b1a290c4d9820701c6020c52587430cea042452783cd07961e147c2912d24921af43668b7d16de0e2c115881905e6245c47191b5121e291c39d8a40818b04240418a4f0cea0f341e5813d14961c643f48a45018a04dc7c28aac826f020c0b5813d14961c6433a87e9148a03144ca8109149e01c421e84310e021cfc39e8137148215c452389b30a9a0f445b084f10b9a290c2ba850b01c613640588978818b020c52586750212293c0628a4103522d842788a43036a1c0439e8137148e26cc07181cb085e2dbc28585f712f20c940a682e28397020c52586750212293c323867b16e20c8c3ad814d9f9e250c2ba8913029a1f420daca4b16c213c4521874305921d341e683cb20ee3e143b68a2b058e207c3238bd10cf619ac5238b7116de173c1918abf06b106a604180c51482292c33a8109149e01c41e6801f080a0f440d48a47085e1cf42568b6f03de084c107864f13d22dc458f8a010da615b2062c3c7079603342b180c48353020c525867505920424527874d00e20f341e583d1148e1cf433990771f0a2dc45158545129621a40d4900912f106a633a867316e20cb40418a4b0646191c3a183c71606093c4d981ef17961b84898413d810606a408ccfa300e2061433b813d0232291a0d4c0831f4619dc51f8083132a05ac038843d0862061411f8a4712f20f4452084ff148a15bc2a581b51a6905ae0848083087a10c41e481a702d606a452781cb148a088c524823f042226540ed856f0a96163c07d8a431f4619dc5a28a3e8423020c0d4816b030a291c03882111f4604f433b811982322902108c08302d606a40e58a45047e069c50b821101f508fe0c28a4700e2141c52083d10a1e28fa07dca17030a291c038801f005225e407d8a4101ae151c1e880b3147e19dc27b8e71148617a45b240fb830a291c1e383cb0e62140c2689001147e02b407d89ce8423020c0d48109149e057c211820786ae28aa0e5c083035205ac2798a43040e009421b81c700fa072c0b28f7e839713fc52081d112f2123c39181a70cea2acc50b80b30f26072a103c1a9010605ac27f8a410e4613cc52181a7132a153428689951482123c4bc80b10397084425841a982d604240d482ff072a0e3c1038a3d0e660d5c51441a982d60ccc1db416b8cea05ac3f48109010606a45278a45039617047cc41cb8cea)) (q (ReplayFast.packedGroup 6 0xe441bf903b0f2e35621c8c28b1d810e3e6af8d5d0dca10c400f840517aa00047bf806b1aae3584673837f0d02018481d8f6102ba3564680841b1a310e361058514870f0e4c00f8029064e0b7c16e83b522561cfc08380d2870343046af437f811a34b21bdc21302950dc64be81bb14810da66748ed886c708a47dc435d878e0f2442343579aaa101c6ab430b806a437a178c71f04490abe5078a4b15ce270214fc3cd078e18747ad8616852f17b46a942919b12097e0478cf4836710c400f806b087e00ac5ab8291034b0e440d9414b879a0f1c5c240f3842a03cc0d240c380d63dfa046c08d19cd02260a580c314ba0f2404483c707ed095e5228a0915ce26ea112c319177247da105c3cb079203d42744207887a10dc0c78596839f2a542bc8a7e82f30c9418e8a4a818702241e483c70832030c0e7808916e628fc3d9817906522eaa0e7c08901861ecc1978178836710c400f8b5700d505e61e683c91ef610fc012843704b6097c117807f0dbe3dfc7ad86ec8187031404483c70792030c40181b28187030c0628089079209041e38179034e073c3fe8801103e081c0e08662840f2b5c5258a3f0c9e22ea0e7c1a704820f1c1e48a4f170e070445d8a83101e2a54327841914bd05e6061808902f20f1c1e481b3903e073a0bcc089078e0f2420c8afd018a1ff43ed8089048210c41e3801f07920fdc7bf8179147e280c52d806d05720dfc72586fb0959030e0628089003e009421b807f0186052c0d982070da61bb4860825b03fe24948b990b0840f0f1c1e481ce83670f1c1e481b3039f0fdc52f41b3886e009403e807f04d61d3440083350211052e044881e821304240dd81bd148904264bc81c11301030e21b802500fe08bc197825e8113022406181090cf60cbc0a58f7f071e0ed40628431078e007c1e5806b1ec240ec0ae81cf23561c042688eac82970224084838f065e09ac012843700fe01f411783b5215a062c38491aa81870224084838f0ce619e432383cd07923dec21883c7003e2a3c5498a8901861f6c37386e510062a5c8df894312262bcc508822f055e09941ce800100da36bc4fc410982961b943708071018a04240008741152d052e33d8089065e19cc33c8647079a0f247bd826b01861f6c40a8803029606cc5478a93151228ec54091bf1286244c7ff8af3243e495c5088579138646f453b41b38c8e19ec33c867301120cbc35780c3102a200c0a586e70fb606cc0d38207145a28d451c8a33091646fc14f89430a963ffc4c981e9225626c2103c74507620f341e48f7b065e10c4012843706ba0d5c103912b039e01f44a48f7f1ec2488c1c389fd144a288c4ba822b0e322cba103c431003e01ac4c8820b052506ce044832f087e00ac58083b482972a5c54a8a5f147a2a2c541848b02962d54012843707260e4424b89c50366284a0a5c7db034e0a7c2a5854706ae269c536924d1451030e04480c502123f5454b40898ce619e433d8647079a0f247bd843f086200ac00f80830fb61b9c3728207018601b411289f313ea27dc4f4871b063e1d5c4a788a30112052c1384089803e10c403683c7004a10dc03f89e30112374c2f68370829727ac0128437072e2524000807d02960bc41f589ee844b10fc1e3802b0942000487a40c381061b9c33c867b079a0f247bd8025086e0e7c14b80c3000201fc03e82650296095c5478a5d044a29da12bc00106a228dc5168a31044b0fac17840c381860e7c14b820701061b943ed867907960f2415c822506260c7c18e8a251526283c4c38cb7045e2bf4157837b15fe29a454a8307138213a41c68a74844b030c1cf82970572081c04186e50cf21084061839f052e0ae410380830dca08941d08a10844b081c1cf829701860ae41b180830dca1b9c3ed86730cf2191c1e683c91ef610c400f838b0eae250c4898fff0616052c1bd8a0d1416281c1b485cf07d61ecc92c862b102e15d41128f7f04ae01ac0e38b1086f708bc92043698dce0f245068a0b1426281c40083eb14120bc424585ed1e0d0c2e32380830fb6081c33c86e707161d5c4a6890512863ffc1cf829701860ae41b186e506160da457e8801135a28240d7848b0b6a15d41a890b113fd0da61d08a128617030c1cf82970572081c04186e507960f2492c8575074226b42c08a0709d20bec185436381061b9433d8a5d140608bc157839706a228b2061c39f052e081c04186e50dce1f6c33986790cf6191c12083c706c605e452e8a5b14ae1d1c1c5831f0b9e1d5c4a1894f11460da40e081af037629544da897b100214041bd814b018629440468a530ede123c641882086f73b642f68ee486d30c7c2568b5b06f625245014363879235541cf8297040e020c37286e70fb619e432383cd07923dec1e383b907022a3c546838b063e1d5c4a788a306c60e845064363951a0c7c54780830fb601d45ad89bf06d20d8c0dd814b1342288c577898487030f1c1dc83eb01061f6c33986790c8e0e041bf83e900ea052c4e08495095b0c7c1d788a1128e1d5c38c871b151112560e081af037626ec27a896c87d30dfc3ed8a7514ee29c438c831f0eae250c4a7891311462bcc1d78a7903822004537438181061b941c08a77140e08bc157839706a228c21c0c20701061b943ed86790c8e052c65e8949141e28444d68719063e0e040d78757077b) (ReplayFast.packedGroup 6 0x41c0748084815f02bc041880b077502be041880b093a06e40e290bf087e10f40158029039a02bc4c880b312d607240958fc31e4502be0e6801f093a00a40e280d9037242fc218806b087a02bc0e4812b10fd073600f849d0052071406c81b9217e10c40358025086e07344ce8f7f00fa062c43f41cd803e127401481c501b206e485f843100d63dfc041880b0cea00948b981e50b561fd20e2c08310160eec0418431003e07140e6806d20763f0a0e6c437004a08d20dcc1cd093a020c00f802903aa3f1c0dc80d3060e03020eac01f01be1274041802901b207540fb81e903e507de40683bb0b8e3f0a0eac083101a07545ef41f3848200ac00f8219093a00a406c81f313223ef44b541f3848200ac00f8219015e33fa0f4c2410056007c10c83cd078e038c39a81d38d62187a0e6c083101a3fe20dccfc7101a007c01491a91e9a075406941a583de0f341e38a2503f207cc54389f70e6a471a06fc1a501be1f6c1978bac81bf020c1e683cb01be27843a6877904b209ac36681b90e2a276c48987350e5a1ce44a189d913ba272c324918883731af43bc874d079a0f2c1358c1f0d9a1c544e489db0e6a1cb411589d9236a277206fc36b034a1f6c04181b913ae06cc4ee849d003e00a432383bb034e07540e681d312de034c4d4898d064a02c406f8fc7166e272a0d9c071030a14240d989d883731f6c03887e313ba061415a89d90cee06ce1e889d0834b020c4058674829707a42bf89a8818b29ec53f8a1f0e360892044c2c103823a7a041c08903ee020c0a580c50736277c15b876b1421052e0fb8089078e0f240a5864706d610641fb82c1056e28fc501881105ce2c3452c414b8112052c4ef808303ee0f1c0d281b3062a3dfa0d2c437004a01f404481f70106052c4ef81b9078e06cc1b580010dca1d940d289cf100627840f48d6b22e60b7c6b341e98aea15e410589d4834b277c3ed81a50382277c4ee8719063e1d5c4a689050f2e16ca0d2c575041627542bc89e1216206920dcc9d7102a273c15c82bf1392271c13281a586a227320a5c1f705820adc0d2814b03720b9c524881514f906e650488151401052e0fb82b7034a06e415e82c10fb6093c50088031022052c5098a0f06461c64936894312963ffc43481e9135a09742ba85790416281a12ec7db04ba496a127c7db05ce29244fa880310222a44546871924da250c7ff81e9137e093c90f8265146d093e2ba8579041629ca0dcc367142106960fb82bd05821f6c04183c7078208a40d28969149a200c40a8811052e2a5c5408a9306460db43ae81b91286252c4a68097091621a4482824f0b6629740f782eb24622a220dcc1a503ee0b045268803152e2054540836d10222a4c191829712d20af43ed83c10eba250c4a68fff120a16c40dc82eb21f90db62ba857f0af2270c1058a768373487c2da81b906e90bae2298fff12261d1c2e7871b242e24dc23983ad0eea15dc29087c105d6208218ac79706290da61e383c9083219020d2c1f701060a5c3cb81a5062b007c18a8001260e40ec1b18d33011633b21b1c09716550c561e3801f1ad2359c81d82df812e34ba14bc08303ee0f1c0d9cd6f00020a420d2c08303ee0f1c1fd836c8297204440a81f7057a1f6c04181ef034a06cc0a5829713e506ce3ed8815102206940fb81ef057a020c21883c7003e06cc03689f117b248c44f581bd9efe122c0008d66836707bc40888150fb6020c14981b305be288453d8a871bc6253440e81bc85bf20540f78811079a0f1c918861f0e76146a0deca21130606f416a80fc834b07dc0f782b7057a020c0448431078e007c2ee81f905be038c4fe8a29143e289493789431ffe07a44d7829300d606940e28975037a34bc2f68d3a85bf0a5c4f889f713f649bc4a18fff03d20e1c4d54297864e10fc218802b05be0a4c16e87011ec245045a891ab1601020e0fb8089079a0f1c1e4869901061f6c37386e306d610641fb863d05820af452c8a5d147e27ac401881510221acc52f8a5514b62e8452b871924de173c4a1894b1ffe24340f485f1136a07bc0fc83871431020e34c8089018a020c1cd89df072a0af415b89f914222cd435982e7144e2a24547831503f21ca432685cf045217c4488886d049d07de0fb8089078e0f241ae829706c60314041839b14ba0e5420c866b0ce219dc3238a8f15122a4c1148b350e36289c0fc8da286c707dc1ae83cd078e0f2437386e3083218f452c8d550762357214bc9df06d61b9c06241f781120f1c1e4838f03de07dc14b89d9246227441ce835706d10a5e1e38d5f052e0e3a0fbc38f078e357c14b83c7072235741ae8d5f073e0e4c3ed838f03de0d8c9188ab90296198450c8bd514b2296c0f98de303ee08a478789430ba21a048c943639aba0d7452b866b0cee2a141c58363150d0ec63128d60873f0e3c0f7839f15120f1c1d0c2971abd0e7e1e3923106ba29721c9c38f03de02241e383c900e20314041839b13be0e5459a8a2703f22a24918835714b90e3e044838f018a0e6c4ef83930c8e10bc547864d0ca22a240c28a92872702241c780c513be0e6c06286f306ba1bbc52e86d30ce219dc5088a8915261c6c7d7438f871e0e463238431078e007c1e48d5f06ba10645ea80010bca3dfc52b806d05160efa1c7c431003e357c1c7835d14ba2f540008f7f00da))) (q (q (ReplayFast.packedGroup 6 0x3dec07486b5052607bc13a80c5012219d43fb88050112069c042843d086e03043bf8ba30662099431081df0b2e1c5c3368105141e2a3454a89c105721b042bf8eec820b009421b83cb087a165c076831f0eb2250c4a78fff114605b40828b5b1425041618f83830af204143e18a670d8228120b6cb5b140d04162bc88dd0f8626fc36089ac818303cc0608a21069628d2079ca25069628e2060c0c114460d2c51b40c18e360c7c3c583c70c92173c0e28943129625147ff890d10ee17c417980f3142a46b405680c1097e28bc29b897681e70f041be834b12ca28a43bb921f0f7e15f42bb83ac818b024433a80830fee20140748085079a0f245228a4b149e031435a829303de03cc52381051ef646345248a170bee378c4a189451226223443b8af3235a2804056826502e628ac08b83890eee0d0a082c085148e07bc33a8083100a292c21f802b0f6a273c198832324de09cc4a582e710d2470c52440f381061ad404283cd078e1cd49008671037a28fa062c085012219d406286e706d103160488675018a020c21f802b066209c2062c08513d2020c015801f0e6a1ce43cf8a47142e0884079821503f609fc6e74091810a020c21f802b0fb602441a78fc30209024e21f802b010602140e4409181063f6404187db012205b47e180928123020c39687db04d60aec0c28090812702140fa89ce8123020c042812f0fb603a404889cf148e05d408c8a1703f23502048c72d079a0f2c13587150efe1f6c0ba8fc324a22ccc1af89e513cd022607480850106024c04887db04d60aec1a780c50756020c3ed808504d60aec1a781751fb203143b0818502e205b40ea808882e3020c53d816d02e105d67ec802b003e3f0c8e041719d2e07e49288a1e82db0ae41608b7f139103160c280831fb20214015801f0232285c11f89cf148e087c08481f91a5502460498083079a0f2c06282cb012103160748171022e19d40628085010610f495688050fee292c51c8a9506fa1ddc1a1888f12b61f042ba81cf041629d2062c09301d20214041843f0056073433a80c519260aec0b8817503ca05b408b80ad13e2291454186b5063e0e0c19887af052628cc3b681ef04e60d0c173889114fa21e44a391ad038a287c1bd8a7a82db03a404981cd0cea03146498083057607cc1e683cb03ca05b40fb89e701231dfc048871483ef27ec1c18175015a0c7c041843d067a1ddc95689e50d1e03344b889ed18362544070894313de3ffc10585750f8105b60748175015a05c408b8093039a19d40628c9301060aec0f9843d0d6a0cc43d78293255a1db40f7816d10ee223c8d681f706fa0d0a0fbc083142a03348c6837b145e273451a871d05822d3c124416d863e256c4a2895102da28f41c187c10aea15e40ccc20b146105b644f895b01060df41d7834b033207dc90f857902da28720fbca29019a29b20ccc901041615d40cc83630b6907ce04182bb0cea021421e8a4f02e2045c0f289e90d6a0cc43d792ad14561db41c48343111e256c90f81e98aea082c0be41e583ca32446e2879905123a8a0f2c77118f21e6413f8ada839b1d4c0e640c5810603a40428109018e1a3c3ed81e50382290450b81b10e3a26cc8f28a2b02ea02b411281ef018a0d4a0f2c083010a04243478a45143e06bc0eec9bb23ca0d2c51940c58d6a0a4a049c0e9010a020c38b87350e5a1ce40ff81dd01261f6c3cf8175015a07940e08a7b143e03140f781fb052627c20f2ca47142e08940f781fb052627a20eec0851496070453f409381061cb40428675069e07fc04983ab1489041660f826c8127020c01284370b5e307c03f8105012507562d58e9c81d3021407481e1021207fa0e6c08501060b5c1a741c58e3619243ab412f8e961d341a740e9887a00a4074812b025e062c7bf41b9810a020c4ca899d134626444cd87ef23ee06e433a412f805210f4074812f2566020c042843f0056071433a87ad1f861eac0e4c26d183e0d3a0e2c43d01d24acc04183c71efe07fc0488ae1046e1e6404b80011bb503a604280e91b7626544ce81c103fd06e63fb894d134e24142bc85b481d3418c074417d948615e4527416d85820afc0a5918d13de15e44fd414b82962782083c083124a1eba074c083010a07748738993010a2654041834b021e044c57c8990810b10fc0158b0b0862007c0e2806b01060214406816d07750216218801f038a01ac04183c7010a0ed41dd80e905ea1e64570823703fe0fec1f94085810a020c0838a6302fa29b40dc880b076d06e61d983330cea1f8c534417d838a041c85f80851332020c01287fb23460edc6df9173031e06e46fd4107804a10dc0be8261020e05f404181c50372007c01480d103b243740c58e23124a13140c882c9086e009403f80830c421c246e041b9803e00a4781417d8862007c0e280c2820f10c400f81c500d63dfc1e383cb01061cdc26880830e6e10c400f81c500d610fc1e684370c32041c03883b700020bf470441078c3210f41e683c707961e6c7ba871507f605f2074c2fd06120ed206fd1e504e1031e06380c18e6e02be1e383cb0ace1342042c0830056037c12080af0e723f1c9318327010a03040b3880b1f861eb4358821a818302bc04192630862007c91d8025015e020c21b84b30c19021604180af1f8e1274218801f086e00a403580d30182) (ReplayFast.packedGroup 6 0x2be0578091812242a2057c08300ea1e6c3d083cd079609ac38a4091810a0424044807501061e6c21883cd003e00a42b3806b01a2078464984650ea21d2c6448c7902a606e404a8c908113020c03a879b0f420f341e582c90e2a0bf457c8089098a42a2044c43d08621a3c7e84075810a020c218801f011201ac036809105921ce434780cd231a0aec08480af00ea03041988131018e262c53689e1063a0b041d7875f114202b44a38ab312a22a52063c07501220b2404187390576007c218808900da01ac05780c1066204c41bd868f010a04248c680c71302275c5198a7b0582033c5a78af0818f020c00f8431011201b403580910e7202bc03a80c10f5e1db416482bb066204c41bd868f010a04248c680cd01be0c7406381bd145e29944e9829d019d037e4bb896f05820c6c1d7889d1ffe495c90f896d0aea15e4105897e818f020c00f8431011201b403580910e7202bc03a80c10f5e1db416482bb066204c434780850212463418e81bd12a2037c16080cf0ebe031c51c40df815e19d404180910862007c044806d231a27743b2836a819f0c741e583c905820ebc3af88a1113a02b44218fff15f22acc4af921f05f62c7453a4075815e020c04882c90e720aec218801f011201ac3478085021201b48c680cd148a01d44bc8a41139e293c5158321018a25744a3884312a203f452580c7815a2aca048c0850122020c0638a4f01821fdc3d640c7803e10c4044806d01061ad4042809100ea28ac50b8a4501061eb43ed80c512ba251c06380850eca0da2063d1f7149503163bb83890f66495c3e081e9136501d60428a450106007c218808900da01ac21f843d078e009421b877f23ca099408a807d1366280452381b100ea338c0ae8423149e165c83890c10afe389471f85ed1c290246041801f08620224036806b0122287c18980af0cca29fc38f8759129e228c1a58a3323ca09944dd8a09035e2d6a057c083003e10c404480cf00d90246041801f0862022403680cf010619d43fb80890106024405787010eda1dfc09880c7154e03cc06289431ffe037c1a58a290f82495c2ba8579135e082c50e40df947a1f042ba857f0af206644d840c78106007c21880890cca01b2062c75923ee1d7438d8647053e2882057c0910182020c00f8431011201b40358b6b0f5e1c5c39680af154e0704062826502620ebc45089470eb203ca062caa7018e031445040c7875e2d6c1c18a12818b2a9c4a388430eb229a451289870166039a057c2c1057202440608431003e0224035808300da2dac3d7872d0e2e02bc323851b0cf627240a589e113ba099456289cc815f02240608083003e10c4035809116d61ebc39683c70792106428d4091818202bc04840c18106007c21880890d6a01b2057c083003e10c4044806d00d6199405780c106962892060c77f02621c4438481c1063e03d44a1894f1ffe228c5ad83af05820302057c083003e10c4044806d0cca1dfc098876d03820f341e58025086e0f2451c8a15147a0c7c8fb8943037a3ffc7bd87c10aea15e40768a308123020c00f8431011201b4035843d004a10dc3d781150e5a02445128a95069628e48f2826500fa165c4e08a0f00ea15fc15c8e1c8123020c38b87070dfe10c400f808900d6031c0e0831f0eb2250c4a78fff11462d6c0488131075e0b0406280af145d031638386ff01830d2c4e58a2913fa495c19a89ae815f10f41e3843713fe273451a8a3d05de0cd451689b10b2e122c1e8857f1df1024618f81c1010610c400f808900d6031c3ac894f11462d6c03683cd079247941328105135a3dec79682c1139102260488675011203a4041843f079a00ac1e4826b100a1fdc06280c1015e3dec06f80e304e103d606391f70eb21c7450d40e3810a020c21e83cb004a10dc8f281df0b2e031c07680f506be28945148a1b135e038c50e40df834e021404187390d1e0ca490e80cd03be2be410791e5015a04c40e180df0e12041a0e1c1c3147228d451b831f077a07120e1c34d167a27dc4f6831d077a49aa098c38306fa28f206fc1a7057e0ae44fb89ed12e2278c60d822f248e037418740af8182020c04480e9010a10fc01580af0d1e037c0ef40f593ee27ec4f689ab13de038e18f88dc815f03a40448091018a030405780e30cea020c3fb8805004a10dc0b9820701ea1dfc5d1823481eb03a40b98089087a00a425f838d0261038e044801f00522d72057c02b003e086433a8083100a021439b80af018e02b40ad81df21ce03d40b880e305e20d7c4fb4171879a0f1c0e940f593ca2852060c0910cea020c402826b011203a4042843f079a0f1c01586b50526030439a811524020dec10683310e1219c4139817103be0cec82980f51b823dfa0b8c025086e070c11a40c1810603a435a829303de031404886750fee201404481a7087e00ac00f80c10f6a087c19887af04e61db417380cd02e22a1c5468a9513ba08a432683830582219a0b8c31f02e2073c0e4894b037a21a454891c313c1073e18f8a8b13b229940de877a819b033405741c9a4de07144ed41bd8706250c4a78fff11461f040bac3af0582052a0b8c31f13ae29ec32b82c116a5030604180c5012219d43fb8805079a0f247bd918d018229fc5418a7b143e29f418f8649038a250c1a5891314662bcc1328a088183020c8c683cd0792)) (q (ReplayFast.packedGroup 6 0x261c3f2898a815f1274048807500e219d405780b103560f443f28a5a818f01d4036808307960f243bc8fde8183024413580750cea020c39a82bb0182031652d87e514bd0306041875104d60f341e587350e2a1dfc04486610ce6191c0b881ef01220c7403a867500da0f2405a87450fca27745468a3903760b045a38229058e21947c682e101ba27042c584e8816b020c39a80890cc219cc13582bb01222a544f08a910e3a0b0411491b88163024418e849d04d601d4038867500da020c1e383c9150e295c0dd87e507ee06ac32387f9057626f443d80b08167024c24e809104d601d4038806d01060f341e383cb0792145c3a5872d1fb2061438a82bb03661db43bf81ab06360b043a280af037602cc52b8a7107ee191c334838504522a12059c3d10e4e28b452982c7091e257c41f8845104221a42ef85e3049902be4bd83d11305024e048806d0a1213c42858093063a0c7c4c34093812201d433a806d0106024c057873501622a1c4c18a71058a06ec3f280e1033e2a2c3f8883f0ff2307c32389bd141610bc2f08a84815f024403a867501060f341e380af0fca2a1c35886710c2d02be1358083057602bc3388a8a81631cd439c8a20815f09ac04182bb01122a2a049c3c70792024c3238418812702440368083012602bc05a80b312d6048c1af8970815f024c05687270bba01b4041802b003e02bc51289870e7202c44d1812315f20b94194821c815f024413580750cea020c3f2875b129a207405780c114f20cac50e40c186de0242057c26b010625d4195898a81271c9c048826b0106024c057875b129a207406282bb0e7228740608974818b01d433a80910fca29e44c580c183764992057c09104d601d40368083144a29d44c387390376038415d80ff152a20fc4208f7d1f96243c1748f390aea270429e85cd038e268c7e1836513ed024e048807501060b440498a75130e06ec0708ab703f606944fb89dd0d6a19ec37940938e4e024403a867500da020c3ad8945129a3f2c40e835f07560d84049899b024627ba049c07501060cdc0cf853d1f8625c2048c07500e201b40428083026a292c04880930e2e1cdc39a87391482291c50b83d1063228fc278850b0eb6290c4bc894501c202cc7e58fcf0fe20cdc2ba81a70a7a1732049c08500ea01b409a8a4b012602bc3388a470e3619ec4e783230cd6292413580830576293c048867509fa13c4285875b1482290c4bc894301c2244c7e787b7126d02be049808500ea01b409a8a4b00e2020c1e383cb147e02bc4e78673148e0f44520856109a213ac28080ad148625e407081791f920c5a057c085012628fc0578a4900ea01b409a8a4b01060f1c1e58241064619f40b881ef168e21ac436881d129e0bfc520856109a213ac28080ad148604044bc40af810a01d4036813514960f341e482e71ef6198450089cf148e0adc113871b2371024e04283688123021403a806d026a020c1e683c70c8e024439a8db08123191c52585f7148e195c56b408981060f346e1407581062024036c085010601b40498675100a292c042806d012619d40448a170e3e0c6404180750f361e84522853d087a0f341e58437079209ac3fb8715149e1d443a79037148605f45248cb301221d641f58943129a28fc7ff89050a0a03142d990bf145606c48f289b28127024c042806d01061f6c038826b015e0d3c52587790576307c7d887370e7228045238a41142e0f4451f80c70182273c32b81f91dfd030603680850fb601c4041826b015e0d3c15d873714820f343bc8fb1148e0f4451f8739142e292c60f8a0101260f2406040c7948e292c1e683c9056e273c060cf7b0cf6292437585f70b9e08ac35e8b3b231102be041872d010a01b40e68a4b0fb6024c03a80830862007c01487a90efe08fc08480af00d626548c081e1198e050c68a40af810a01b40418fd9139e08fc4bc801f01261cbc5238075005600a42b381191482285c10f80d71f3d024e03a8085010610fc21883cd086e1e8c33a812f04d63822036c075010a020c21f843d08620f3400f83cb086e02bc097826b1c1201b4035856b0e6e0aec38a834f0efe0cb47ec872f195e03aa036c3cd087e01d404280af025e10dc218808304d6382400f809300da40ec1d583a90fb601c4761828b0bd617b474b4093879a10fc03a8085015e04bc21b843101060ea41358e090fb600ac0128029012603041a78c1f00fe09cc8f28f990846485415787ef04ad030603a80830056007c7ec872f043e2acc0b38ae081270f3421f8075010a02bc09784370862020c1358e090fb60f2c14980c101260d4c39685d30e2a2ccc3bf835f13cd03069288b98815f01d40418431079a007c1e586750f421e6c044826b05761c54057856700d6030421e8437206e1d2c3a8853d018e033c1b080cd190213140a98c8a819f268c4c889a713360c7c38f85790479033651485791439031e50f8361133903060db81c1133902be03a90bf0cea022404187510e961d340578a1f14c62a0c5378a7f062623740ee40af8cea1d343a880af011201d429e80830382030418f80f5129a253c48288a30b6616dc24580c714f205b4529838305de05d2063c1c116b615e42bd8a1314be271417791e513c204c416083ae818310f421b90370e9a1d2c184875100522a5453a80f30af247948ad91e1192d) (q (ReplayFast.packedGroup 6 0xa34110424f89d613f41ff41cda12e073210ac28f22a503ee2f480fa82fb05f415c824f042a0992162c46325950b0624e841121ed0afe2d692be857b3404696912f1a310aee6ac81571a010ae60be824f042a0ad61b1837e855f354c2068d5c853f065c3e7859484c316b498540dd888e0372127c27304c2093c6ba429d9e96414214cc52d0a56449c266420d812a35720eec45b041a14e40ee429789a6160a130c26104e70e647bf426d82ae3b4a130c261049e09a604a8d5484c3093c66740fb81f6124a11cc2d502a608e2127c17d049e0984132c22f19d909861f380c1012e0dfa12ec283049909667e2880683b7129c01c81da84af147c0ab8ace849f093c0bec6872516416c01186b702f909466328c53012a30ea0bcc3a902f1093e7bf821588c61a1c1478253159a01bc36a815d042909362f484510615092e14a88ab0b2909260a389388423091413b82d50421090604a8ccc847f2af466f41ff846e07fc570809719a103260ab80c8847b340404a8cc284732bb405e4235812e0302117cd57011634ca116c15707521e4c83588f102f108ae76988f1244d08a60b1845f00dd03ee7a280fa844f171c60a90e5021e13143d192d2844b028c0ad90dc843f0564913421b832e24fa10cc4a3095616ea10bc33d22cd007600e915e842b038c07f420f814600b20e2c83510ba0712106d12901fd082e1058d86835706ac2338e9c8417355c1228d46840f00b424c80aa803f059c087804708b2133c05285c721523c9400f86148407051459142019bfa13f485941fb89721f3455a41f98a4625520dcc68b037107de20b8dfc83eb0a643de86c883e7026c09f80bc83d304cc0a38157198a40ac661400385aa054c001410b8226042c55541e582b23b4a0eec4b907b90756430800483a713a482941d18b56167c6b184d51ab5073e22384451ad107361728b8a8393120c091869301c5071e2e5848705560ab48bf9208838b00dc0ab827705aa2bb413b82d520f5070e17b82dc801b3c4444c900700190706147868d04a64a5a0dec15d207906ee5839162836f120c0db41b98a6603fa0dbc5330d2203fa0d9c4170dd906c62748512835f10148ab41ab874e0eac6b141a588c214a424280fe83471e94967419f864e0b72008c011040505ae3cb804108ba43dc1f0849d0bba3abc0b54199850a267a0c2c797208d05f6154826c82f309dc16a879306f105d6031916a82e3103485c416d88b24a2a00fc01f1649052e00f8b12827b007c57a4135803e2b92098c01f253504be00f8216824f007c36c4123803e41ca08cc01f1e85045600f90228213007c8db4107803e4682082c01f229d040600f901481ff007c221402d803e00b2060c0c103fd03d68e883d281db1e5c14288c68183030407640f38a3e2b3a076cce3011e34b200ac0150852419c10040eb907a02f2074c4a70aa1039e13f87970d71038e96c827081c3117494540c181c2117494580c081c3030469781270001037628f859f0aa9030606e80c10d3234b469e8d3101c234d465f86ec81c30f147a9828b1a563d9c09982750082117422493050f2e2474490892325ee20dc42f90391a2a44f467e803705aa0de41608aed20f5037e202919481bb030434c80011a5d03060608041019f430469d40c18182118c7ad828f0d1a094c8608d2d1a7a34c46978d2b00de2b34138803d088a101c1528cfd019a34e40678d3502c642648ad87010d7609dc16a80c6819f486c3738d3e819b00ec58b40c98a3e167c56440c78ce20b945db40c5803e12d2061c5130cee1452060c0011d5102fe0ac888281771e5c22486a91b92247a05ac15b24e102ce346827281631e5c59640af82822bda049c01f014600f4095872b034609a48454003817e000c05d40918a5e4a42044c0311632019a042c057217a120414a89570805020e373841880eb1d44288407185f632d2036c50b01ad00ae6aa8d75011e33aa014d1451eb204f2012d25d0dce44c200fc09104d601d433a806d010a020c014801f0a1213f42858a690fca29b43fc8c1f06aa0aec4db8a050e722b9c2e081d71f32048c4f28a2e803f00a4048807500da16740428083078e0f2400f84ff0a1a3f640c284f304a20dc44be89d314ca29841fb82c10cb203843348f8d0452299a00fc029012201d433a806d010610c400f802514d21f9453687f9183e0d5406389b7140a02cc28b4025812209ac03a807100da020c21883c707960f2439b856109d6140415d84d1015a00ac0dd8093011203f42e08f611092253c1fb80250d621eb2012c26b01060aec3238025152a2ac45454025878e0f247bc826b0106024403a80710cea0f341e587e514ea009462e8d791aee1c543bf8a39069a3bba012c0750cea02443f28025086e0fac54682e700fe3dfa049c09100ea031433a4089837608e2015c09100ea02c433a4029893a024403a80710cea01b404980af0a1a022401481ab0fca296c1e88a868053024c041806d015e0244135802b003e009401487f9183e0aec39c80b5045a28640e88361019102d603683550106307c3fc849d00ea01c404980af0a1a02240488431003e0f441258a0b01672b9c0e880c2811309ac04187350576022405a8a5e8113020c39a80890ce6024403a86750fca296c4ee82c106b902be049809100ea19d403680b309e6031c05780c10163) (ReplayFast.packedGroup 6 0x3d4c13a846d088e258c8b7817703f64044196891d1025037e223846d008243046af868100c63d9c0998f5304ea167c19a80df0bba0f1488c8d5506da247205dcf6702663d4c13a802b1ac2111c0c98d2d0b5a474c6af868102d602ea015c0411ac2111c6738061056a3d4c7b382750266057468c85232182357c3cb91af0d7224741b9841100550a7615a8f671afa05746808d190f2e0ac2127c28b1a8100b66b0846d1aa6111c665805f1efe00b46af8681049e346429181ff053a45cc8b792b1032a00646aa8295078a04dc8b08317125618946a08f131aba1ecc30785c1082e4bec1f0429d9ac2332c7bf8d5f049e3464291814503fe017c2238d5b0b3e0a7411e83331aaa0f141b983170c6a239c6a08405081615446ae849d0b310a766ad8d611abe051402f829d1aaa0f14119429d8b3e148c34080570902405c3db8d630e0a1bb2127cf7f199635840ff818b12c635541278d5b22f2442c11e424f8d02332c02f84470b3e147c93f81f791ce02fa016cd531efe332c6b081ff005a093c68c81450a4645cc00c8195090a04a49588fe508b611b4629826b219e37048a6812d07c212742028acf0b56358c0898c70805b354c7bf8ccb1ac211b46ad829d1a3205140168d5506c208f40a2851f0b3e111c1a381f71ab90d1e0a2834686c335846aa859f1aa6111c8ac911f1aba3504187803311962094917402d8b3e07fc29e90bd12c605dc0c89101047a4bac016429d83fe332c29e818b12c6355495e8209047a147c2cf844703ee0d1c6ae41f7a1a607dc24e8d41053a15421a3c59f08da111c205830f01e6232c24e8825216623546a042e7890a14d495886c3086a1704173839722fe4824896424f890a14d486741d782ba0d1c45c41bf82b6043c82680b503b2075c21c85cb037e39ac06a8019049d0cce235833282a305440a38d148683433c943853b23761e1c0594317806605141a040df8d02148c97b80df0c6905ae202816a861f102c95d42618f6e401210fcb4315322c8418b8b3e83f7087c130407983f601e210fc5ad043e312420890610a660dba10fc47d0b3a087c81b830f082241843e2836e8597167c6cd40ab9fde0dc2016c48100ae37d42018413237617642eb8713250e03fc05583db0059065e386907c80f301e4208847d1fd2138c2e0906107fa006402d90af0c7e0f8438684330cce16440cb87d3116245fc8174079882611f47f484e30b820ff402d8361032e01e4165437188d6167c950410988ba04245b58f6f20390d8623e85c11fd2138c33380190da24b320fdc48303f610441fe42b182820d820fdc411056211fc2e084e320c20a7c31c917f03f63a420dbc41121ee221422e9061036e48e21b7c885247243da199c59f12c605dc847885510a2134c46783331be90db684f901086d710541fe43698f2e11342f69145069a22bc21592dc869b11348e8914486830a1c97b834c81e7167c07943358b3e147c1964327923a107a17fc4cf0f91092e41788b30ae62b8c31184d304960bfa0c1c2e524a20b7419387010fb1014629383c500664174317811f014e20ac411882703060d043418861103622cc41b805121c2123c11c40a985aa054c05b409188be171c0af809101524a942fd84c30f3a0cd21b3c797159632c2192c27f05aa09142f3832486cb1bcc169c17d0de10146312865f0cba43847f580098e36135c00480510dfa07f4169888a819b102406643178caa103c18b4363889202ec6e4842b246612321b0c181211e473c06e435f87fe3a5407842e985d2379212bc59f04ad0b1e019827900cd0ade31283d7123622bc45382b7126622cc364857921c1039620492a721c20b1c07281e286bb38640c08e7e86ab4a2c6b04353880a1ae21a8c963218e404a1a7d03b1ab107562f382d503aa214a1a6c82324950d2e293828900be116422483c525160c643408373014e247411e908122310cde01888bc866b323c38a43038d0200a2180c8d322890456181830100ba0452199c4050b510cc60c2902720510cbe04a8cd8846b3c3411a41af835e18d2196c885203a12742028ace840f015c240804108ba064c6be8f53217a258c133819104c6081c07f432b8b52379c06e4329880a0fba0e9c2fb0226074a192d02910c60012191c09519a90c7e077812286271154189426984d2333a18cc3191ac10a5e24080570b4a11dc3db88d11192161c49988c30c463c64201842b052d0c6e0aa90311e9603a218cc09519b5086601d82d50136086405e43158bba124a12cc2d511aa3cdc0024171881a09640b8431380660a0c77441e182ce171c872810f05b20782174c5bf0d950afe26f82e8843f14f415f41f584fa087a074c44d01d1072623b81f4830b114c0c241198232072205fc453017d02be01c80ae85d3121417442c788a20b1a187c47d0d39079622a81e483f3114c0fc4171888a05c2071c44101c50c2e22f8f348347117c0d141e38e92078a184c42509110c1e22c84bc8163114c058426f88a609ba17fc17d1b510bde20985da85eb115456342f388aa3eb2178c07d05df062c0ff42eb9eb607fa174c19522d10b9e2e090a285c300e401a8cc285af0ff4165d0fb22860c3a164c46303fd03c6078802c835b2f945f38b6917c62f840d68aa483c3076496881e0858f00d47f842b98086028c82188f4841b083466b426583ce))))) (q (q (q (ReplayFast.packedGroup 6 0x36c6ad802b004a00046738181079e02441578357080a35642cf846f00c2357c1e1814703f208cc4738d61118631b43194091804a357c06d8d5b0056000415a8d5900aa02442d48d19119605744548f47025741646a040db8056009400082b51abe35641e783c304d6036c1ab82af09164a346a881071ac2346468092f711ce368206dc02b004a000415a8d5900aa024468c853502ba45e40c78d01025642dc00d88af115a01a48078f4904ea35640158d01094e009400082b51abe111415d8797235e15640e88d60812300ac6ac8091157a3402048cd590056009400082b51abe015401e816500d203b412740259ab2015401584630122356c2cf80db1a02009467382b504623464097c15d21d9009602a802b00e600940648356804b036c68080911ab600ac02a8f5b1a8200ec6ac8025213a34b206dc21500a902460be8d6100aa3d6c6a084630056024415a8f610576340416a80db080a0d5c097893081b7356401584a700aa111490d8abd0446358c68c80f90b8645f2048c0550056036c68c90c101220064202893106ad036e2428535026902466ac80550056430400c803d22924bd4680405583fe00ac1fd8ccb18a600ac1e7826b02fa358423680551efe03146ad80db080a0d5c157848b1bea258c24084d3012205dc0fd8d1920ca1b1c68040db82fa01547bf80c51ab635840158ccb006a314462684450786036c6b185a50f6e201c37888cb1192191c41288a907aa0f5c24e87270b8e3cc468c8527030e050c82891a5091e154a06dc0551efe03146ad845f19961e8c2e492a51a32305411e8b190dce3574293802b006a111412e8d410d1a0a3449281610d7501560be8d61199600ac6ac8f7f00aa356c2cf851f01b6358c3db81db080a0d5c8ce8df5217a188c26982952009076e6ac817d1ac243ac46588e903c9036e01583cf01b61b9c15740db9ab205f46b080551ab6147c2cf8f7f199600ac06d820903b608f206dc17d1ac2172c056810f01b607dc68c815b22ed07de2e5859f02fa35840d3802b00be314462683cf07860bd4252849f223a1a0c3428083904220fc07e80831551036e2cf802b006a11144b18177031634640a292bb0656232c412884d00ce0d6c81a40559efe11b40158ccb006a11141e7916f22e606546aa8847009601546b190eb2436232c4648d01115222cc1ea83ef0b82043c24e84d303be14543ff859480ab3dfc8b98055009600ac1e7916f108e35547f28195090a314c13585c3204a4824087823d216e16e44538d191166036c5d94161867a177478a8ff4812700f40b0914100d210cc0494131a51205f402b848509c6100c2ec846303720a3c78d40c9890204c44b1402588c63d8401281931c3a4ba46ff4025804a39040648e82804b3d6c2318445079e02bc0a38e57051e1a3412991831e460cac35d8793004a358a09ed173025f0064860410788fa0dac265409f8f1a1a0c42688c30b7641a42c288df013e136a078c0431eee099416c812e817704fc10c4085852e201a03ac46102d238bc48a87370b7a14a42418107206e0ba409e40518f163052015c0511aa6380403a8d530056356422c835500a2354c020838108da35040158d5900a2354c03a8f0d1a5a0104629826b08921a0414280851aaa0f14797913b1a02346489a809b1ab6121418390f7203a10142ee91191242403c41b88d125aa3fda042c02b1ab201446a980411a820a1403a80570176446448e88c51e5e3d4c89d90bd010a098c07840bb8bba179c44284131ab901d60fb8d5280a307fc7bf802b1ab2014424387b11a32354c22c81271ab605f46af8ccb00ea0d2c6aa407584e601466a9802b1ab2014403a8f211abd01d60288d6103fe3dfc665844b1aa6314c0158d5904d61a0403a8d5b0486355426092770b8e180c05d8d18848700ac6ac8d5322ca014203ac289053901466b0846d03fe3dfc0398ccb0896354c0158d5918a231346a0824b1abe03146ad80751aaa49e493b86c71aba346411e840b0c4a149c141811f11aa18bc028833f105620940bf8243048e21c449988cb0d9215fc1874075805635640ff824b1abe01d46a9424b9a8235840ff8f7f1996112c6a9802b1ab20a1c1258d55053a356c93b834b1a310a7623681ff0896121448192b124521ec43d98295047a3c4c49a808884973504143848112c645bc3d881771ab634643178f331a0108ee2e3816912c6064402b8481092e42f42308873082a18dc318823b06a245fc8fd8769027a146a0fdc1e7051a249408080e3068a43220f8c1f120f5049e29492b1024e240a0fbcf7f008200ac1a782b4836f477c44d411d85120cda06fd06f1271007e00f86c68177212c48e407584d613048468411099a171c24d86010c22130422d8075233e449a016c5c90f460bfa015cd53005600b407080df1aaa3d4c13a8ce702fa357c15a8f6702ba34641458d410d2604cc291879706a602ec629826b06c616742d58d6325461f1c6ae824b064d037e05d8c5304d606da05dcce702fa357c14e8d5a805b00ac7bf81ff203600ac6ad859f1efe121c665802d1a320514291817d1abe416c1548023010243540bb833d023a3cec0fb402d9efe121c74581fe8057354c223826b1ac200b4020802b1ea609d405d8d1900c6148c8608d5f0d02037c6ad816b1aaa0dcc48e8dca82d71a042918f670266) (ReplayFast.packedGroup 6 0x33c42228cf5015e103467986e519f21e3c349840719d644cc00c802100f609fc05a8cdf02ae08b4115842719c902d60b2810f20b2034c672849d011902be02c8001010a33c467a807b0b52232c4548f4719ca0a2c5c181330f2e0caa042c07b00b200040428cef187a00a467b80750569021602c8001010a33ac20382b500f633d40148cf701da33942e0910f02c2135429a818f02ba086c6df4085805201640008cf7010a0ad403d8cf5187e30f422280ed0f2e33942e084e3251a3544848829f19e633840b0810d0bca051c291816501ea12740dd4085881a4a34679402980b2000415a8025011e00a40428059004a000403d846d19e202d4983846102d202bc83c8ce119ca171c8868302816b01640128001005233c4042868100f611b4222859f0a3e02d40318ce102ba41641b38189093a4ae205ac3c3261d02be230800100c6149c0d480b48053016400082b5004a023c01280850d0201ec0578915093a00a40b4846100b2000405ad07919c902be012808f010a0164012800119de02bc670917919be35446758407036902be02c8025000233bc042846d088a0f0c89b4085804a0164000825e80f70fec02cc17d010a016418c807b016e365203dc085018e05f404280590632118c6bf8407088a00947b0808f1a2233dc05781931a4d016602c845f016a01ec0b190ec80f7016405a852f03fe057c7ba8f7f031638a4356802100f60e5c2e38dbe816b016404280b5016f009404b91dd018102d602c808503fe009404a817d258609a41e78f791efe031466a8cc50b8e094422280b505c2063405b8cc903a23ddc2ee886f0c123d4431282b70832304a05bc08503fe009404a805902fa4b0c1e78f791efe031466a80630a4e02d4661809b05c230d461c844507860b54108820d0dce0fe440387b70752169446588d1119245c441a88f3029a1a0c05e80b70fe608644a282e2816b305436387a303c1016604280c7016a0164231812e816b021405a80c78182025c01240b580b23d6c2318445004a3d8404780b5080e031c0b0805908c63d840128f5b016a111420380c7027a036a063cf5b1a92342413b82d50422364414781c10c0a031a06dc407088a036c85b8f57119a16a40578d2281b7101c7ad8d0b19fe061c2cf80db06b2344c3738d0c816b02146bb8d1d1a8a341409581870a4600ec16a84a70136122c07580e880b305f4042869918de0f3c0ff802500b202547bf82511ef2334c0418cd50b52232c45480b5216e330a05ac18b016a430c0ad834508721b5a041c18b05cd01660be808525861a646378445079e0f0c0128097012a07fc7bc8c39186a334c66280af00b2018c2918147021e03ec66a859f01b6447419580f319ba1a0c3428795093e172c04140fb83fe043c1288f7f0b8212140ca917325623f940ef81292412008400c924706920fe406b85ab15b9027e0478024810b03ec15a8481013e0214231868d051e0404114852d230503ee04f91dd0109027e0428025013e0324983409f813e00940428463088a023c7ad80c9056a33c46728f6119be08b407d8cf90dce33ca055c0ab0b51027e04f82b5013e0094042813102e24a24042809702763d6c69580fb19f904c6941813082e3025c69a409f810a05f48b7809f080a24c402dc28f00b5027e6a8808522de0094231808f260e3d840b0408583fe05f418c8025013e3dfc062809519aa258c0c58cc50a4e42f414a848104a211140fd819119920fe401d81710f6e1694042820d11c21014269919d0c4640120c8c5c90f46064434c8c6f02fa04041508dc10a5a40948cc8daa80b71a34011805b04e243cc891409f804a0f9c04a8f7f217a258c8b78c39186a334c14a81770316335466292c50b3e015404f8405081a37d48ce820d09a6188c37390050f6e0fe204fc0630b3e11b422283c30b5203cc195917111962324252849f013d074634681fb051a10e4955927502be38a4912801b0335070623181c0837f1a3457d419b851a24947bb911104ca07ac1cb8bce82a30b2c6c9413982a234d409c8d2083331a048a591188287050c591418da58e331409f8cc28313147c3cb8445078606240ab84a704660d340308ce483131a0428f8cff19be0664561891c830f051c0ab8cfa82c308fc670412b9a3a2af468240db8f260caa02cccd3157a330a02ac1472619009601580db0256015401280591a320a3c11440db80aa009402c8d1902c61184015908720f235041478d5f0b8e02465e192a5093a1e2c046c2850bda0c02006c4610019016608b802500aa00ac0488d2d1e5e340406d840506ae01646ad846b0b4e23f42698df50119036e01280551e5e024469681170056111406d8d5b057a2144467819a81b7024401580db0257000415a40db8122009406282b481230154012802b088a0f3c1e18f2f210e40ec6808019027e02440008d5f19ce11bc06d840506ae0abc49891331ab635840c092f081b700ac02a8025210e3cbc680846102d241e46a080910002339c6af813f013609d41358fdb1e8e358445380751e7624e46ad4091851e0152012c0550056009400082b502c234640ae8d5901b6356c28f8d5f0f2e024468082bb094e0d34095409182c23464015809106ae036c6ad80251abe356428f859f00020ad402a8c53088a09ac08781bf059a06240c6849d0572153c4768d4082c3)) (q (ReplayFast.packedGroup 6 0x33540078ccf08d20f1400f80250056112434c8cdb04fe012c66280630a4e06642ee8adf0dd9012e012802b002600dc669800f012e49dc06040378026005c66a800f004a00ac7bf80970182007c34c853d0b3e00dc66d848705523ae4040833d02ee062c662805503f2473c81a40378026005c66a800f004a00ac04b80c1003e1e5c91089231e9207a406e4017801e004c6678469186e009401582511efe025c060801f22e64ac4242801900960a5400b8cd308b2240c78b81270f66134c66d8f13125a0c1c45b832907bd005e00780250056025c06080131efe4ac4667825105520f1461b801f004a00ac66d9221123a4bdc0418cc48027003c012802b012e030400f84490d3208d422e8f531ece09d40ae8339002e4c1c6bb8d21078a018c0098d8f0a4e4a2c3768d95082e455c0cc4013801e00940158235002e025c06093072036003c012802b012e030411a8017260e4ac414a9173009612146bb8c6718d2004c245801f08ba01046ca86810c36041431285fd1b21005e00f802500561a64007809701823d9c0ae81331afa117401b8017258a039c02cd28b036500de7b381331ea609d4012802b011e007c66f92ff0f2e148c35c8417051633cc1928ce4802f0094015800f012e030480d801f004a00ac00780970182121495886991ece04cc7a9845d04ce03fc28e81b301cd004e00f802500561a64007809701820ce47b3815d1ea609d422e8235089201ac1e28037002e004c6c78d2100c6149c9458d95035e0662009c00f004a00ac11a809701823d9c0ae8037002e4b147b381331ea609d400f8797002500de7b381331ea609d4012802b011e007c677805925fd005e012802b001e025c060901b001e00940158097018245cc0258485256201ac1e2801f0d320ce47b3815d02663d4c13a8d7d08ba010411a844904ce0a2c07f851d00de34246908d951a92026c031868106e600dc16a9293117e20cc42d81f1002d01be012802b08ba1214007809701824ac47a9826701fe14c428e828b020a065400f869906723d9c0ae8133065a17742e090a700de312c0588c4080df1a6430586ec80d7003c012802b012e03047b3815d02663d4c13a8235003e35dc68e80598f2e148c009c35306c5003e00780131efe016478682b480b3007c012802b011e4c1c7a98f6719e209d4099851f0f2e0d4c1954013801e0094015808f056a30f403c400f8732016400f869919b61bb4007805919aa258c0ff818b198a149c031846b186e42f414a8177024a007c22484131bea467426986230922156c495892f0026213447b906906e204cc66982f71e7d01661cc8058801f0094015809722de331c1cc916f001e3d4c97e8d15217a007c69e816b1a6a099c0d24059803e1a6402c86ec803f0094015801f00d635bc04a8cd904be0384376406b803e0094015809519b235bc822801f00d600940158097018235bc04a8cd908ba3d84687825f0326349404d82351b26148c2238f67026601046398c6f1a9e00dc16a806f21ee127405e883b106620dc44b8f3b11d605e48478ffb0aa2155c6d28177067a16740a8878b087617f2037c01f004a105c6b7401f803e474c00f8f5b004a00ac03d806f04b601ac1fb84191a8635b413b8245051e2e3203dc06b004a00ac04b80c123ba007a037c06b004a00ac04b80c1003e43c42318f611eb600940158ce91ad2073c6a18d0304ee055c346828f2182094c00c82710dce45cc19e8d73045635aa00fc02500560254666801f00d63dfc04b80c1216637f42828201098e45dc186401f80de00940158c6f00d6025c060807b012a3334042801f047a332466b824502fa0c64312825b05aa01f491590d9172901f6012802b012a01ac04b80c100f633340428f7f05a60944260812d0032031437b843900fe064403e4085804a00ac04a807b24f2333203dc025005602546648cd300f6096c012802b00de025466b824500d605f418c862504ee021491586b317210216012802b04ee01bc04a8cd7048a102c666845b00d605f418c8f7f012e030496190ab047a00dc16a8085003245cc66a85a91196232442e88b3207e07f2042c025005609142058f7f012a33341f281c5093a22d412b927322ea0c8a03dc02500560254666860719a6111c664845b00d63dfc04b80c100f610141f08019008a45cc11e8cd5045a1b9c1fc407b804a00ac04a8ccd0c0e334c22d806b02fa3dfc04b80c12586434c20b81e9093a0f84079801922e60c8a037c06b004a35948e9826900d70094015806b04be01bc8e9806b004a33a2037c06b004a46cc015406b80de00946b7806b0056081c972406f819201ae637802500560cbc0358481024a433c14c806b090205f402b9281082246746fa84e100de3a54178834080df01ac2088df5233a44049408481219e1a3402b812507ce009430390d10c6247f427784eb0dce07746cf887f02e6087a035c025048200aa02cc413110a19848ce404980920d7a012c09f004900a623f84610d26048c0f3828b1c6a038a012c05900020ad403d8059000200946778461005233dc0b4806b003201bc202840d080e33cc7168cea80df01640008cf5004a33bc03d816908c241e467285ed010a33c42e3806b005e01bc13a802919ee11141eb88c71eae1e2c466856f100e03bc67c402580b2000415a802900b200940008cf7010a) (ReplayFast.packedGroup 6 0x2d614d868108a60f1423d8087004a018431291610a4602c605080ae814b057480c81bc814305748f181bc813f068c3444099801a031a048c5230a3e02bc6a880ea80eb11442f4828304b101760ac805c80d74884813818480bb02fc0944055824a096c54e401d851e05bc00e80e280a703fc91080c6809f00946be80e8808f258c04a402fa3f202ba014d0b30c26011c14681e7002604aa00bc3f107da013c0f14013808603c4029819a801b05f4006807302d900360438119001a00946be800d023200a4012803f005e120c00b817d010a004c0c3879700aa01d406e405582f2096c09280db0096063416a8109172d004e0148025001a1174009403f89822452017c00d008201cc946811502024a8a014c119001a00946be8119002e0034017803f00aa00a4042805d01ba04940358075806e0c9404b406b81360304025809f03aa092202ec0ab016a02c419280bc80ab3804006403f88ba171c26081691e4a0c7c1b2402f801a005c20b86e5197e411401480ef010a4b140c386b8802f01cc00b80651efd005e0068119253e0092006c087023201cc0be800d004a05b403a80171bd205948bc817d005e04941df825b007e02dc07380e1028e01ac569403f84b6049403988ff010a4c0c569402f80ea005c074810f059e041c6f481650b8245e40399309015e00dc04a814702b6127406a92510a2a146c269840521362b8a006c119004a03a400b8165007a05f4039802f001a01d40b68017021e021400b80eb00f602bc01b803f028e17b404c80df2051003608782cf02ca00f487285c7098a4614230800d114a029416d8f2521520814109814b014231142ff8639083206c201fc0370bda01ec13d80eb01a6034424e82d1228a1a7c457808110c21b940928004805f05f4039816d002e043c16684bb093a00f40b280a321d22294167817d00e601d4014822505f60bf417c90cd0e2a07b4107805d0c721a542ee83bf0dca03bc0468055005e1a7c01f4075a21e005a014c28504fe012a011c0d9232e06249548b4c802f05f407480ff010e113c1e1802900c2009404a826b01ba11d40c0807d002e01d40428693012202bc2918141004637cc19e842d1ff5008e06e826b030201f400b807500460212048c0dd04d601d40488084802f060403e8029012a11d406e844f078603ac00b8085024602460ae90590045005e075818100fa037423081690b8e41e401b80cb0dca020404880af0136005c09f80de812311840484181811601ea011c023006d048e05781410302428434d908e82372efc5de4029805201941fd80e8805300a407f802501d2037401b85ed00f609ec065928d0dca03ac040811b010a129c34f411b8d2611fc2308e35024602bc28e809b030204fc00b906f0235032e01b80ff00f603a42f680dd089e0efc04b812504b60d9401182d5042202145c984050b8a0b9491a9251019500a6043847f01fe009407480dd0052021483a82a70546063c13585dd0bca40b404b8255082a0b5a0c7c4a704de124a044c4570111063607987970096096c092809f15b2179c7b78ad281df1e443cb80ee80d723fc2f3806a817f3d2c05f418981b2465c9304179a1b20b9439f901c82e30104346828f21e2049412d81cc82db0a4407d416b8bda4514142885882c31a34162413b850604ea0adc28506d1005620e801482a3118c0df413d8a620afa09dc031047104c6229930e825b3f343e887830ad104ae10e90b5044100560038014810f021c03d401191260d0a001c00315d20044054c0330151047622b811c82530a249254127a0f200da007c00f06b90496007820a8233003c117410d801e06aa082c00f18bd04060078c6481ff003c6c440fb801e3b9207ac00f1db103ce0078ede81df003c78f40ed801e3aca075c00f1b0903a60078d6681cf003c77b40e1801e3bea06ec00f1a0d036e0078e52818f003c6c540c1801e3b8205ec00f1d1d02de0078e84816b003c72240b1801e39f2057c00f1a3d02ae0078e7e813f003c7714097801e361a04ac00f1ae9023e0078eda810b003c6c14081801e363203ec00f1a6501ee0078d5680df003c631406b801e3b1202ac00f1da1012e0078ec0807f003c76a4037801e351a017c00f1d9d00ae0078cec804b003c668401f88c214bc00f4023850a129c0ab8368803f058c2b74017850a2302009c1e705160462007c0250056003c04a8ce905be333400b8d710026415c6b44013801e0094015801305be33a400b8d71055a02546668c5718aa4ad415584870326346c00f8449203635ac349905b05523a9401190411a860cf42118e2b0dbe1c3c4a981470cd6074c6b9827b0455005e012800f0056004c6b28ce9012a333416f81931a36018c23483c5003e112434080171ad23cbc81d923702d2421c2308d03005e00fc6b582750136350c95b891d106638c409f82d51ae602f42e49284802f007c012800f0056004c6b28ce9012a333416f81931a36018c23483c508924c4a009c025001e33a41cc8025001e33a4012800f003e004c0158699012a0b7c6668c5518ae08ec3764013801e0094674800f004a35a40098399003e00940078d710d0235ac235869912c642f40bb82950dda23842698371015623e420289330d8a4672009d16f001e009416f802a801f0094015809500263dfc01b8cd302da004c01b8cd3002e))) (q (q (ReplayFast.packedGroup 6 0x147c0c580110b96077c2a892090746127421c8c87042e0f7a004c03700f601bc0828405082e025c09286250cbe43847f5865d03920022008c00b0b4202040aa845500be01ec08b817d018e04040378105005609ac04a83c524fe02740a68683005200dc14182d5002204ec37381248023151c254837706f20e94008400f801600340758085000e037400780250062147c02e85a10102168c03e811d1046055402f8453020200ac135803f015e007c0c58095038e008201fc00b00be00ac79d90891fea05dc19e896312b20254010c373018d007e005802b05de258a007c00b1ece04cc22e84530d3203ac28f802b0f2e003c2ab849d00b243da00dd28b0dd9003e22e869911de403c005802b2516014c03d4007801a021426480eb0a3e0f3c03d800702fa03fc0078025009e407403e85dd0b460cc2007c00701d6006c005800f00f605f407f806508a600ac24384c9020209ac154801f058e00dc0ff92b500fe0084088401f801600ac1549151001e01ec0be80ff05021324022882b104620a444b8f3b1e92007c44a833d24221e5c1bb807d05a24af408780af214a035a00fc09700f605f407f828100ca00dc12d81250bce0a4c5c7401b801e01ec003817d01fe0a0422980eb0bba006c575867f0102007c415900f2051007e005802b055201ec032810104d60b1c01b81ff209617e495a810f04261d9c1d9833a8037002c03d817d01fe0a0402f84530056121c07586a7123a49fc04a805708221ba4200400f829e080c95e807c800f132402280eb018e003c208910121ee0f8c07f80250bba006c00386aa801f03ac0638095078a003c07f801b0bba4544376401b88a611dc03d851f0036017c1409292803701ec28f83cf009e01f42d1806a801f0254063807b0992440c88f9159155e00dc04b825b024a0bb431286b304ee2e42006c00b005604041358085090a0034063800f099234dc00d80ff0a322aba00dc00b00f600ac940809508e60f1400d80af00c6148c098401b801600ac94192bd03fd003e00680c7010a037400780250036442c07f401b80160374135802b001e0094018808502aa115403d8485020200a486780370a3a14d413c82c7015e209c414809b023e20dc7a4801b21a612748ec401b801600ac2428085001a031c940826b01ba003c01290cf0a6a0404014845b02aa025404b825b024a18940b9830915a9003e005804108ba03740158485020209ac042807b23a6003c34b8096801f03fc7a9828b064a00da006c00b00560aa40068025256208da006c00b08ba4a2c015400b809a3984006800b023200fc074400d8132002c230807b001e04640b48915093a006a005c0eb023201ec026800f0d3200340058e6108c205a404c86ed197e11e40078061015e03a429381a9024d002e730800d02ba007c02d800b009a11842e3918b093a031c0268461001e006e18181268017003c0ae8699001603cc23085c723164a94261900b2302006c81d401f803e016e026927701d1007e730815d001e172c02684611786007c24e878b011a049a026c00b0109012e02d8b8a801f398400580ff010a118c00790ec80730eec5824023a1b2420c0a8400f82d20462005c087004a01cc007803d0046022c00580cf02ca47240b6400b8072026434084530046003c0309221123a002c6be80e922da03aa005c0230132488448e88c51c6e248c7a4879700721a04229808b0536003c29e8073012603b409c800a807300e408c4023801e00f404c847b00c2430407d86810046059408c4023807a430407d879708a63d9c82c80f500960f0c1d0816b009a127448e88870a46150c05580a30045003e0078118801720bc23d80610015016e84190d90d75003e04c847b00c201cc02d816d08a61a043cb800f0536488448e892301ba20bc4628f490072055c71b80eb0017147c88a8555001615fc03b400f80e6016c0b6879701321a04229847b00c2036c01c81570182147c007815d1ece03d41e191250395003e28f80ab001e428480883c3078a239c07a808f0582155a02dc07b08c604bc01c80eb1eb600dc06e82d504ee01cc97f809b0492213c0b881c11eae0c540744039807201ea026c2850a8100e601c8d5100f211341e1800d00e6031c057847b009a05d434080ff051e016c8a9893101ba101455e404d801a031c23d8039012209ac03c8061009a03740838165012e00f41e191c900d203fc13a85e525290136495800d018e0a6c23d80391aa202bc03c8073157a101483089310c46481c02d80fe807301e42e0800d018e025414d80b701ba00e441888b5009a47b455e80b08073400c01c80af00a60a3c0524039909a20d44748039094e1134291809b0282476a026c0791af6101400685c1016e037404a80c7053611ec1e783c30a7a0184418892b009a05dc05e80a1015e148c05c80f9026203fc0e081610cde18143878b0e817b118c97d80ff0f663c4a05cc039094e1134291809b028202e44198839106e0dcc45688eb01fe124c2ab85dd0f16054205bc00d0b8201e404a80c705361134030917902ca02bc29180b7106201340bb8e06816f04dc8e480fe816b05cc16a8ded03b101e60748087004a01e48e980fe80f309ac03c8095078a0034063847b010e0094020845d02020184229807b016a025c82284170bfa00dc442827b0bba4a4c29181d7015d) (ReplayFast.packedGroup 6 0xdc135810100160094003802903ce0a340fd86e700f603a4071848104fa0fdc090400d800a00dc0be81010006001c2b681d0800b006c074800b004a01ec13c817d001201f4001801703de0014373808107520064168801d01ba2d640cf908302a6003458d401d80160094228800900fa000c0038907015e050c82e882b112e01441bc4019818e002403e801301d602043db800b004a000c00c90e501b900660a982d5003100160058025003603a422883c300f609e4004807d002603ac019805f0006117c0be80c7020a01bc00b864703de04cc0af816700ce02bc06e882b1046209c04d862f014e0b544308897029a20dc0bb817f0d0607cc05480bb093a03e4420894502060b8c2e386e706220c74190812d01020b741bc80050f6e1e2c1e880c317d213dc0d6401b800649e400b4019961243e4582401783de005c0038003012e004400c80e90036241c092807501b9006e00c80e9000e004404b817d0006005c14181ef0016050c126840507ee089c240805700910066008801302fa000c22f8017050607bc1b285c90f4600b495280dd04b6049416a868d00961acc00c84cd018e025c04a8625172a3e4c31e8643060a065a00cc1c30305005e012800b800e000c00580e91e1a0042005c00b0001004e00380170e9a004c80d84850036000c29491b10f021f4c0ce801908b214a424291b104d6004c09e84c12236027c78583e48037000c07480c50001005e4818002802709ac00d81950b86429c2428017003606542e190a7090a004c00d801d0b86146c08984e5032a429c6e092b0803b006c0ca85c3214e121427d9208803706542e190a7090a48240ca85c30b2a1f2c24290a70215005e2779208802713e49044011801201f2006c49d18ed002e004828f00fa421c0014009800e069c00580e90002002417580368017002401b81a71c0207fa004c00b00063cbc0f78007001600240bc80e900460002004c07b074e09dc00580dd05aa05240038003034e0024057800d051e03145da80eb00e205ec0d08b5e801b1184003800101d232fc00d400982c614bc5828009077600042e28e6301d1002e0d381fe80130c2c0868038800f002c0154003801600ac00180e90002021400180e9000e0024008800b005603748f88025006a03ac8bc80af028a148c031826b00f605f4063844d07860404082827d00ce20ac411882710ea225c4598f57001a101490682f30bba004c01b85e90bc6025c944809508e6221c34280170d7e1b9c04083a90f2631ac161400d8016113401591f1004a03ac8bc80af028a00d403d85c101ee09f403388231166148c031817d018e0f0c08291eb012a11cc44386850d0600340728096801b002c226802b23e2009401a807b04fa019c4138f57021e0404135801f006e00740408ead093a003200fc609002500763c983a904f20b1c4158829112e3d240fa855706f20cf424e82d10a363fcc3b48dc101650046005800701d600ac0be826b001204040088083015d0046005800701d600ac24281170022118c0dc81608023002c00380eb0012045c056802b032a1704080826b1fca4ac46e0811302e60762004c00b0056001c0758485001200440ff80ad003a04d2008c00b0056001c07584850a6a04d40ff400f82ee011a004c0dd00120a3c0ff400985d600dc005817d018e000c0748085089a001c075802b03d6002404a807b1a6e1214080826b019a025c0078fe3059206e2007c00b005605f400380eb00f6000c0748085089a07ac0048095018e033404b807d090a07fc23191c902a2003c0dc86e70aba0e9c1dd82770235003e005802b02fa001c075807b000603a4042844d03d6002404a80c7019a025c346807d090a4a0c231803d239205440dc86e71e46157404083a707763eac13b80270b5e01b45e04009801600ac242817d020209ac271805723d64a242018405012e188c5b38013006e049401d8b14800f000c0748085000e0f0c22680dd00f60854012803500be05f4063806f020a056413e8eef00ce02044118827029a44547ab868303fe069c08785cb001a127c2528009104220fc07e8aa1051a1b9c02a400d801600d42268101005609ac1ec85dd002600dc2f486e7012d002600580dd021e069c0be80c70d0601bc082802b093a127c2528547104220fc07e80091eee0a344928043054a2a8c4a0915a8013043c04086e704b6049454f86b51535001e0058085000603a400381ff004a00ac004800d080a2af4017400d8016021400180e902fa001c0ff802b004a002403d80ad0aea031c080826b1bea467426984e109ce188c0068081217a172c15282a11b8245fc3b383f509a21b9c381400d8a3e168413082b30635002603d80e904fa3bbc96080810dce0fda003cf5b000603a4042817d018e113401b8007012a01ec0668097045a1b9c0404007801603240154003801601ec00380dd000602bc04d80850282003c07f800d01d60404015826b23a6009422a8031005200dc13c82c70c5e209c414817702f620dc7a4807d001202042e580b4801311541364003801e03fc042800d000e474c06e80eb003e474c0ff800b00f6474c012845502aa0404015826b02fa031c0148037058e20ac430845b104e20dc13c8031012a24cc40d88231166017c1e2814d105a027493f86830012000c07c831301020b544148f49112e)) (q (ReplayFast.packedGroup 3 0x462c00780c70016009403d80ff050206dc04b8013124e20b4044912101b9004e0028007000203a4005802500f603fc140845704d6040400180110d4e180c2f38036801f000c0028007000203a422c800b004a01ec07f828108ae002403e800d01d600443408013231602bc00a80dd014e18bc1e2800e802b004c00680eb08ee001407f86810006001c00080e908b2002c012807b0502115c004807d00be09ac08080110f92407c0b38b271eda1df42ee9191006e14ac30581250029004e009800280230014003800300020042009c0090b8e01f2008c4c101d100360098010800b0044001800d0b92117c3d192a5000a) (q (ReplayFast.packedGroup 2 0x404008918b015e004c33f91b10a5614b418f8017002a037200bc5270c5e258408f401588b2407c3058364802700440018005000e00040748459001201f48c580af0016009403d80ff0502115c02f800d01d6004c04a83c508e2212c8c8882302ce022406e40138022000c0028007000203a422c800900fa) (ReplayFast.packedGroup 1 0xc004807d0b8e001c00780c7090e000c002800101d21164005802500f603fc1408457001201f400680eb04d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33311 : (runProg 6 (evenMask 217) (s33311,get4 s33311 0) p33311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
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
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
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
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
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
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h30 h68 h85 h88 h94 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33311 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u120 Z3298 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z906,Z4380,Z906,Z906⟩,⟨Z1814,Z5690,Z1814,Z1814⟩,⟨Z2573,(R Z7045 u104 104),Z2573,Z2573⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3572,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1111,Z4668,Z1111,Z1111⟩,⟨(R u101 Z1997 101),Z6084,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u37 Z2703 37),(R Z7337 u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3759,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1384 91),Z5114,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2262 108),(R (R (R Z6752 u4 4) u68 68) u88 88),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2931 121),Z7765,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z739,Z4096,Z739,Z739⟩,⟨(R u27 Z1559 27),Z5290,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2401,(R (R Z6855 u4 4) u68 68),Z2401,Z2401⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3341,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,Z4448,Z934,Z934⟩,⟨(R u37 Z1878 37),Z5782,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2593,(R Z7115 u88 88),Z2593,Z2593⟩⟩,⟨⟨(R u65 Z434 65),Z3616,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1186 85),Z4959,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2124,(R Z6456 u88 88),Z2124,Z2124⟩,⟨Z2771,(R Z7430 u88 88),Z2771,Z2771⟩⟩,⟨⟨Z644,Z3813,Z644,Z644⟩,⟨(R u27 Z1402 27),Z5150,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2281 37),(R (R Z6773 u4 4) u68 68),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2951 57),(R Z7809 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z773,Z4172,Z773,Z773⟩,⟨(R u91 Z1598 91),Z5376,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2438,(R (R Z6878 u4 4) u68 68),Z2438,Z2438⟩,Z3196⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,Z4520,Z989,Z989⟩,⟨(R u101 Z1901 101),(R (R Z5966 u4 4) u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2644,(R Z7176 u88 88),Z2644,Z2644⟩⟩,⟨⟨Z488,Z3665,Z488,Z488⟩,⟨(R u8 Z1218 8),Z5071,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2154 108),(R (R Z6713 u4 4) u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2824,(R (R Z7504 u88 88) u104 104),Z2824,Z2824⟩⟩,⟨⟨Z678,Z3854,Z678,Z678⟩,⟨(R u30 Z1457 30),Z5173,(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨Z2335,(R (R (R Z6794 u4 4) u68 68) u88 88),Z2335,Z2335⟩,Z2998⟩,⟨⟨(R u8 Z797 8),Z4244,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1659,Z5457,Z1659,Z1659⟩,⟨(R u108 Z2468 108),Z6926,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3234⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3495,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1041 u68 68) u88 88),Z4592,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u101 Z1940 101),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2674 120),(R Z7257 u104 104),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3719,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1356 u94 94),Z5090,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2198 108),(R (R Z6732 u4 4) u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u120 Z2886 120),(R (R Z7662 u88 88) u104 104),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z702,Z3890,Z702,Z702⟩,⟨(R u30 Z1512 30),Z5214,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2367,(R (R (R Z6827 u4 4) u68 68) u88 88),Z2367,Z2367⟩,(R u108 Z3092 108)⟩,⟨⟨(R Z829 u72 72),Z4312,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1761,Z5608,Z1761,Z1761⟩,⟨Z2547,Z6998,Z2547,Z2547⟩,Z3268⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z3304 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z918,Z4396,Z918,Z918⟩,⟨Z1821,Z5706,Z1821,Z1821⟩,⟨Z2580,Z7062,Z2580,Z2580⟩⟩,⟨⟨(R u8 Z357 8),Z3578,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u30 Z1115 30),Z4688,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u8 Z2020 8),Z6176,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R u101 Z2732 101),(R Z7362 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u108 Z595 108),Z3764,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1389 91),Z5126,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2266 108),(R (R Z6758 u4 4) u68 68),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2935 121),(R Z7774 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z751,Z4116,Z751,Z751⟩,⟨(R u27 Z1566 27),Z5312,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2414,(R (R (R Z6860 u4 4) u68 68) u104 104),Z2414,Z2414⟩,Z3155⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3376,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z945 27),Z4468,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1883 37),Z5805,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2616,(R Z7137 u104 104),Z2616,Z2616⟩⟩,⟨⟨(R u65 Z450 65),Z3633,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1190 85),Z5014,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2136,Z6536,Z2136,Z2136⟩,⟨(R Z2777 u56 56),Z7450,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R Z665 u69 69),Z3818,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1422 91),Z5155,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2304 101),(R (R Z6778 u4 4) u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u8 Z779 8),Z4192,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u30 Z1621 30),Z5388,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2445,Z6892,Z2445,Z2445⟩,(R Z3206 u94 94)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3439,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1010 u4 4),Z4536,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u37 Z1908 37),(R (R Z5972 u4 4) u68 68),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2649,Z7192,Z2649,Z2649⟩⟩,⟨⟨Z499,Z3689,Z499,Z499⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5076,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2158 108),(R (R Z6717 u4 4) u68 68),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R Z2831 u56 56),Z7526,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u30 Z683 30),Z3861,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R Z1496 u94 94),Z5178,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2342,(R (R Z6800 u4 4) u68 68),Z2342,Z2342⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z809,Z4260,Z809,Z809⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5463,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2477,(R Z6938 u104 104),Z2477,Z2477⟩,Z3246⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3512,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1073 85),Z4612,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1959 37),(R (R Z6008 u4 4) u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2678 120),(R Z7267 u104 104),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3743,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1365 27),Z5096,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2222,(R (R Z6738 u4 4) u68 68),Z2222,Z2222⟩,⟨(R u120 (R Z2906 u104 104) 120),(R (R Z7666 u88 88) u104 104),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z712,Z3966,Z712,Z712⟩,⟨(R u30 Z1516 30),Z5237,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2376,(R (R Z6842 u4 4) u68 68),Z2376,Z2376⟩,(R u108 Z3098 108)⟩,⟨⟨(R u65 Z866 65),Z4328,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1771,Z5651,Z1771,Z1771⟩,⟨Z2557,Z7006,Z2557,Z2557⟩,Z3276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z3308 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z4416,Z926,Z926⟩,⟨(R u108 Z1846 108),Z5767,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2584,Z7079,Z2584,Z2584⟩⟩,⟨⟨(R u8 Z367 8),Z3593,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1140,Z4708,Z1140,Z1140⟩,⟨(R u57 Z2070 57),(R Z6304 u88 88),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u101 Z2740 101),(R Z7375 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u108 Z607 108),Z3783,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1394,Z5132,Z1394,Z1394⟩,⟨(R u108 Z2270 108),(R (R Z6762 u4 4) u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2941 121),Z7786,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z755,Z4140,Z755,Z755⟩,⟨(R u91 Z1584 91),Z5322,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2429,(R (R Z6870 u4 4) u68 68),Z2429,Z2429⟩,(R u30 Z3173 30)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3384,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z970 91),Z4484,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1890 101),Z5850,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2623,(R Z7147 u104 104),Z2623,Z2623⟩⟩,⟨⟨Z472,Z3641,Z472,Z472⟩,⟨Z1202,Z5059,Z1202,Z1202⟩,⟨(R Z2140 u44 44),Z6580,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u120 Z2790 120),(R Z7462 u104 104),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z670 u69 69),Z3823,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1426 91),Z5162,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2313 101),(R (R Z6784 u4 4) u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u8 Z786 8),Z4208,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1642,Z5409,Z1642,Z1642⟩,⟨(R Z2456 u44 44),Z6901,(R Z2456 u44 44),(R Z2456 u44 44)⟩,(R Z3210 u94 94)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3446,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1014 u4 4),Z4556,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1912 37),(R (R (R Z5983 u4 4) u68 68) u88 88),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2656,(R Z7228 u88 88),Z2656,Z2656⟩⟩,⟨⟨Z506,Z3694,Z506,Z506⟩,⟨Z1307,Z5081,Z1307,Z1307⟩,⟨Z2168,(R (R (R Z6723 u4 4) u68 68) u104 104),Z2168,Z2168⟩,⟨(R u120 Z2840 120),(R Z7541 u104 104),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u30 Z687 30),Z3866,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1504 30),Z5184,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2351,(R (R Z6804 u4 4) u68 68),Z2351,Z2351⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z816,Z4276,Z816,Z816⟩,⟨Z1726,Z5487,Z1726,Z1726⟩,⟨(R u57 Z2499 57),Z6949,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3258⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3539,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4628,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1969 37),(R (R Z6019 u4 4) u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2685 120),Z7279,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3749,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1374 27),Z5101,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2254 108),(R (R Z6743 u4 4) u68 68),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u120 (R (R Z2910 u88 88) u104 104) 120),Z7735,(R u120 (R (R Z2910 u88 88) u104 104) 120),(R u120 (R (R Z2910 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z721 u94 94),Z4064,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1520 30),Z5251,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2380,(R (R Z6846 u4 4) u68 68),Z2380,Z2380⟩,(R u57 Z3111 57)⟩,⟨⟨Z887,Z4344,Z887,Z887⟩,⟨Z1788,Z5675,Z1788,Z1788⟩,⟨Z2563,(R Z7011 u104 104),Z2563,Z2563⟩,(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z930,Z4432,Z930,Z930⟩,⟨(R (R Z1867 u68 68) u104 104),Z5774,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2589,(R (R Z7110 u88 88) u104 104),Z2589,Z2589⟩⟩,⟨⟨Z406,Z3604,Z406,Z406⟩,⟨Z1157,Z4914,Z1157,Z1157⟩,⟨(R u121 Z2109 121),(R Z6354 u88 88),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2753,Z7401,Z2753,Z2753⟩⟩,⟨⟨Z621,Z3792,Z621,Z621⟩,⟨(R u27 Z1398 27),Z5137,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2274 108),(R (R (R Z6767 u4 4) u68 68) u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z2947 57),Z7795,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z765,Z4156,Z765,Z765⟩,⟨(R u91 Z1591 91),Z5354,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2433,(R (R Z6874 u4 4) u68 68),Z2433,Z2433⟩,Z3186⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z979 91),Z4504,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),(R (R Z5955 u4 4) u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2632,(R Z7151 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z481,Z3649,Z481,Z481⟩,⟨(R u8 Z1209 8),Z5065,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2145 108),(R Z6618 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2797,(R Z7466 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u30 Z674 30),Z3833,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1430 91),Z5166,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2322 101),(R (R Z6789 u4 4) u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u8 Z792 8),Z4224,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R Z1655 u94 94),Z5443,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u108 Z2462 108),Z6912,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3220⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3467,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1037 u88 88),Z4572,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1936 101),(R (R Z5993 u4 4) u68 68),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2663,Z7248,Z2663,Z2663⟩⟩,⟨⟨Z510,Z3713,Z510,Z510⟩,⟨Z1347,Z5086,Z1347,Z1347⟩,⟨(R Z2193 u44 44),(R (R Z6728 u4 4) u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2847,(R (R Z7644 u88 88) u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u30 Z691 30),Z3881,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1508 30),Z5192,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2355,(R (R (R Z6823 u4 4) u68 68) u88 88),Z2355,Z2355⟩,(R Z3075 u44 44)⟩,⟨⟨(R Z825 u72 72),Z4292,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1737,Z5508,Z1737,Z1737⟩,⟨(R u121 Z2529 121),(R Z6979 u88 88),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3263⟩⟩,⟨⟨⟨Z343,Z3566,Z343,Z343⟩,⟨Z1107,Z4648,Z1107,Z1107⟩,⟨(R u37 Z1973 37),Z6044,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2691 120),(R Z7299 u104 104),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z565,Z3755,Z565,Z565⟩,⟨(R u91 Z1380 91),Z5108,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2258 108),(R (R Z6747 u4 4) u68 68),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2918 57),(R Z7743 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z725,Z4080,Z725,Z725⟩,⟨(R u30 Z1526 30),Z5275,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2388,(R (R Z6851 u4 4) u68 68),Z2388,Z2388⟩,(R u121 Z3132 121)⟩,⟨⟨Z898,Z4364,Z898,Z898⟩,⟨Z1801,Z5680,Z1801,Z1801⟩,⟨Z2567,(R Z7015 u104 104),Z2567,Z2567⟩,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z3299 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,Z4384,Z908,Z908⟩,⟨Z1817,Z5691,Z1817,Z1817⟩,⟨Z2577,Z7047,Z2577,Z2577⟩⟩,⟨⟨(R Z352 u69 69),Z3574,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u30 Z1112 30),Z4672,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u101 Z1998 101),(R Z6121 u88 88),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u37 Z2712 37),(R Z7338 u88 88),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3760,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1385 91),Z5115,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2263 108),(R (R Z6754 u4 4) u68 68),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2932 121),(R Z7770 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z740,Z4100,Z740,Z740⟩,⟨(R u27 Z1560 27),Z5296,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2403,(R (R (R Z6857 u4 4) u68 68) u104 104),Z2403,Z2403⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3372,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z4452,Z935,Z935⟩,⟨(R u37 Z1879 37),Z5787,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2594,(R Z7129 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z437 65),Z3619,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1187 85),Z4964,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2126,(R (R Z6464 u88 88) u104 104),Z2126,Z2126⟩,⟨(R Z2774 u56 56),(R Z7431 u88 88),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z647,Z3814,Z647,Z647⟩,⟨(R u27 Z1403 27),Z5151,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2285 37),(R (R Z6774 u4 4) u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2952 57),(R Z7810 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z775,Z4180,Z775,Z775⟩,⟨Z1606,Z5377,Z1606,Z1606⟩,⟨Z2439,(R (R Z6881 u4 4) u68 68),Z2439,Z2439⟩,Z3198⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z993,Z4524,Z993,Z993⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z5969 u4 4) u68 68),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2645,Z7178,Z2645,Z2645⟩⟩,⟨⟨Z495,Z3666,Z495,Z495⟩,⟨(R Z1223 u56 56),Z5072,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u108 Z2155 108),(R (R Z6714 u4 4) u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z2827 u56 56),(R Z7509 u88 88),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u30 Z679 30),Z3858,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R Z1473 u21 21),Z5175,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2336,(R (R Z6796 u4 4) u68 68),Z2336,Z2336⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z804,Z4248,Z804,Z804⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5458,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2471,Z6927,Z2471,Z2471⟩,Z3236⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3496,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1069 85),Z4596,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1941 101),(R (R (R Z5999 u4 4) u68 68) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2675,Z7260,Z2675,Z2675⟩⟩,⟨⟨(R u27 Z531 27),Z3722,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1357,Z5091,Z1357,Z1357⟩,⟨(R u108 Z2201 108),(R (R Z6733 u4 4) u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u120 Z2887 120),(R (R Z7663 u88 88) u104 104),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z706,Z3891,Z706,Z706⟩,⟨(R u30 Z1513 30),Z5215,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2368,(R (R (R Z6828 u4 4) u68 68) u88 88),Z2368,Z2368⟩,(R u108 Z3094 108)⟩,⟨⟨Z830,Z4316,Z830,Z830⟩,⟨Z1762,Z5610,Z1762,Z1762⟩,⟨Z2551,(R Z7001 u104 104),Z2551,Z2551⟩,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z3305 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z920,Z4400,Z920,Z920⟩,⟨Z1824,Z5716,Z1824,Z1824⟩,⟨Z2581,(R Z7074 u104 104),Z2581,Z2581⟩⟩,⟨⟨(R u8 Z361 8),Z3579,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u85 Z1127 85),Z4692,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u8 Z2029 8),Z6216,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u101 Z2734 101),Z7365,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u108 Z598 108),Z3775,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1390 91),Z5127,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2267 108),(R (R Z6759 u4 4) u68 68),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2936 121),Z7782,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z752,Z4120,Z752,Z752⟩,⟨(R u27 Z1570 27),Z5314,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2415,(R (R (R Z6861 u4 4) u68 68) u104 104),Z2415,Z2415⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3378,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z954 27),Z4472,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1885 37),Z5814,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2618,Z7139,Z2618,Z2618⟩⟩,⟨⟨Z455,Z3635,Z455,Z455⟩,⟨Z1193,Z5020,Z1193,Z1193⟩,⟨Z2137,(R Z6538 u104 104),Z2137,Z2137⟩,⟨Z2778,Z7452,Z2778,Z2778⟩⟩,⟨⟨(R Z666 u69 69),Z3820,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1423 91),Z5156,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2307 101),(R (R Z6779 u4 4) u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z783,Z4196,Z783,Z783⟩,⟨(R u30 Z1622 30),Z5401,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2449,(R Z6893 u104 104),Z2449,Z2449⟩,(R Z3207 u94 94)⟩⟩,⟨⟨⟨Z88,Z3441,Z88,Z88⟩,⟨Z1011,Z4544,Z1011,Z1011⟩,⟨(R u37 Z1909 37),(R (R Z5974 u4 4) u68 68),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2650,(R Z7194 u104 104),Z2650,Z2650⟩⟩,⟨⟨Z501,Z3690,Z501,Z501⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5078,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2159 108),(R (R (R Z6719 u4 4) u68 68) u88 88),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u120 Z2834 120),Z7529,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z684,Z3862,Z684,Z684⟩,⟨(R u30 Z1501 30),Z5180,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2345,(R (R Z6801 u4 4) u68 68),Z2345,Z2345⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z810,Z4264,Z810,Z810⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5472,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u108 Z2480 108),Z6940,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3247⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3514,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4616,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1960 37),(R (R Z6016 u4 4) u68 68),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2679 120),(R Z7270 u104 104),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3745,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1367 27),Z5097,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2250 108),(R (R Z6739 u4 4) u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u120 (R Z2907 u88 88) 120),(R Z7675 u88 88),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z715,Z4052,Z715,Z715⟩,⟨(R u30 Z1517 30),Z5248,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2377,(R (R Z6843 u4 4) u68 68),Z2377,Z2377⟩,Z3100⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4332,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1773,Z5671,Z1773,Z1773⟩,⟨Z2558,Z7007,Z2558,Z2558⟩,Z3277⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3309,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z927,Z4420,Z927,Z927⟩,⟨Z1847,Z5769,Z1847,Z1847⟩,⟨Z2586,(R Z7083 u88 88),Z2586,Z2586⟩⟩,⟨⟨(R u8 Z368 8),Z3596,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R (R Z1147 u88 88) u94 94),Z4724,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2086,(R Z6318 u104 104),Z2086,Z2086⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7376 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u108 Z610 108),Z3784,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1395 27),Z5133,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2271 108),(R (R Z6763 u4 4) u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2942 121),Z7788,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z758,Z4144,Z758,Z758⟩,⟨(R u91 Z1585 91),Z5346,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2430,(R (R Z6871 u4 4) u68 68),Z2430,Z2430⟩,(R u30 Z3174 30)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3412,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z971 91),Z4488,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1891 101),Z5854,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2626,(R Z7148 u104 104),Z2626,Z2626⟩⟩,⟨⟨Z475,Z3642,Z475,Z475⟩,⟨(R u8 Z1204 8),Z5061,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2141 u44 44),Z6584,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u120 Z2792 120),(R Z7463 u104 104),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z671,Z3824,Z671,Z671⟩,⟨(R u91 Z1427 91),Z5163,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2316 101),(R (R (R Z6785 u4 4) u68 68) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z2976 121)⟩,⟨⟨Z787,Z4212,Z787,Z787⟩,⟨Z1651,Z5431,Z1651,Z1651⟩,⟨(R Z2458 u44 44),(R Z6905 u88 88),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3447,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1015 u4 4),Z4560,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1913 37),(R (R (R Z5984 u4 4) u68 68) u88 88),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2657,(R (R Z7230 u88 88) u104 104),Z2657,Z2657⟩⟩,⟨⟨Z507,Z3706,Z507,Z507⟩,⟨Z1321,Z5082,Z1321,Z1321⟩,⟨Z2170,(R (R Z6725 u4 4) u68 68),Z2170,Z2170⟩,⟨(R u120 Z2841 120),(R Z7544 u104 104),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u30 Z688 30),Z3868,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1505 30),Z5185,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2352,(R (R (R Z6819 u4 4) u68 68) u88 88),Z2352,Z2352⟩,Z3052⟩,⟨⟨Z819,Z4280,Z819,Z819⟩,⟨Z1733,Z5493,Z1733,Z1733⟩,⟨(R u121 Z2516 121),Z6956,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3259⟩⟩,⟨⟨⟨Z300,Z3540,Z300,Z300⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4632,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1970 37),(R (R Z6020 u4 4) u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2686 120),Z7283,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u91 Z555 91),Z3750,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1377 27),Z5103,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2255 108),(R (R Z6744 u4 4) u68 68),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u120 (R (R Z2911 u88 88) u104 104) 120),Z7737,(R u120 (R (R Z2911 u88 88) u104 104) 120),(R u120 (R (R Z2911 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z722 u94 94),Z4068,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1521 30),Z5255,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2381,(R (R Z6847 u4 4) u68 68),Z2381,Z2381⟩,(R u57 Z3112 57)⟩,⟨⟨Z894,Z4348,Z894,Z894⟩,⟨Z1798,Z5677,Z1798,Z1798⟩,⟨Z2564,(R Z7012 u104 104),Z2564,Z2564⟩,(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z4436,Z931,Z931⟩,⟨(R u37 Z1873 37),Z5776,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2590,(R Z7112 u88 88),Z2590,Z2590⟩⟩,⟨⟨(R u1 Z411 1),Z3613,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1158,Z4937,Z1158,Z1158⟩,⟨Z2112,Z6361,Z2112,Z2112⟩,⟨Z2758,(R Z7424 u88 88),Z2758,Z2758⟩⟩,⟨⟨Z640,Z3799,Z640,Z640⟩,⟨(R u27 Z1399 27),Z5139,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2275 108),(R (R Z6769 u4 4) u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z2948 57),(R Z7803 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z768,Z4160,Z768,Z768⟩,⟨(R u91 Z1592 91),Z5356,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2434,(R (R Z6875 u4 4) u68 68),Z2434,Z2434⟩,Z3187⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3418,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z980 91),Z4508,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),(R (R Z5956 u4 4) u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2639,Z7158,Z2639,Z2639⟩⟩,⟨⟨Z482,Z3658,Z482,Z482⟩,⟨Z1212,Z5066,Z1212,Z1212⟩,⟨(R u108 Z2147 108),(R Z6620 u104 104),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2804,(R Z7467 u104 104),Z2804,Z2804⟩⟩,⟨⟨Z675,Z3835,Z675,Z675⟩,⟨Z1446,Z5169,Z1446,Z1446⟩,⟨Z2325,(R (R Z6790 u4 4) u68 68),Z2325,Z2325⟩,(R u121 Z2980 121)⟩,⟨⟨(R u8 Z794 8),Z4228,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5447,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2464,Z6917,Z2464,Z2464⟩,Z3221⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1038 u68 68) u88 88),Z4580,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u101 Z1937 101),(R (R Z5994 u4 4) u68 68),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2667,Z7251,Z2667,Z2667⟩⟩,⟨⟨Z511,Z3715,Z511,Z511⟩,⟨Z1353,Z5087,Z1353,Z1353⟩,⟨(R Z2194 u44 44),(R (R Z6729 u4 4) u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2850,(R (R Z7652 u88 88) u104 104),Z2850,Z2850⟩⟩,⟨⟨Z698,Z3882,Z698,Z698⟩,⟨(R u30 Z1509 30),Z5196,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2361,(R (R (R Z6824 u4 4) u68 68) u88 88),Z2361,Z2361⟩,(R Z3076 u44 44)⟩,⟨⟨Z826,Z4296,Z826,Z826⟩,⟨Z1751,Z5525,Z1751,Z1751⟩,⟨Z2537,(R Z6993 u104 104),Z2537,Z2537⟩,Z3264⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3568,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1108,Z4652,Z1108,Z1108⟩,⟨(R u37 Z1974 37),(R Z6056 u88 88),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2692 120),Z7301,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R Z586 u4 4),Z3756,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u91 Z1381 91),Z5109,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2259 108),(R (R Z6748 u4 4) u68 68),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2926 57),(R Z7744 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z728,Z4084,Z728,Z728⟩,⟨Z1553,Z5276,Z1553,Z1553⟩,⟨Z2389,(R (R Z6852 u4 4) u68 68),Z2389,Z2389⟩,(R u121 Z3136 121)⟩,⟨⟨Z901,Z4368,Z901,Z901⟩,⟨Z1811,Z5686,Z1811,Z1811⟩,⟨Z2568,Z7022,Z2568,Z2568⟩,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z3301 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,Z4388,Z909,Z909⟩,⟨Z1818,Z5692,Z1818,Z1818⟩,⟨Z2578,Z7053,Z2578,Z2578⟩⟩,⟨⟨(R u8 Z355 8),Z3575,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u30 Z1113 30),Z4676,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u101 Z1999 101),(R Z6138 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u37 Z2714 37),(R Z7354 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3762,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u91 Z1387 91),Z5116,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2264 108),(R (R Z6755 u4 4) u68 68),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2933 121),(R Z7771 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z747,Z4104,Z747,Z747⟩,⟨(R u27 Z1564 27),Z5301,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2404,(R (R (R Z6858 u4 4) u68 68) u104 104),Z2404,Z2404⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3373,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,Z4460,Z936,Z936⟩,⟨(R u37 Z1880 37),Z5788,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2600,Z7132,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z441 65),Z3620,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1188 85),Z4981,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2134,(R Z6478 u88 88),Z2134,Z2134⟩,⟨(R Z2775 u56 56),(R Z7445 u104 104),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z656,Z3816,Z656,Z656⟩,⟨(R u27 Z1404 27),Z5152,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2290 37),(R (R Z6776 u4 4) u68 68),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2953 57),(R Z7815 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z776,Z4184,Z776,Z776⟩,⟨(R u30 Z1608 30),Z5379,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2443,(R (R Z6882 u4 4) u68 68),Z2443,Z2443⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3436,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1002,Z4528,Z1002,Z1002⟩,⟨(R u37 Z1906 37),(R (R Z5970 u4 4) u68 68),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2646,(R Z7180 u104 104),Z2646,Z2646⟩⟩,⟨⟨Z497,Z3668,Z497,Z497⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5073,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2156 108),(R (R Z6715 u4 4) u68 68),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R Z2829 u56 56),(R Z7523 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z680,Z3859,Z680,Z680⟩,⟨(R u85 Z1487 85),Z5176,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2339,(R (R Z6797 u4 4) u68 68),Z2339,Z2339⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z806,Z4252,Z806,Z806⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5461,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2473 108),(R Z6934 u88 88),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3240⟩⟩,⟨⟨⟨Z247,Z3508,Z247,Z247⟩,⟨(R u85 Z1070 85),Z4600,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1957 u104 104),(R (R (R Z6000 u4 4) u68 68) u104 104),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2676,Z7261,Z2676,Z2676⟩⟩,⟨⟨(R u27 Z532 27),Z3724,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R Z1358 u94 94),Z5093,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2203 108),(R (R Z6734 u4 4) u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u120 Z2890 120),(R (R Z7664 u88 88) u104 104),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z708,Z3922,Z708,Z708⟩,⟨(R u30 Z1514 30),Z5220,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2371,(R (R Z6839 u4 4) u68 68),Z2371,Z2371⟩,(R u108 Z3095 108)⟩,⟨⟨(R u65 Z859 65),Z4320,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1763,Z5615,Z1763,Z1763⟩,⟨Z2553,Z7003,Z2553,Z2553⟩,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3306,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,Z4404,Z922,Z922⟩,⟨Z1830,Z5736,Z1830,Z1830⟩,⟨Z2582,Z7076,Z2582,Z2582⟩⟩,⟨⟨(R u8 Z362 8),Z3589,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u85 Z1128 85),Z4700,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z2032 u56 56),(R Z6262 u104 104),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7371 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z603,Z3776,Z603,Z603⟩,⟨(R u91 Z1392 91),Z5129,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2268 108),(R (R Z6760 u4 4) u68 68),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2939 121),Z7784,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z753,Z4128,Z753,Z753⟩,⟨(R u27 Z1572 27),Z5317,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2418,(R (R (R Z6862 u4 4) u68 68) u104 104),Z2418,Z2418⟩,(R u30 Z3168 30)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3380,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z964 91),Z4476,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1888 37),Z5816,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2619,Z7140,Z2619,Z2619⟩⟩,⟨⟨Z459,Z3637,Z459,Z459⟩,⟨Z1194,Z5057,Z1194,Z1194⟩,⟨(R Z2138 u44 44),(R Z6540 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R Z2779 u56 56),Z7455,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R Z668 u69 69),Z3821,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1424 91),Z5158,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2310 101),(R (R (R Z6781 u4 4) u68 68) u88 88),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2973 121)⟩,⟨⟨Z784,Z4200,Z784,Z784⟩,⟨Z1626,Z5403,Z1626,Z1626⟩,⟨Z2450,Z6895,Z2450,Z2450⟩,(R Z3208 u94 94)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3443,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1012 u4 4),Z4548,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1910 37),(R (R (R Z5981 u4 4) u68 68) u88 88),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2651,Z7205,Z2651,Z2651⟩⟩,⟨⟨Z504,Z3691,Z504,Z504⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5079,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2160,(R (R Z6721 u4 4) u68 68),Z2160,Z2160⟩,⟨(R u120 Z2837 120),Z7536,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u30 Z685 30),Z3863,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u30 Z1502 30),Z5181,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2348,(R (R Z6802 u4 4) u68 68),Z2348,Z2348⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z813,Z4268,Z813,Z813⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5479,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2485 u104 104),Z6943,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3251⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3515,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4620,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1961 37),(R (R Z6017 u4 4) u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 Z2680 120),(R Z7271 u104 104),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3746,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1371 27),Z5099,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2252 108),(R (R (R Z6740 u4 4) u68 68) u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u120 (R (R Z2908 u88 88) u104 104) 120),(R Z7680 u88 88),(R u120 (R (R Z2908 u88 88) u104 104) 120),(R u120 (R (R Z2908 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z718 u94 94),Z4056,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 Z1518 30),Z5249,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2378,(R (R Z6844 u4 4) u68 68),Z2378,Z2378⟩,Z3105⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4336,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1786,Z5673,Z1786,Z1786⟩,⟨Z2560,Z7008,Z2560,Z2560⟩,Z3280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z3310 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z928,Z4424,Z928,Z928⟩,⟨(R u108 Z1852 108),Z5772,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2587,Z7090,Z2587,Z2587⟩⟩,⟨⟨(R u8 Z369 8),Z3602,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1148,Z4728,Z1148,Z1148⟩,⟨(R u121 Z2093 121),(R Z6320 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7383,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z612 u68 68),Z3786,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u27 Z1396 27),Z5135,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2272 108),(R (R Z6764 u4 4) u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2945 121),Z7789,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z759,Z4148,Z759,Z759⟩,⟨(R u91 Z1586 91),Z5347,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2431,(R (R Z6872 u4 4) u68 68),Z2431,Z2431⟩,(R u30 Z3177 30)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3413,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z973 91),Z4492,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1892 101),(R (R Z5953 u4 4) u68 68),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2627,(R Z7149 u104 104),Z2627,Z2627⟩⟩,⟨⟨Z478,Z3644,Z478,Z478⟩,⟨Z1206,Z5063,Z1206,Z1206⟩,⟨(R Z2143 u44 44),Z6590,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u120 Z2794 120),(R Z7464 u104 104),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z672,Z3825,Z672,Z672⟩,⟨(R u91 Z1428 91),Z5164,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2317 101),(R (R Z6787 u4 4) u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z790,Z4216,Z790,Z790⟩,⟨(R (R Z1653 u88 88) u94 94),Z5432,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R Z2460 u44 44),Z6907,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3213⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3449,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1030,Z4564,Z1030,Z1030⟩,⟨(R u37 Z1914 37),(R (R Z5990 u4 4) u68 68),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2661,(R Z7232 u88 88),Z2661,Z2661⟩⟩,⟨⟨Z508,Z3708,Z508,Z508⟩,⟨(R u30 Z1324 30),Z5083,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2181,(R (R Z6726 u4 4) u68 68),Z2181,Z2181⟩,⟨(R u120 Z2842 120),(R Z7545 u104 104),(R u120 Z2842 120),(R u120 Z2842 120)⟩⟩,⟨⟨Z689,Z3875,Z689,Z689⟩,⟨(R u30 Z1506 30),Z5190,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2353,(R (R (R Z6820 u4 4) u68 68) u88 88),Z2353,Z2353⟩,(R Z3073 u44 44)⟩,⟨⟨Z822,Z4284,Z822,Z822⟩,⟨Z1734,Z5506,Z1734,Z1734⟩,⟨(R u121 Z2519 121),(R Z6972 u88 88),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3260⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3550,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1095,Z4640,Z1095,Z1095⟩,⟨(R u37 Z1971 37),(R (R Z6022 u4 4) u68 68),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2688,(R Z7295 u88 88),Z2688,Z2688⟩⟩,⟨⟨(R u91 Z557 91),Z3752,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1378 91),Z5106,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2256 108),(R (R Z6745 u4 4) u68 68),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2916 57),Z7738,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z723 u94 94),Z4072,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1524 30),Z5256,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2382,(R (R (R Z6848 u4 4) u68 68) u104 104),Z2382,Z2382⟩,(R u57 Z3117 57)⟩,⟨⟨Z896,Z4352,Z896,Z896⟩,⟨Z1799,Z5678,Z1799,Z1799⟩,⟨Z2565,(R Z7013 u104 104),Z2565,Z2565⟩,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,Z4440,Z932,Z932⟩,⟨(R u37 Z1874 37),Z5778,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2591,(R Z7113 u88 88),Z2591,Z2591⟩⟩,⟨⟨(R u1 Z415 1),Z3614,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1169 u21 21),Z4945,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2117,Z6364,Z2117,Z2117⟩,⟨Z2760,(R (R Z7426 u88 88) u104 104),Z2760,Z2760⟩⟩,⟨⟨Z642,Z3810,Z642,Z642⟩,⟨(R u27 Z1400 27),Z5146,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2276,(R (R Z6770 u4 4) u68 68),Z2276,Z2276⟩,⟨(R u57 Z2949 57),(R Z7806 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z770,Z4164,Z770,Z770⟩,⟨(R u91 Z1596 91),Z5361,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2435,(R (R Z6876 u4 4) u68 68),Z2435,Z2435⟩,Z3192⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3420,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z982 91),Z4512,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1898 101),(R (R Z5958 u4 4) u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2641,Z7162,Z2641,Z2641⟩⟩,⟨⟨Z484,Z3661,Z484,Z484⟩,⟨(R u8 Z1213 8),Z5067,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2148,(R Z6622 u104 104),Z2148,Z2148⟩,⟨Z2806,(R Z7502 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z676,Z3839,Z676,Z676⟩,⟨Z1447,Z5171,Z1447,Z1447⟩,⟨Z2329,(R (R Z6791 u4 4) u68 68),Z2329,Z2329⟩,(R u121 Z2981 121)⟩,⟨⟨(R u8 Z795 8),Z4232,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R Z1657 u88 88),Z5454,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2465,Z6922,Z2465,Z2465⟩,Z3231⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3489,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1039 u68 68),Z4584,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1938 101),(R (R Z5996 u4 4) u68 68),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2670 u56 56),Z7253,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z512,Z3716,Z512,Z512⟩,⟨(R Z1354 u94 94),Z5088,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2195 u44 44),(R (R Z6730 u4 4) u68 68),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2852,(R Z7657 u88 88),Z2852,Z2852⟩⟩,⟨⟨Z699,Z3883,Z699,Z699⟩,⟨(R u30 Z1510 30),Z5206,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2362,(R (R (R Z6825 u4 4) u68 68) u88 88),Z2362,Z2362⟩,(R Z3077 u44 44)⟩,⟨⟨(R Z827 u72 72),Z4304,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1759,Z5550,Z1759,Z1759⟩,⟨Z2541,Z6995,Z2541,Z2541⟩,Z3265⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3569,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u30 Z1109 30),Z4656,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u101 Z1995 101),Z6064,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2697,(R Z7312 u104 104),Z2697,Z2697⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3757,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u91 Z1382 91),Z5112,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2260 108),(R (R Z6749 u4 4) u68 68),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2929 57),(R Z7747 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z731,Z4088,Z731,Z731⟩,⟨(R u27 Z1554 27),Z5278,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2390,(R (R Z6853 u4 4) u68 68),Z2390,Z2390⟩,(R u121 Z3137 121)⟩,⟨⟨Z904,Z4372,Z904,Z904⟩,⟨Z1812,Z5687,Z1812,Z1812⟩,⟨Z2570,Z7037,Z2570,Z2570⟩,(R u120 Z3295 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3303,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z914,Z4392,Z914,Z914⟩,⟨Z1819,Z5705,Z1819,Z1819⟩,⟨Z2579,(R Z7060 u104 104),Z2579,Z2579⟩⟩,⟨⟨(R u8 Z356 8),Z3577,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1114,Z4684,Z1114,Z1114⟩,⟨(R u101 Z2000 101),(R Z6140 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u101 Z2729 101),Z7356,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z592,Z3763,Z592,Z592⟩,⟨(R u91 Z1388 91),Z5117,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2265 108),(R (R (R Z6756 u4 4) u68 68) u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2934 121),(R Z7773 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z749,Z4112,Z749,Z749⟩,⟨(R u27 Z1565 27),Z5310,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2406,(R (R (R Z6859 u4 4) u68 68) u104 104),Z2406,Z2406⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z941 27),Z4464,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1881 37),Z5800,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2615,Z7133,Z2615,Z2615⟩⟩,⟨⟨(R u65 Z443 65),Z3632,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1189 85),Z4988,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2135,(R Z6482 u88 88),Z2135,Z2135⟩,⟨(R Z2776 u56 56),Z7447,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z660,Z3817,Z660,Z660⟩,⟨(R u91 Z1421 91),Z5154,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2291 37),(R (R Z6777 u4 4) u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z2954 57)⟩,⟨⟨Z777,Z4188,Z777,Z777⟩,⟨(R u30 Z1620 30),Z5381,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2444,Z6891,Z2444,Z2444⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3437,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1004,Z4532,Z1004,Z1004⟩,⟨(R u37 Z1907 37),(R (R Z5971 u4 4) u68 68),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2647,Z7182,Z2647,Z2647⟩⟩,⟨⟨Z498,Z3670,Z498,Z498⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5074,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2157 108),(R (R Z6716 u4 4) u68 68),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R Z2830 u56 56),Z7525,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u30 Z681 30),Z3860,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u85 Z1493 85),Z5177,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2341,(R (R (R Z6798 u4 4) u68 68) u104 104),Z2341,Z2341⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z807,Z4256,Z807,Z807⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5462,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u108 Z2474 108),Z6936,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3245⟩⟩,⟨⟨⟨Z272,Z3510,Z272,Z272⟩,⟨(R u85 Z1072 85),Z4604,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1958,(R (R Z6006 u4 4) u68 68),Z1958,Z1958⟩,⟨Z2677,(R Z7266 u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u91 Z541 91),Z3742,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1364 27),Z5095,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2205 108),(R (R (R Z6736 u4 4) u68 68) u88 88),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u120 Z2896 120),(R (R Z7665 u88 88) u104 104),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z710,Z3930,Z710,Z710⟩,⟨(R u30 Z1515 30),Z5221,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2374,(R (R (R Z6840 u4 4) u68 68) u104 104),Z2374,Z2374⟩,(R u108 Z3097 108)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4324,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1765,Z5616,Z1765,Z1765⟩,⟨Z2554,Z7004,Z2554,Z2554⟩,Z3274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u120 Z3307 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z924,Z4412,Z924,Z924⟩,⟨(R (R Z1842 u4 4) u44 44),Z5760,(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨Z2583,Z7078,Z2583,Z2583⟩⟩,⟨⟨(R u8 Z363 8),Z3591,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u85 Z1131 85),Z4704,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u57 Z2067 57),(R Z6264 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u101 Z2738 101),(R Z7373 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u108 Z604 108),Z3780,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1393 91),Z5131,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2269 108),(R (R Z6761 u4 4) u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2940 121),Z7785,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z754,Z4132,Z754,Z754⟩,⟨(R u91 Z1580 91),Z5321,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2427,(R (R Z6869 u4 4) u68 68),Z2427,Z2427⟩,Z3172⟩⟩,⟨⟨⟨Z35,Z3382,Z35,Z35⟩,⟨(R u91 Z967 91),Z4480,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1889 101),Z5841,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2621,Z7142,Z2621,Z2621⟩⟩,⟨⟨Z471,Z3639,Z471,Z471⟩,⟨(R Z1199 u88 88),Z5058,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2139 u44 44),Z6578,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u120 Z2781 120),Z7458,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R Z669 u69 69),Z3822,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1425 91),Z5159,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2311 101),(R (R Z6783 u4 4) u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u8 Z785 8),Z4204,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1631,Z5405,Z1631,Z1631⟩,⟨Z2451,Z6898,Z2451,Z2451⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3445,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1013 u4 4),Z4552,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1911 37),(R (R (R Z5982 u4 4) u68 68) u88 88),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2655,(R Z7207 u104 104),Z2655,Z2655⟩⟩,⟨⟨Z505,Z3692,Z505,Z505⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5080,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2161,(R (R Z6722 u4 4) u68 68),Z2161,Z2161⟩,⟨(R u120 Z2839 120),(R Z7540 u104 104),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z686,Z3864,Z686,Z686⟩,⟨(R u30 Z1503 30),Z5182,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2350,(R (R Z6803 u4 4) u68 68),Z2350,Z2350⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z815,Z4272,Z815,Z815⟩,⟨Z1712,Z5481,Z1712,Z1712⟩,⟨(R u57 Z2490 57),(R Z6947 u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3257⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3536,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4624,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1962 37),(R (R Z6018 u4 4) u68 68),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2684 120),Z7278,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3747,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1372 27),Z5100,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2253 108),(R (R Z6742 u4 4) u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u120 (R (R Z2909 u88 88) u104 104) 120),(R Z7733 u104 104),(R u120 (R (R Z2909 u88 88) u104 104) 120),(R u120 (R (R Z2909 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z720 u94 94),Z4060,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1519 30),Z5250,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2379,(R (R Z6845 u4 4) u68 68),Z2379,Z2379⟩,(R u57 Z3106 57)⟩,⟨⟨Z883,Z4340,Z883,Z883⟩,⟨Z1787,Z5674,Z1787,Z1787⟩,⟨Z2562,(R Z7010 u104 104),Z2562,Z2562⟩,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3313,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z929,Z4428,Z929,Z929⟩,⟨(R u108 Z1858 108),Z5773,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2588,(R Z7108 u88 88),Z2588,Z2588⟩⟩,⟨⟨(R u8 Z373 8),Z3603,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1155,Z4732,Z1155,Z1155⟩,⟨(R u121 Z2106 121),Z6332,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7399 u88 88),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z618,Z3789,Z618,Z618⟩,⟨(R u27 Z1397 27),Z5136,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2273 108),(R (R Z6765 u4 4) u68 68),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2946,Z7794,Z2946,Z2946⟩⟩,⟨⟨Z760,Z4152,Z760,Z760⟩,⟨(R u91 Z1590 91),Z5350,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2432,(R (R Z6873 u4 4) u68 68),Z2432,Z2432⟩,(R u30 Z3178 30)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3415,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z977 91),Z4496,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),(R (R Z5954 u4 4) u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2630,(R Z7150 u104 104),Z2630,Z2630⟩⟩,⟨⟨Z480,Z3645,Z480,Z480⟩,⟨(R u8 Z1207 8),Z5064,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2144 108),Z6592,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u120 Z2795 120),(R Z7465 u104 104),(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨Z673,Z3830,Z673,Z673⟩,⟨(R u91 Z1429 91),Z5165,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2320 101),(R (R Z6788 u4 4) u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u8 Z791 8),Z4220,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5433,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R Z2461 u44 44),Z6911,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3219⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3464,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1036 u68 68) u88 88),Z4568,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u37 Z1915 37),(R (R Z5992 u4 4) u68 68),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2662,(R Z7233 u88 88),Z2662,Z2662⟩⟩,⟨⟨Z509,Z3712,Z509,Z509⟩,⟨Z1331,Z5085,Z1331,Z1331⟩,⟨Z2188,(R (R Z6727 u4 4) u68 68),Z2188,Z2188⟩,⟨Z2845,(R Z7643 u88 88),Z2845,Z2845⟩⟩,⟨⟨(R u30 Z690 30),Z3880,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1507 30),Z5191,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2354,(R (R (R (R Z6821 u4 4) u68 68) u88 88) u104 104),Z2354,Z2354⟩,Z3074⟩,⟨⟨(R Z824 u72 72),Z4288,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1735,Z5507,Z1735,Z1735⟩,⟨(R u121 Z2525 121),(R Z6976 u88 88),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3262⟩⟩,⟨⟨⟨Z326,Z3564,Z326,Z326⟩,⟨(R u30 Z1106 30),Z4644,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u37 Z1972 37),(R (R Z6024 u4 4) u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2690 120),Z7297,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z560,Z3754,Z560,Z560⟩,⟨(R u91 Z1379 91),Z5107,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2257 108),(R (R Z6746 u4 4) u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2917 57),(R Z7742 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z724,Z4076,Z724,Z724⟩,⟨(R u30 Z1525 30),Z5257,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2385,(R (R Z6850 u4 4) u68 68),Z2385,Z2385⟩,(R u57 Z3118 57)⟩,⟨⟨Z897,Z4360,Z897,Z897⟩,⟨Z1800,Z5679,Z1800,Z1800⟩,⟨Z2566,(R Z7014 u104 104),Z2566,Z2566⟩,(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z4444,Z933,Z933⟩,⟨(R u37 Z1876 37),Z5780,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2592,(R Z7114 u88 88),Z2592,Z2592⟩⟩,⟨⟨(R u1 Z417 1),Z3615,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1170 u21 21),Z4950,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2122,(R Z6454 u88 88),Z2122,Z2122⟩,⟨Z2762,(R Z7428 u88 88),Z2762,Z2762⟩⟩,⟨⟨Z643,Z3811,Z643,Z643⟩,⟨(R u27 Z1401 27),Z5148,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2278 37),(R (R (R Z6771 u4 4) u68 68) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2950 57),(R Z7807 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z771,Z4168,Z771,Z771⟩,⟨(R u91 Z1597 91),Z5362,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2437,(R (R Z6877 u4 4) u68 68),Z2437,Z2437⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z985,Z4516,Z985,Z985⟩,⟨(R u101 Z1899 101),(R (R Z5960 u4 4) u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2642,Z7164,Z2642,Z2642⟩⟩,⟨⟨Z485,Z3663,Z485,Z485⟩,⟨(R u8 Z1215 8),Z5070,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2150,(R Z6624 u104 104),Z2150,Z2150⟩,⟨Z2819,(R Z7503 u88 88),Z2819,Z2819⟩⟩,⟨⟨(R u30 Z677 30),Z3841,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u30 Z1450 30),Z5172,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2332,(R (R Z6792 u4 4) u68 68),Z2332,Z2332⟩,(R u121 Z2982 121)⟩,⟨⟨Z796,Z4236,Z796,Z796⟩,⟨(R (R Z1658 u88 88) u94 94),Z5455,(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨(R u108 Z2467 108),(R Z6924 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3233⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3491,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1040 u68 68) u88 88),Z4588,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u101 Z1939 101),(R (R (R Z5997 u4 4) u68 68) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2672 u56 56),Z7254,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3718,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1355 u94 94),Z5089,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2197 108),(R (R Z6731 u4 4) u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2858,(R (R Z7661 u88 88) u104 104),Z2858,Z2858⟩⟩,⟨⟨Z701,Z3885,Z701,Z701⟩,⟨(R u30 Z1511 30),Z5209,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2365,(R (R (R Z6826 u4 4) u68 68) u88 88),Z2365,Z2365⟩,(R u108 Z3090 108)⟩,⟨⟨(R Z828 u72 72),Z4308,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1760,Z5587,Z1760,Z1760⟩,⟨Z2544,Z6997,Z2544,Z2544⟩,Z3267⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3570,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u30 Z1110 30),Z4664,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u101 Z1996 101),(R Z6072 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2700,(R (R Z7335 u88 88) u104 104),Z2700,Z2700⟩⟩,⟨⟨(R Z588 u44 44),Z3758,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1383 91),Z5113,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2261 108),(R (R Z6750 u4 4) u68 68),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2930 121),Z7756,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z737,Z4092,Z737,Z737⟩,⟨(R u27 Z1558 27),Z5283,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2392,(R (R Z6854 u4 4) u68 68),Z2392,Z2392⟩,(R u121 Z3138 121)⟩,⟨⟨Z905,Z4376,Z905,Z905⟩,⟨Z1813,Z5688,Z1813,Z1813⟩,⟨Z2571,(R Z7041 u88 88),Z2571,Z2571⟩,Z3297⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33311 ok33311)
