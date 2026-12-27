import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s37545 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 96762929217568) (lf 57349)) (node (lf 8412490009117514285188) (lf 9371657641756916432920) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557073053) (lf 9372081032898448162936) (lf 106115557073053) (lf 106115557073053)) (node (lf 1108016365720617126) (lf 8117414143935113560072) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10470137988) (lf 3178833) (lf 108862657576996) (lf 10470137988)) (node (lf 59927477723179) (lf 9150548914451132366872) (lf 59927477723179) (lf 59927477723179)) (node (lf 127007083520135) (lf 1071955127537877012) (lf 127007083520135) (lf 127007083520135)) (node (lf 141303419363537) (lf 6493992581253686394892) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 48929945329673) (lf 126454038577176) (lf 7674737344151785357360) (lf 48929945329673)) (node (lf 11215908654132681343016) (lf 8265006123018195828766) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 53332287348821) (lf 1062947930162167856) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315284664) (lf 7674539170375017906196) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 990895282651873428) (lf 136351522422836) (lf 8707854109065387671632) (lf 990895282651873428)) (node (lf 4362543145) (lf 9150539918246993887276) (lf 4362543145) (lf 4362543145)) (node (lf 140202699612319) (lf 630578716770140168) (lf 140202699612319) (lf 140202699612319)) (node (lf 9408965512754617893054) (lf 9445804903823055896596) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 114355115524128) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 7379472332187444281368) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228341807) (lf 1112503466297262088) (lf 4228341807) (lf 4228341807)) (node (lf 132507057873125) (lf 1062924286098604040) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 10134659219) (lf 3342685) (lf 8707854084876131860516) (lf 10134659219)) (node (lf 103915460059301) (lf 6198817663272125448220) (lf 103915460059301) (lf 103915460059301)) (node (lf 114362699792520) (lf 103366105989152) (lf 114362699792520) (lf 114362699792520)) (node (lf 2056437) (lf 8707628891700623392780) (lf 2056437) (lf 2056437))) (node (node (lf 1270046982634954770) (lf 136349911810076) (lf 122057602613296) (lf 1270046982634954770)) (node (lf 1080961229026328744) (lf 8855247895680004816936) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 103971162662587912732344344) (lf 13289021510) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072701) (lf 1153002877057499156) (lf 2072701) (lf 2072701))) (node (node (lf 53328528793629) (lf 138551887888456) (lf 1071977664975962200) (lf 53328528793629)) (node (lf 33539064422427) (lf 9298023803242437673012) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555800657) (lf 6493920521460625080328) (lf 53332555800657) (lf 53332555800657)) (node (lf 70926889525313) (lf 8707628899397204787226) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1543577607) (lf 3244337) (lf 1071977664975962144) (lf 1543577607)) (node (lf 828755251310133384) (lf 6862999526919656341528) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 35738221944865) (lf 806234502648332300) (lf 35738221944865) (lf 35738221944865)) (node (lf 69826572574823) (lf 6051198665889813790732) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108257235091) (lf 3482023) (lf 103365502009386) (lf 117108257235091)) (node (lf 6936768500368374268044) (lf 7822194192156302082076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 846775147242684452) (lf 5839167571) (lf 5839167571)) (node (lf 8121131109) (lf 8191246158425383026700) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143888236565) (lf 109962437656616) (lf 122058407919676) (lf 18143888236565)) (node (lf 103916265447589) (lf 8855337967672552390696) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709890978005) (lf 1112518864292118608) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067180221) (lf 8707655917696434176020) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11476967587) (lf 139653010145376) (lf 129757271130206) (lf 11476967587)) (node (lf 35738222026781) (lf 9298167925027583557696) (lf 35738222026781) (lf 35738222026781)) (node (lf 140752589668572) (lf 9445426594857286320136) (lf 140752589668572) (lf 140752589668572)) (node (lf 141303956250817) (lf 8781587012478017601562) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 9740205152082650513412) (lf 3195197) (lf 765702102512386084) (lf 9740205152082650513412)) (node (lf 129205167055019) (lf 8486367048604578218008) (lf 129205167055019) (lf 129205167055019)) (node (lf 1153027620231119024) (lf 1062947927746248716) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1144045712696983726) (lf 84671790792716) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230220957885309060) (lf 3359103) (lf 990885382684606506) (lf 7822230220957885309060)) (node (lf 12819226795) (lf 8855301932278463594524) (lf 12819226795) (lf 12819226795)) (node (lf 14832803989) (lf 12013879338) (lf 14832803989) (lf 14832803989)) (node (lf 16443416757) (lf 1071933684510818316) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537050976269) (lf 131952938975276) (lf 8707854103567829532742) (lf 33537050976269)) (node (lf 2023609) (lf 9298239969427482083368) (lf 2023609) (lf 2023609)) (node (lf 69825498701911) (lf 14899634270) (lf 69825498701911) (lf 69825498701911)) (node (lf 9335178535360133824700) (lf 8781587009179482718228) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274414894044227608580) (lf 7084252369413516525592) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 68723570745373) (lf 9150593983432754987092) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443613413) (lf 90169080578056) (lf 16443613413) (lf 16443613413)) (node (lf 3383707) (lf 936838887815544864) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286727) (lf 3195163) (lf 103359999082528) (lf 286727)) (node (lf 3154452519) (lf 7084306412609045069848) (lf 3154452519) (lf 3154452519)) (node (lf 139100905971885) (lf 806229004821676040) (lf 139100905971885) (lf 139100905971885)) (node (lf 15906726059) (lf 8117459179931387346952) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745353863) (lf 3342673) (lf 936838888352776228) (lf 11745353863)) (node (lf 59926672416805) (lf 9150593950447406153752) (lf 59926672416805) (lf 59926672416805)) (node (lf 126457260597382) (lf 1112497969947000858) (lf 126457260597382) (lf 126457260597382)) (node (lf 141303419347121) (lf 738667310608580620) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 84122774184073) (lf 139648178307096) (lf 936845485422542896) (lf 84122774184073)) (node (lf 11216124835161333661736) (lf 7822194198753371848744) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 66526963769431) (lf 1112497972228702268) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523849851) (lf 738671705165398036) (lf 8523849851) (lf 8523849851))) (node (node (lf 1302559) (lf 123157785346106) (lf 8707863116264642429008) (lf 1302559)) (node (lf 12953526453) (lf 9150593961442522431532) (lf 12953526453) (lf 12953526453)) (node (lf 1144036915530088606) (lf 6936606350433440595976) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023841377) (lf 990876586591125530) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2483200005) (lf 3424553) (lf 1062963868517138464) (lf 2483200005)) (node (lf 10920724719606218145828) (lf 8412490000317058220056) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8523341855) (lf 999897532694511624) (lf 8523341855) (lf 8523341855)) (node (lf 130307900350637) (lf 120955406614536) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 14161240211) (lf 3277151) (lf 129753378816036) (lf 14161240211)) (node (lf 130304812884139) (lf 8264852999531353325596) (lf 130304812884139) (lf 130304812884139)) (node (lf 893009) (lf 135803645329440) (lf 893009) (lf 893009)) (node (lf 2056439) (lf 792710506137124876) (lf 2056439) (lf 2056439))) (node (node (lf 102814874558611) (lf 98966650126366) (lf 140749300564016) (lf 102814874558611)) (node (lf 434227) (lf 7896044225443127574568) (lf 434227) (lf 434227)) (node (lf 14832853203) (lf 1071965574978715718) (lf 14832853203) (lf 14832853203)) (node (lf 70926889361469) (lf 7674584206371291693076) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 35736342732825) (lf 136353669906516) (lf 1153043558988234840) (lf 35736342732825)) (node (lf 105016045559979) (lf 9150666023434607001652) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332555735073) (lf 666607517547266056) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926620958785) (lf 96767358402586) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 10134560903) (lf 3473717) (lf 1071978764487606304) (lf 10134560903)) (node (lf 10994520702001000833058) (lf 8412526029114077249560) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 96718788228421268288241712) (lf 846775145632071692) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1648386740367253550) (lf 7674512144379207122956) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 86321931657349) (lf 3408249) (lf 8117459198623085019178) (lf 86321931657349)) (node (lf 8707709974640019669132) (lf 8855211860285916020764) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698602707) (lf 990890335318802468) (lf 14698602707) (lf 14698602707)) (node (lf 7852564565) (lf 9445624755439914237964) (lf 7852564565) (lf 7852564565))) (node (node (lf 15944730714125) (lf 126455112319016) (lf 9445795918614033694780) (lf 15944730714125)) (node (lf 103915996881045) (lf 8855392010868080934952) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510733455517) (lf 120958292295768) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719037) (lf 103364025614356) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15235113123) (lf 136355548954736) (lf 9445804944504986124382) (lf 15235113123)) (node (lf 68723570860085) (lf 9298239982621621616704) (lf 68723570860085) (lf 68723570860085)) (node (lf 15504023779) (lf 891787497707929608) (lf 15504023779) (lf 15504023779)) (node (lf 9482770506747171700928) (lf 1062934181703254042) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 110511187370119) (lf 3350935) (lf 6936768495413189017636) (lf 110511187370119)) (node (lf 1053944579064430763) (lf 9371810764144247308312) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 15369576581) (lf 98416223059988) (lf 15369576581) (lf 15369576581)) (node (lf 62129856946225) (lf 792710503452639244) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671562903) (lf 85772107743256) (lf 8191345254109859774506) (lf 10671562903)) (node (lf 8781505959783715651750) (lf 9371909845535072895004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 1071955129014272042) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 8781641047976964751372) (lf 974935) (lf 974935))) (node (node (lf 86322065875085) (lf 102266258800686) (lf 8707863110767084290118) (lf 86322065875085)) (node (lf 1564839) (lf 6862999537914772619308) (lf 1564839) (lf 1564839)) (node (lf 1576329145255452758) (lf 15839158380) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 115457138711704186634747966) (lf 1062930883168370708) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 99517413499043) (lf 8412417942723020161048) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557187757) (lf 9150666047623862812768) (lf 106115557187757) (lf 106115557187757)) (node (lf 1099008066820260004) (lf 93467615510536) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260681) (lf 792726996127137824) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3326235) (lf 1062952873400696864) (lf 1204357)) (node (lf 11745435815) (lf 8264898033328603856920) (lf 11745435815) (lf 11745435815)) (node (lf 9298023808194401697964) (lf 806234502379896840) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772442795) (lf 8117504215927661133832) (lf 15772442795) (lf 15772442795))) (node (node (lf 1425566) (lf 3539287) (lf 8707800041680603316260) (lf 1425566)) (node (lf 33538124849165) (lf 9298185917435860516888) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933703852103) (lf 16577151002) (lf 48933703852103) (lf 48933703852103)) (node (lf 1153054011731837104) (lf 8707601870102859120652) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 101165338640532) (lf 102265050841116) (lf 8707800048277673082928) (lf 101165338640532)) (node (lf 106114751783081) (lf 9150359772062875484200) (lf 106114751783081) (lf 106114751783081)) (node (lf 66526426882073) (lf 999902483382517820) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599019) (lf 891794094777696276) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671579287) (lf 139650460008506) (lf 130855843250256) (lf 10671579287)) (node (lf 12953526441) (lf 9372062976718496792620) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329693) (lf 8117197971152999383048) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023808577) (lf 6272631660065350516762) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1122437) (lf 3244331) (lf 122052099637280) (lf 1122437)) (node (lf 97318121824393) (lf 9371720692151699734552) (lf 97318121824393) (lf 97318121824393)) (node (lf 17114341567) (lf 1062947927477813256) (lf 17114341567) (lf 17114341567)) (node (lf 139104396091565) (lf 8781650052977196253192) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801155093) (lf 3457381) (lf 6936768498711723900970) (lf 46732801155093)) (node (lf 130304007577765) (lf 6862945485923151052828) (lf 130304007577765) (lf 130304007577765)) (node (lf 892941) (lf 1466400) (lf 892941) (lf 892941)) (node (lf 2056419) (lf 8707655913298387664908) (lf 2056419) (lf 2056419))) (node (node (lf 120409073901723) (lf 131951999451166) (lf 8781541995173441486908) (lf 120409073901723)) (node (lf 1532083) (lf 7896071247040891846696) (lf 1532083) (lf 1532083)) (node (lf 16846151899) (lf 135803645395024) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658419804) (lf 8707601874500905631764) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10625756950164884652056) (lf 131955757547606) (lf 1071986461069115480) (lf 10625756950164884652056)) (node (lf 7010609527555859234970) (lf 9298167921729048674362) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 70925010280481) (lf 693629111553441800) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304358969569) (lf 7674737332057157451802) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1368199) (lf 3408183) (lf 17180917792) (lf 1368199)) (node (lf 1342104577880973346) (lf 9371756720948718764056) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 106115557171377) (lf 936847138179645452) (lf 106115557171377) (lf 106115557171377)) (node (lf 132507192058031) (lf 8707529812508821061644) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108257235077) (lf 3539321) (lf 9445624771932588654634) (lf 117108257235077)) (node (lf 61027123585067) (lf 8855220867485170778140) (lf 61027123585067) (lf 61027123585067)) (node (lf 1744981) (lf 1062947929356861476) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 114358605185036) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129237069837) (lf 139649252048936) (lf 114362497499206) (lf 51129237069837)) (node (lf 9002857885867424759956) (lf 9150548923247225389096) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103322218653) (lf 140754065293400) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527069) (lf 108861583835156) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 29140078370853) (lf 139654620758136) (lf 9445804952201567518828) (lf 29140078370853)) (node (lf 35738221977629) (lf 9372081002112122585152) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504007331) (lf 9127067656) (lf 15504007331) (lf 15504007331)) (node (lf 9482761497348356702400) (lf 122056126218266) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 756688309476966532) (lf 3522881) (lf 8707655926492527198244) (lf 756688309476966532)) (node (lf 26941055131685) (lf 7896161310237346398232) (lf 26941055131685) (lf 26941055131685)) (node (lf 125358554284164) (lf 936847138716516372) (lf 125358554284164) (lf 125358554284164)) (node (lf 70926084186193) (lf 76971719786508) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14429642899) (lf 95667712540696) (lf 8707863095373921501226) (lf 14429642899)) (node (lf 62125695688749) (lf 9371981903129110954012) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609976631447) (lf 1112503468981616688) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023639) (lf 9445732841830971326476) (lf 2023639) (lf 2023639))) (node (node (lf 121506572230797) (lf 102266661453876) (lf 9445795924111591833670) (lf 121506572230797)) (node (lf 2023591) (lf 7084387488397454164012) (lf 2023591) (lf 2023591)) (node (lf 123710025195735) (lf 17181892736) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304358887647) (lf 8707854076080038838292) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 95119098552453) (lf 9297861658262689251352) (lf 95119098552453) (lf 95119098552453)) (node (lf 103916399665309) (lf 9372063005305799114848) (lf 103916399665309) (lf 103916399665309)) (node (lf 13208400242012121219110) (lf 792708307113869320) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195149) (lf 93464394285088) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335443) (lf 3277089) (lf 13288128544) (lf 1335443)) (node (lf 15503515811) (lf 9297915701458217795608) (lf 15503515811) (lf 15503515811)) (node (lf 9298023808193998979228) (lf 1112485874110955528) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 68727060930661) (lf 8781587002582412951560) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1812111379) (lf 3277145) (lf 11006574628) (lf 1812111379)) (node (lf 97318390292645) (lf 9372026936926361485336) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399367) (lf 98417296834592) (lf 14027399367) (lf 14027399367)) (node (lf 1007733) (lf 7305676342096147333132) (lf 1007733) (lf 1007733))) (node (node (lf 1269787) (lf 123155772080156) (lf 1062946276331159600) (lf 1269787)) (node (lf 132503030833321) (lf 6862999535715749363752) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526963769417) (lf 1071960077420576828) (lf 66526963769417) (lf 66526963769417)) (node (lf 17114816731) (lf 999880487445200916) (lf 17114816731) (lf 17114816731))) (node (node (lf 14966841503) (lf 131954281152576) (lf 9445804936808404729936) (lf 14966841503)) (node (lf 16711622825) (lf 8264979113515059462196) (lf 16711622825) (lf 16711622825)) (node (lf 53332690018337) (lf 8781280757807751200776) (lf 53332690018337) (lf 53332690018337)) (node (lf 70926889590897) (lf 90170288537626) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 11074183301) (lf 3440943) (lf 140746079010848) (lf 11074183301)) (node (lf 101716705222793) (lf 7822203197156533583896) (lf 101716705222793) (lf 101716705222793)) (node (lf 12819226783) (lf 806225706555179020) (lf 12819226783) (lf 12819226783)) (node (lf 1135039063399415980) (lf 8781713103371979554824) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 83418980840616371454885892) (lf 3285391) (lf 8117360119431282688042) (lf 83418980840616371454885892)) (node (lf 103915460010125) (lf 8855193845887406506012) (lf 103915460010125) (lf 103915460010125)) (node (lf 131956429430984) (lf 140749501890592) (lf 131956429430984) (lf 131956429430984)) (node (lf 1859763) (lf 103363488743436) (lf 1859763) (lf 1859763))) (node (node (lf 981886983952629915) (lf 95668786282536) (lf 1071960072789884988) (lf 981886983952629915)) (node (lf 31339638464533) (lf 9298023796645367906344) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675162) (lf 1112511167710609488) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792886373586534460) (lf 7305703368091958116372) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1335331) (lf 125359358771296) (lf 129757136912476) (lf 1335331)) (node (lf 9224227823600260169882) (lf 8855392024062220468288) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345490641) (lf 693629115311538184) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224751841) (lf 8117504225823265783834) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1122313) (lf 3391803) (lf 6494019616045590200356) (lf 1122313)) (node (lf 102815948431523) (lf 9371783742546483036184) (lf 102815948431523) (lf 102815948431523)) (node (lf 869299194305118384) (lf 1112510063635562508) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1144046262788374758) (lf 7305604284502109274124) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7822122132367603810436) (lf 3391869) (lf 114360618450986) (lf 7822122132367603810436)) (node (lf 12819243183) (lf 7084387479601361141788) (lf 12819243183) (lf 12819243183)) (node (lf 14832804051) (lf 1112497971020742698) (lf 14832804051) (lf 14832804051)) (node (lf 16980549845) (lf 990868890010189836) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129505521685) (lf 109962706092076) (lf 13288276038) (lf 51129505521685)) (node (lf 1515699) (lf 9298167911833444024360) (lf 1515699) (lf 1515699)) (node (lf 1135030266232520860) (lf 1062970470351863900) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345131228) (lf 8117504222524730900500) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88255274414894044227608610) (lf 6346382606463792283672) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 68723839311901) (lf 9150593976835685220424) (lf 68723839311901) (lf 68723839311901)) (node (lf 1603345246266892386) (lf 6272631650169745866760) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3260675) (lf 8781713113267584204826) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1155085) (lf 3227975) (lf 7674737337554715590692) (lf 1155085)) (node (lf 33538124898341) (lf 9298113859841822457880) (lf 33538124898341) (lf 33538124898341)) (node (lf 1468220762355195910) (lf 12013699092) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 13577380161132323012656) (lf 1062926485121400844) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7895918115861830975622) (lf 109961363914776) (lf 9445795908718429044778) (lf 7895918115861830975622)) (node (lf 35737416605737) (lf 9372062967922403770396) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568553951382) (lf 999897535378866224) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872496543863466033208) (lf 8781713105571002810380) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 121508719730837) (lf 123157382692916) (lf 1062963868517204048) (lf 121508719730837)) (node (lf 4362543157) (lf 9371810775139363586092) (lf 4362543157) (lf 4362543157)) (node (lf 123710025162911) (lf 1153051255569834092) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099734106334) (lf 129752305074196) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229502117) (lf 7084261376612771282968) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100906021021) (lf 9372063007504822370404) (lf 139100906021021) (lf 139100906021021)) (node (lf 131407143297191) (lf 8707655911099364409352) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178773) (lf 1062942977795899424) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3326229) (lf 11811553312) (lf 155653)) (node (lf 8412526037914533249156) (lf 6346436649659320827928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139101174472877) (lf 806221308240166920) (lf 139101174472877) (lf 139101174472877)) (node (lf 16040960235) (lf 103363220307976) (lf 16040960235) (lf 16040960235))) (node (node (lf 11543879812) (lf 3211601) (lf 8707755005684329529380) (lf 11543879812)) (node (lf 59926403964941) (lf 9298122867041077215256) (lf 59926403964941) (lf 59926403964941)) (node (lf 127008023044231) (lf 806234503587856410) (lf 127008023044231) (lf 127008023044231)) (node (lf 141303419363505) (lf 6936714439023520940044) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 48930482233353) (lf 131951596797976) (lf 891809489148756016) (lf 48930482233353)) (node (lf 11216124826914795126824) (lf 6641602578033813061672) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 66526426882133) (lf 1112518862144634928) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905708437688) (lf 693635712381304852) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 990895282651873420) (lf 138550545711156) (lf 8781641085360360095824) (lf 990895282651873420)) (node (lf 8120705081) (lf 8265105209906579554348) (lf 8120705081) (lf 8120705081)) (node (lf 1144037465621479638) (lf 6051162634893771505672) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2105473) (lf 846761396367786010) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 990906273405468704) (lf 2483101701)) (node (lf 1384489) (lf 7822194189957278826520) (lf 1384489) (lf 1384489)) (node (lf 4228341791) (lf 98415418212360) (lf 4228341791) (lf 4228341791)) (node (lf 139104396091627) (lf 1071931485487562760) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403094675) (lf 3162463) (lf 122056797306916) (lf 10403094675)) (node (lf 95119232770189) (lf 6346391615862070296604) (lf 95119232770189) (lf 95119232770189)) (node (lf 1925339) (lf 135802302988320) (lf 1925339) (lf 1925339)) (node (lf 2007267) (lf 6936768482219049484300) (lf 2007267) (lf 2007267))) (node (node (lf 87421711769747) (lf 138548935098396) (lf 8707863098672456384560) (lf 87421711769747)) (node (lf 1080969475564880044) (lf 9297969753449839362088) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 103972048137830297584074776) (lf 16577511494) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 68727731888189) (lf 6493992585651732906004) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 35736342749209) (lf 139651399532616) (lf 1153042459476590680) (lf 35736342749209)) (node (lf 67623924883483) (lf 8855401024664405458996) (lf 67623924883483) (lf 67623924883483)) (node (lf 70925010313305) (lf 6936642379230459625480) (lf 70925010313305) (lf 70925010313305)) (node (lf 70926889394241) (lf 7674638252865355120666) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2617319431) (lf 3309873) (lf 1153042459476590624) (lf 2617319431)) (node (lf 828759099802173576) (lf 7084360455804573614104) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 70922862567473) (lf 806237801183264780) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129856897071) (lf 6493920523659648335884) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516339626131) (lf 3391859) (lf 8707709972986590625834) (lf 99516339626131)) (node (lf 8707709976289488486564) (lf 7895981168451274506268) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430150867) (lf 936847139790258212) (lf 14430150867) (lf 14430150867)) (node (lf 8121131093) (lf 108861046964236) (lf 8121131093) (lf 8121131093))) (node (node (lf 18143888236557) (lf 116559507521576) (lf 129754989428796) (lf 18143888236557)) (node (lf 103916265447573) (lf 9298059825442386935848) (lf 103916265447573) (lf 103916265447573)) (node (lf 139103322218715) (lf 1071971072536854608) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067049149) (lf 7305757411287486660628) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15235063971) (lf 138553766936676) (lf 130856782774366) (lf 15235063971)) (node (lf 68723839311931) (lf 9371954901322555981888) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564942032) (lf 765686706262507528) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141303956119745) (lf 9445669799132769419290) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 79791760605869319544422404) (lf 3277117) (lf 8117333094534983532580) (lf 79791760605869319544422404)) (node (lf 129205167022243) (lf 8855301930079440338968) (lf 129205167022243) (lf 129205167022243)) (node (lf 1153027620096901296) (lf 1112518859728715788) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1974385) (lf 8781343810401557757964) (lf 1974385) (lf 1974385))) (node (node (lf 2080579607) (lf 3383707) (lf 11409227818) (lf 2080579607)) (node (lf 16040452267) (lf 9150449837458353291292) (lf 16040452267) (lf 16040452267)) (node (lf 134705007206549) (lf 16577282090) (lf 134705007206549) (lf 134705007206549)) (node (lf 991351) (lf 1152998479011446796) (lf 991351) (lf 991351))) (node (node (lf 51129237020685) (lf 136350985551916) (lf 8781641079862801956934) (lf 51129237020685)) (node (lf 1564851) (lf 9372026945722454507560) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 16577708126) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872510601273245884) (lf 9445669795834234535956) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 95119098552483) (lf 7822122132363240767512) (lf 95119098552483) (lf 95119098552483)) (node (lf 95507501207548606221221916) (lf 9150593984532266614870) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 134706081079461) (lf 8707601867903835865096) (lf 134706081079461) (lf 134706081079461)) (node (lf 3178761) (lf 990882084149297184) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3244315) (lf 990895278289027104) (lf 286739)) (node (lf 6912548903) (lf 7379454317788934766616) (lf 6912548903) (lf 6912548903)) (node (lf 139100905971869) (lf 1112473779482869768) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040943843) (lf 108860778528776) (lf 16040943843) (lf 16040943843))) (node (node (lf 11678236806) (lf 3391829) (lf 8117504231320823922724) (lf 11678236806)) (node (lf 33538393350157) (lf 9298167903037351002136) (lf 33538393350157) (lf 33538393350157)) (node (lf 1035945575462789254) (lf 936847139119169562) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132507057660081) (lf 8117306059743079727116) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101715094446217) (lf 92369446043676) (lf 8117504237917893689392) (lf 101715094446217)) (node (lf 97318524526761) (lf 7895981175048344272936) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332287348761) (lf 103366106218556) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615675) (lf 765693303332274196) (lf 8389615675) (lf 8389615675))) (node (node (lf 18144022454295) (lf 126456320278586) (lf 8781650092559614853200) (lf 18144022454295)) (node (lf 12416622761) (lf 9150666019036560490540) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 7305541231908302716936) (lf 1843297) (lf 1843297)) (node (lf 70927023841345) (lf 10335027226) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9463472261) (lf 3457321) (lf 1071971067906097184) (lf 9463472261)) (node (lf 10920724719606218145800) (lf 8855211858086892765208) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12953575611) (lf 1112511162878771208) (lf 12953575611) (lf 12953575611)) (node (lf 139104127639725) (lf 8707854069482969071624) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 130852890460196) (lf 7748434236364146507923)) (node (lf 130303739125901) (lf 9371657643955939688476) (lf 130303739125901) (lf 130303739125901)) (node (lf 663565) (lf 120958292295712) (lf 663565) (lf 663565)) (node (lf 2023651) (lf 8117360102938608271372) (lf 2023651) (lf 2023651))) (node (node (lf 120409073885339) (lf 105563719991326) (lf 8781713125362212110384) (lf 120409073885339)) (node (lf 483379) (lf 8264979106917989695528) (lf 483379) (lf 483379)) (node (lf 16846135515) (lf 1112519963132674118) (lf 16846135515) (lf 16846135515)) (node (lf 68727329366109) (lf 8117306064141126238228) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 53328528777241) (lf 138552693194836) (lf 15838576728) (lf 53328528777241)) (node (lf 103916399583387) (lf 9372026952319524274228) (lf 103916399583387) (lf 103916399583387)) (node (lf 70925010313249) (lf 81372987424776) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926084087873) (lf 8707655920994969059354) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 11208302727) (lf 3506485) (lf 1153043558988234784) (lf 11208302727)) (node (lf 1342097980676988962) (lf 8855247886883911794712) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 96718788228421268288241696) (lf 1112492471449255948) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140203907735787) (lf 666609716570521612) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516339658901) (lf 3424633) (lf 8191246174918057443370) (lf 99516339658901)) (node (lf 8707709976289488437388) (lf 9150359765465805717532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 990882085961695268) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 936825694213242892) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537051025429) (lf 131952670539816) (lf 936857580050448454) (lf 33537051025429)) (node (lf 134702859460773) (lf 9150539916047970631720) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103053766813) (lf 1466456) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653533) (lf 7674737328758622568468) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8338730055520019054755) (lf 138554572243056) (lf 130857722298476) (lf 8338730055520019054755)) (node (lf 33539064438813) (lf 9372026958916594040896) (lf 33539064438813) (lf 33539064438813)) (node (lf 15772459235) (lf 936823494652723208) (lf 15772459235) (lf 15772459235)) (node (lf 9482770506747171569856) (lf 120956614574106) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 110511187370117) (lf 3375425) (lf 7305703376888051138596) (lf 110511187370117)) (node (lf 1053944578930204834) (lf 7896107267041817853976) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15302557896) (lf 806241100255068180) (lf 15302557896) (lf 15302557896)) (node (lf 70926084202577) (lf 846753699786391564) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10268893319) (lf 86871619387416) (lf 120957688315946) (lf 10268893319)) (node (lf 1450033) (lf 8855446047466539712540) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 846775148047990832) (lf 52232775721031) (lf 52232775721031)) (node (lf 2040055) (lf 9445723834631716569100) (lf 2040055) (lf 2040055))) (node (node (lf 103914386186389) (lf 123156980039726) (lf 129755660517446) (lf 103914386186389)) (node (lf 1564823) (lf 7084360466799689891884) (lf 1564823) (lf 1564823)) (node (lf 1576312652513853470) (lf 16577822828) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 115457138711704186634616894) (lf 1071938082557329428) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125905692565667) (lf 8486204919017992585240) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557187741) (lf 9298240000213807661152) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892455) (lf 8707628889501600137224) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 846770192460890144) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 1071960072789655584) (lf 1335429)) (node (lf 11342766215) (lf 8412471985918548705304) (lf 11342766215) (lf 11342766215)) (node (lf 9298023808194401697948) (lf 806237800914829320) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16846250155) (lf 8191291192222633558024) (lf 16846250155) (lf 16846250155))) (node (node (lf 11678236806) (lf 3178841) (lf 8781587017975575740452) (lf 11678236806)) (node (lf 59927477723173) (lf 9150620972045170425880) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120453641) (lf 1112518860668239898) (lf 44535120453641) (lf 44535120453641)) (node (lf 1085498367919390896) (lf 9445471633052583362572) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 828746454143238280) (lf 105563585773596) (lf 990888681219489840) (lf 828746454143238280)) (node (lf 132503030849705) (lf 9297933724652820332584) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526963769429) (lf 12617932860) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980599003) (lf 936830091722489876) (lf 16980599003) (lf 16980599003))) (node (node (lf 12819095707) (lf 116561118134336) (lf 140751448047696) (lf 12819095707)) (node (lf 12953526425) (lf 9372080991117006307372) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051105) (lf 8190984947447971807240) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023743073) (lf 7305649328194964455450) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 10000375941) (lf 3260715) (lf 720928) (lf 10000375941)) (node (lf 101716705222821) (lf 6641611576436974796824) (lf 101716705222821) (lf 101716705222821)) (node (lf 12819325103) (lf 1071955126732570632) (lf 12819325103) (lf 12819325103)) (node (lf 139104127590573) (lf 129751499767816) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83417800140907063963435012) (lf 3424615) (lf 7305703380186586021930) (lf 83417800140907063963435012)) (node (lf 103915728511117) (lf 7084306414808068325404) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 2023456) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 7305757406889440149516) (lf 2056403) (lf 2056403))) (node (node (lf 120409073868947) (lf 138549069316126) (lf 114361826410556) (lf 120409073868947)) (node (lf 1466531) (lf 8265006128515753967656) (lf 1466531) (lf 1466531)) (node (lf 14967070875) (lf 990906279244038224) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672658419772) (lf 7674611227969055965204) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10625756967207516225564) (lf 136353804124246) (lf 1153051255569743960) (lf 10625756967207516225564)) (node (lf 9224227824150620029098) (lf 9150620990736868098106) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 70925010214945) (lf 6493947543058389352456) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304358904001) (lf 108861986488346) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1630343) (lf 3424567) (lf 1071986461069115424) (lf 1630343)) (node (lf 96218878664867) (lf 7084387477402337886232) (lf 96218878664867) (lf 96218878664867)) (node (lf 141300197728441) (lf 1112503466565697548) (lf 141300197728441) (lf 141300197728441)) (node (lf 140203907735727) (lf 9445399575458545303564) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136316053) (lf 3187075) (lf 936842186887659562) (lf 117110136316053)) (node (lf 11142328850567662002214) (lf 6862999529118679597084) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 64327672078421) (lf 806241101731463210) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712114389) (lf 8707800028486463782924) (lf 16712114389) (lf 16712114389))) (node (node (lf 51131384569883) (lf 98967589650476) (lf 8707800060372300988486) (lf 51131384569883)) (node (lf 9002839869819446395028) (lf 9298122875837170237480) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053717661) (lf 999920075568562268) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664527037) (lf 8707754996888236507156) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 55528357437477) (lf 139654889193596) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723839311925) (lf 8265105225299742343240) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772442787) (lf 1062924286098145288) (lf 15772442787) (lf 15772442787)) (node (lf 3162371) (lf 8707863086577828479002) (lf 3162371) (lf 3162371)))) (node (node (node (lf 900803497552822404) (lf 3547567) (lf 7305757420083579682852) (lf 900803497552822404)) (node (lf 33538393350187) (lf 8265096191712208519192) (lf 33538393350187) (lf 33538393350187)) (node (lf 15302557828) (lf 1112503467102568468) (lf 15302557828) (lf 15302557828)) (node (lf 70926084186161) (lf 990868890009731084) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10671546503) (lf 98966247473176) (lf 129753781469226) (lf 10671546503)) (node (lf 35737416622121) (lf 9150666010240467468316) (lf 35737416622121) (lf 35737416622121)) (node (lf 118211661586583) (lf 98418102566960) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 129751768203276) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730843) (lf 105565196386356) (lf 990906273405534288) (lf 121508719730843)) (node (lf 2023575) (lf 9297996777246626889772) (lf 2023575) (lf 2023575)) (node (lf 140202833862875) (lf 1071986465699643500) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358887615) (lf 9445723839029763080212) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125905692598437) (lf 9371648634557661675544) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100906021045) (lf 9372081019704308629600) (lf 139100906021045) (lf 139100906021045)) (node (lf 131407143526599) (lf 8117360100739585015816) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244301) (lf 990885382684229664) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 89070240841860) (lf 3293473) (lf 1062958370958917664) (lf 89070240841860)) (node (lf 11745419399) (lf 9371702677753190219800) (lf 11745419399) (lf 11745419399)) (node (lf 4362592315) (lf 846775145363636232) (lf 4362592315) (lf 4362592315)) (node (lf 62129722662957) (lf 990866690986934280) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5570207763) (lf 3178845) (lf 1062939679261392932) (lf 5570207763)) (node (lf 103915728511147) (lf 9298275989428408090648) (lf 103915728511147) (lf 103915728511147)) (node (lf 13490512009) (lf 98417699536928) (lf 13490512009) (lf 13490512009)) (node (lf 958563) (lf 7674611223571009454092) (lf 958563) (lf 958563))) (node (node (lf 10404224882845128286226) (lf 125354795368476) (lf 1071953475720118320) (lf 10404224882845128286226)) (node (lf 132504104607917) (lf 7084360464600666636328) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287234073) (lf 936857586157355078) (lf 53332287234073) (lf 53332287234073)) (node (lf 17114816699) (lf 9932374036) (lf 17114816699) (lf 17114816699))) (node (node (lf 999903581552459926) (lf 136352327729216) (lf 999920069864292440) (lf 999903581552459926)) (node (lf 16711622809) (lf 8855274923874838855732) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329681) (lf 9445363544462503018504) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889590881) (lf 8707601877799440515098) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1220741) (lf 3457327) (lf 999920069864292384) (lf 1220741)) (node (lf 6789194545579406164104) (lf 7895990173451506008088) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 17114325167) (lf 806229005090111500) (lf 17114325167) (lf 17114325167)) (node (lf 1135037413930598572) (lf 9445795890026731372552) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 83418980840616371656237060) (lf 3342703) (lf 96768432144426) (lf 83418980840616371656237060)) (node (lf 130304812884133) (lf 6641602571436743295004) (lf 130304812884133) (lf 130304812884133)) (node (lf 15034097864) (lf 140754065293344) (lf 15034097864) (lf 15034097864)) (node (lf 1728691) (lf 7674737324360576057356) (lf 1728691) (lf 1728691))) (node (node (lf 981886983818403986) (lf 98967321215016) (lf 120958896275516) (lf 981886983818403986)) (node (lf 33538661720085) (lf 9371810772940340330536) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810525) (lf 13960110160) (lf 1810525) (lf 1810525)) (node (lf 141304224768221) (lf 7674638249566820237332) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 2885984291) (lf 131956428636256) (lf 130856648556636) (lf 2885984291)) (node (lf 1548349) (lf 8265105220901695832128) (lf 1548349) (lf 1548349)) (node (lf 141302345474257) (lf 8117261021547782684680) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224686305) (lf 8191291202118238208026) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 40134926082057) (lf 3440955) (lf 6936741473815424745508) (lf 40134926082057)) (node (lf 129205167038635) (lf 7822284261949826400280) (lf 129205167038635) (lf 129205167038635)) (node (lf 9445602264933595545776) (lf 999897532962947084) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1080995317913796782) (lf 7674539165976971395084) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822230220957885309074) (lf 3416479) (lf 8707800044979138199594) (lf 7822230220957885309074)) (node (lf 131404458762415) (lf 8264979100320919928860) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510330785941) (lf 936847140192911402) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549813) (lf 999876089399148556) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537319477261) (lf 117659287601196) (lf 1062958370959065158) (lf 33537319477261)) (node (lf 1564857) (lf 9371954888128416448552) (lf 1564857) (lf 1564857)) (node (lf 1135028616763703452) (lf 1112518865097424988) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872513900345131196) (lf 8191291198819703324692) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88255274378863047984037892) (lf 6420169582758764707864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33538661785629) (lf 8265105231896812109908) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906676963) (lf 6493992579054663139336) (lf 15906676963) (lf 15906676963)) (node (lf 3293443) (lf 9445795899922336022554) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1206988891270258692) (lf 3260743) (lf 891802892078989348) (lf 1206988891270258692)) (node (lf 24741897609229) (lf 9371900836136794882072) (lf 24741897609229) (lf 24741897609229)) (node (lf 1468229558448218118) (lf 16577101844) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 141303419363565) (lf 1071933684510359564) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1253401) (lf 116558433779736) (lf 9445804915917683802154) (lf 1253401)) (node (lf 62125695672361) (lf 9372080982320913285148) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108003719927611542) (lf 1112511165563125808) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303956283577) (lf 9445795892225754628108) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121508719730829) (lf 125356405981236) (lf 1153035862406791248) (lf 121508719730829)) (node (lf 3825639465) (lf 8855337969871575646252) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862815) (lf 1153057310131617900) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099734106302) (lf 130851816718356) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229436549) (lf 8264852997332330070040) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557138605) (lf 9298276037806919712880) (lf 106115557138605) (lf 106115557138605)) (node (lf 1108016365720846534) (lf 8781442887394336833544) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3195157) (lf 1071950177184858144) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 286725) (lf 3408153) (lf 1062946276330831904) (lf 286725)) (node (lf 8412526040113556504708) (lf 6641584554839210524696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139101174472861) (lf 1112466082901360648) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906726115) (lf 8707709954294892953608) (lf 15906726115) (lf 15906726115))) (node (node (lf 11544002701) (lf 3244369) (lf 8781541981979301953572) (lf 11544002701)) (node (lf 33538393350181) (lf 9371909843336049639448) (lf 33538393350181) (lf 33538393350181)) (node (lf 126458200129735) (lf 806241100657721370) (lf 126458200129735) (lf 126458200129735)) (node (lf 132507191877809) (lf 7305649320498383061004) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48932092846089) (lf 136349643374616) (lf 108863462883376) (lf 48932092846089)) (node (lf 11216124835161333678124) (lf 7084324435803647606824) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 48934106603545) (lf 1153019922709741616) (lf 48934106603545) (lf 48934106603545)) (node (lf 140754200477880) (lf 8117261028144852451348) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 8117414155484147122316) (lf 139650057355316) (lf 9445723872015111913552) (lf 8117414155484147122316)) (node (lf 8120639529) (lf 9150548925446248644652) (lf 8120639529) (lf 8120639529)) (node (lf 1008928926708973726) (lf 6272523563778688778248) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70927023841401) (lf 936833390257373210) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 999913472794427424) (lf 1409392645)) (node (lf 26940786647049) (lf 7895981166252251250712) (lf 26940786647049) (lf 26940786647049)) (node (lf 8523341883) (lf 135798813556744) (lf 8523341883) (lf 8523341883)) (node (lf 132507057873069) (lf 1152996279988191240) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161191059) (lf 3211615) (lf 8707863092075386617892) (lf 14161191059)) (node (lf 130303739125925) (lf 7084261378811794538524) (lf 130303739125925) (lf 130303739125925)) (node (lf 1917146) (lf 108863664209952) (lf 1917146) (lf 1917146)) (node (lf 2007251) (lf 7305703363693911605260) (lf 2007251) (lf 2007251))) (node (node (lf 102815008792731) (lf 139648446742556) (lf 129754184122416) (lf 102815008792731)) (node (lf 1080969475564880040) (lf 7084387486198430908456) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 103972048137830297449857048) (lf 1062958375723958342) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 70926889492573) (lf 6936714443421567451156) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 53328528793625) (lf 117661971955796) (lf 14898937944) (lf 53328528793625)) (node (lf 94905178124558541550665770) (lf 9298167918430513791028) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555800609) (lf 7305577260705321746440) (lf 53332555800609) (lf 53332555800609)) (node (lf 70926621089889) (lf 792718202718519322) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 4764803079) (lf 3375413) (lf 14898937888) (lf 4764803079)) (node (lf 828759099802157192) (lf 7822230218754297856024) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 70922862567457) (lf 806241099718197260) (lf 70922862567457) (lf 70922862567457)) (node (lf 69826572574767) (lf 6936642381429482881036) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108525670547) (lf 3252619) (lf 7674737340853250474026) (lf 117108525670547)) (node (lf 8707655931444491223180) (lf 8264916049926136627228) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698586323) (lf 1112503468176310308) (lf 14698586323) (lf 14698586323)) (node (lf 8121131061) (lf 8707754992490189996044) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477275) (lf 117659019165736) (lf 130854501072956) (lf 33537319477275)) (node (lf 101716973625493) (lf 7896161319033439420456) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709890977949) (lf 1112519963803762768) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719085) (lf 846758099712180244) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11476983971) (lf 136354877866086) (lf 140752387571806) (lf 11476983971)) (node (lf 33539064504365) (lf 9150620994035402981440) (lf 33539064504365) (lf 33539064504365)) (node (lf 140752589668560) (lf 792708304429383688) (lf 140752589668560) (lf 140752589668560)) (node (lf 141303419248833) (lf 990876586591584282) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 9740205152083657170950) (lf 3309885) (lf 93469494558756) (lf 9740205152083657170950)) (node (lf 837765199746654370) (lf 9150449835259330035736) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 15369674953) (lf 1112519959240359948) (lf 15369674953) (lf 15369674953)) (node (lf 70926084202605) (lf 738667307118886924) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 5838675991) (lf 3473791) (lf 1062942977796276266) (lf 5838675991)) (node (lf 16040452263) (lf 9298023790048298139676) (lf 16040452263) (lf 16040452263)) (node (lf 16443416725) (lf 1062947929759514666) (lf 16443416725) (lf 16443416725)) (node (lf 1040503) (lf 8191345237617185357836) (lf 1040503) (lf 1040503))) (node (node (lf 51131384569877) (lf 138550008840236) (lf 9445723866517553774662) (lf 51131384569877)) (node (lf 1466535) (lf 9298275998224501112872) (lf 1466535) (lf 1466535)) (node (lf 69825498701855) (lf 1062971569863491678) (lf 69825498701855) (lf 69825498701855)) (node (lf 2089087) (lf 990873288056700948) (lf 2089087) (lf 2089087))) (node (node (lf 99517145063587) (lf 7895909108658213191704) (lf 99517145063587) (lf 99517145063587)) (node (lf 95509714830349899919622172) (lf 9371954913417183887446) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15906676901) (lf 7674611221371986198536) (lf 15906676901) (lf 15906676901)) (node (lf 3211529) (lf 11006148640) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1161947396767268868) (lf 3277083) (lf 999902477677985824) (lf 1161947396767268868)) (node (lf 6912598055) (lf 7822176175558769311768) (lf 6912598055) (lf 6912598055)) (node (lf 139100905906333) (lf 98415417753608) (lf 139100905906333) (lf 139100905906333)) (node (lf 16846282987) (lf 8781541966586139164680) (lf 16846282987) (lf 16846282987))) (node (node (lf 1294470) (lf 3490133) (lf 8191291207615796346916) (lf 1294470)) (node (lf 59927477755949) (lf 9371954879332323426328) (lf 59927477755949) (lf 59927477755949)) (node (lf 126458200121478) (lf 1112503467505221658) (lf 126458200121478) (lf 126458200121478)) (node (lf 141303419117745) (lf 8191093036038052151308) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 828746454143238280) (lf 94568469331996) (lf 8191291214212866113584) (lf 828746454143238280)) (node (lf 106114751783085) (lf 8264916056523206393896) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882121) (lf 990895284127760444) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523833403) (lf 792714901499150356) (lf 8523833403) (lf 8523833403))) (node (node (lf 34636831121435) (lf 131953878499386) (lf 9445732879214366670928) (lf 34636831121435)) (node (lf 12416622745) (lf 9298239971626505338924) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051161) (lf 7674476113383164837896) (lf 53332690051161) (lf 53332690051161)) (node (lf 70927023808625) (lf 1062934181702795290) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 1153035862406725664) (lf 10000343173)) (node (lf 97318121824421) (lf 9150359763266782461976) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953575599) (lf 12013600776) (lf 12953575599) (lf 12953575599)) (node (lf 139104396091621) (lf 122054918258696) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1220629) (lf 3342687) (lf 140748495257636) (lf 1220629)) (node (lf 103915728511141) (lf 6346436651858344083484) (lf 103915728511141) (lf 103915728511141)) (node (lf 893021) (lf 135804450734112) (lf 893021) (lf 893021)) (node (lf 2023635) (lf 8191147079233580695564) (lf 2023635) (lf 2023635))) (node (node (lf 102815008776339) (lf 117658348077086) (lf 9445795912016963928112) (lf 102815008776339)) (node (lf 417811) (lf 9297996775047603634216) (lf 417811) (lf 417811)) (node (lf 14832853147) (lf 1153057307581481030) (lf 14832853147) (lf 14832853147)) (node (lf 68727329235005) (lf 8191093040436098662420) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 53330676293657) (lf 123159664394326) (lf 15972810840) (lf 53330676293657)) (node (lf 138001394393259) (lf 8265006138411358617658) (lf 138001394393259) (lf 138001394393259)) (node (lf 70925010280529) (lf 8707529810309797806088) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304359002337) (lf 8117414153830718210074) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13355786375) (lf 3522869) (lf 15838576672) (lf 13355786375)) (node (lf 1342104577880981547) (lf 9150395792063801491480) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 141300197744829) (lf 891811141905858572) (lf 141300197744829) (lf 141300197744829)) (node (lf 132507192090799) (lf 8117234002149041668108) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108525703317) (lf 3449251) (lf 108863060230186) (lf 117108525703317)) (node (lf 1433647) (lf 9297933718055750565916) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 12013830180) (lf 14698569875) (lf 14698569875)) (node (lf 7852433461) (lf 8117504218126684389388) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129237069845) (lf 136350717116456) (lf 8117504250012521594950) (lf 51129237069845)) (node (lf 6936804533563976614036) (lf 8265105207707556298792) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 139103322218709) (lf 2023512) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224653501) (lf 891794095985967124) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1351717) (lf 139654083887216) (lf 140753327095916) (lf 1351717)) (node (lf 68723570860077) (lf 9298276011418640646208) (lf 68723570860077) (lf 68723570860077)) (node (lf 15369789603) (lf 990866690986475528) (lf 15369789603) (lf 15369789603)) (node (lf 9482770506746634698944) (lf 8707854079378573721626) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 110512261111941) (lf 3408193) (lf 7674638258362913259556) (lf 110512261111941)) (node (lf 1053944579064422562) (lf 8265042148516679974936) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14228717700) (lf 846775146168942612) (lf 14228717700) (lf 14228717700)) (node (lf 70926084202545) (lf 891789696731185164) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14429659287) (lf 92369177608216) (lf 8707854088174666743850) (lf 14429659287)) (node (lf 26941189365801) (lf 9298167905236374257692) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038939215151126) (lf 891811144321777712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089207) (lf 122055186694156) (lf 2089207) (lf 2089207))) (node (node (lf 121506572230805) (lf 131953073193006) (lf 130855172161606) (lf 121506572230805)) (node (lf 2023615) (lf 8264952087519248678956) (lf 2023615) (lf 2023615)) (node (lf 1576329145255452702) (lf 15973376110) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 115457138711701987074490430) (lf 1153002877057957908) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 125906229436579) (lf 8855139800492854706200) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472891) (lf 9372026976508780085344) (lf 139101174472891) (lf 139101174472891)) (node (lf 61029808365639) (lf 7305703361494888349704) (lf 61029808365639) (lf 61029808365639)) (node (lf 3326217) (lf 891806189405683744) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3211553) (lf 936857579513495584) (lf 1204359)) (node (lf 15503532199) (lf 8486258962213521129496) (lf 15503532199) (lf 15503532199)) (node (lf 9298023808194401632412) (lf 1112482575576023048) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9224444023324234498218) (lf 114358336749576) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1204243) (lf 3211609) (lf 9445669804630327558180) (lf 1204243)) (node (lf 59926403915789) (lf 9150666008041444212760) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964745) (lf 1071955127940530202) (lf 48933166964745) (lf 48933166964745)) (node (lf 1153054011731607728) (lf 6494019602851450667020) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 101165338640520) (lf 116558702215196) (lf 999895880608448560) (lf 101165338640520)) (node (lf 132504104607919) (lf 8264925063722461151272) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287332377) (lf 16577429564) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980598971) (lf 81369766297620) (lf 16980598971) (lf 16980598971))) (node (node (lf 14966579355) (lf 117660629778496) (lf 8781713142954398154832) (lf 14966579355)) (node (lf 16711688377) (lf 8265006131814288850990) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018385) (lf 76974940848136) (lf 53332690018385) (lf 53332690018385)) (node (lf 70927023743041) (lf 7674584209669826576410) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 11074117765) (lf 3309867) (lf 129749620555808) (lf 11074117765)) (node (lf 97318121808009) (lf 6862972505321892069400) (lf 97318121808009) (lf 97318121808009)) (node (lf 12819325087) (lf 1112519958971924488) (lf 12819325087) (lf 12819325087)) (node (lf 1135039063399416036) (lf 130851011411976) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 83418980732527781374738436) (lf 3178861) (lf 7674638261661448142890) (lf 83418980732527781374738436)) (node (lf 130304812916909) (lf 7379454319987958022172) (lf 130304812916909) (lf 130304812916909)) (node (lf 1513271053890756680) (lf 129754385448992) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2056371) (lf 846753701665669132) (lf 2056371) (lf 2056371))) (node (node (lf 837756402579759250) (lf 139648580960286) (lf 990895278289256508) (lf 837756402579759250)) (node (lf 1466515) (lf 8855301938875533361192) (lf 1466515) (lf 1466515)) (node (lf 14698569883) (lf 1112510068198965328) (lf 14698569883) (lf 14698569883)) (node (lf 114852675792889672658288700) (lf 8117333085738890510356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10625756967207516225560) (lf 138552827412566) (lf 122060555403356) (lf 10625756967207516225560)) (node (lf 9224227824150620029082) (lf 9372062984415078187066) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025212113) (lf 6936669400828223897608) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358772929) (lf 8707755000186771390490) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13355901063) (lf 3522871) (lf 1153051255569743904) (lf 13355901063)) (node (lf 102816082665643) (lf 8264979098121896673304) (lf 102816082665643) (lf 102816082665643)) (node (lf 141300197728433) (lf 98415686647820) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407411994799) (lf 693631310576697356) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117110136348821) (lf 3219847) (lf 8117504234619358806058) (lf 117110136348821)) (node (lf 11879702699) (lf 7084360458003596869660) (lf 11879702699) (lf 11879702699)) (node (lf 51133264076821) (lf 846775147645337642) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712114357) (lf 8781587004781436207116) (lf 16712114357) (lf 16712114357))) (node (node (lf 18143888187405) (lf 102266124582956) (lf 9445669823322025230406) (lf 18143888187405)) (node (lf 9002857884217955877012) (lf 8855446054063609479208) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1135030266232520916) (lf 14765416540) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139104664395965) (lf 8781541973183208931348) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 55528894308389) (lf 5829873772398985314328) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738221912093) (lf 9150548940839411433544) (lf 35738221912093) (lf 35738221912093)) (node (lf 1053968771944571042) (lf 1071931485487104008) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3195139) (lf 129752707727386) (lf 3195139) (lf 3195139)))) (node (node (node (lf 900812293645844612) (lf 3162439) (lf 103365099356196) (lf 900812293645844612)) (node (lf 26941055131661) (lf 8486457120597125791768) (lf 26941055131661) (lf 26941055131661)) (node (lf 1630279) (lf 990890334245060628) (lf 1630279) (lf 1630279)) (node (lf 62129722499121) (lf 999876089398689804) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14429708439) (lf 102264782405656) (lf 140748897910826) (lf 14429708439)) (node (lf 62125695688745) (lf 9298239962830412316700) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976533143) (lf 135801497911344) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872528070710259515448) (lf 130851279847436) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 103914386137229) (lf 116560312827956) (lf 999913472794493008) (lf 103914386137229)) (node (lf 9076653869361316282518) (lf 9150449846254446313516) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025195679) (lf 1112519965682810988) (lf 123710025195679) (lf 123710025195679)) (node (lf 140204578824415) (lf 122055723565076) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 125905424130181) (lf 6346391613663047041048) (lf 125905424130181) (lf 125905424130181)) (node (lf 103916399599773) (lf 9150621013826612281444) (lf 103916399599773) (lf 103916399599773)) (node (lf 131407143526567) (lf 8191147077034557440008) (lf 131407143526567) (lf 131407143526567)) (node (lf 3260685) (lf 999892582073188384) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1089541) (lf 3326241) (lf 1071965570347876384) (lf 1089541)) (node (lf 15503581351) (lf 6641602569237720039448) (lf 15503581351) (lf 15503581351)) (node (lf 4362592287) (lf 891811141637423112) (lf 4362592287) (lf 4362592287)) (node (lf 68727060930605) (lf 999873890375893000) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1812127763) (lf 3195229) (lf 8191345250811324891172) (lf 1812127763)) (node (lf 97318390292621) (lf 9372062965723380514840) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614601) (lf 135801094881312) (lf 114912455614601) (lf 114912455614601)) (node (lf 111830139851395718072385586) (lf 8117333081340843999244) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1270031589472165906) (lf 126454307012636) (lf 120958090969136) (lf 1270031589472165906)) (node (lf 132504104607913) (lf 7379508369780556333096) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526963769369) (lf 1112503470458011718) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846250171) (lf 1062930883167911956) (lf 16846250171) (lf 16846250171))) (node (node (lf 18144022470681) (lf 138551351017536) (lf 14764703832) (lf 18144022470681)) (node (lf 9150449853405299277976) (lf 9297996781644673400884) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332689952801) (lf 5682263782215928414216) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926889590849) (lf 7674611231267590848538) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1351813) (lf 3178801) (lf 14764703776) (lf 1351813)) (node (lf 828759099802173604) (lf 8264925054926368129048) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 17114325151) (lf 98415686189068) (lf 17114325151) (lf 17114325151)) (node (lf 1135039063399366828) (lf 5682263784414951669772) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 86321931657363) (lf 3441009) (lf 8707655929791062081578) (lf 86321931657363)) (node (lf 130303739076749) (lf 6862963500321660567580) (lf 130303739076749) (lf 130303739076749)) (node (lf 16107839688) (lf 806237802793877540) (lf 16107839688) (lf 16107839688)) (node (lf 9224480056518695862450) (lf 891789697939456012) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 981886983952621714) (lf 102265856147496) (lf 8707854098070271393852) (lf 981886983952621714)) (node (lf 93091568025198314593337380) (lf 7896107275837910876200) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725987057749) (lf 16577593424) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768189) (lf 792714904183635988) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 2886000675) (lf 136354475212896) (lf 140752253354076) (lf 2886000675)) (node (lf 35738222026805) (lf 8855446067257749012544) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564942032) (lf 84671522357256) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224686273) (lf 114359544709146) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9740061028098481635332) (lf 3522875) (lf 7305676355290286866468) (lf 9740061028098481635332)) (node (lf 102816082649251) (lf 7896071238244798824472) (lf 102816082649251) (lf 102816082649251)) (node (lf 1153027620231151800) (lf 12013633548) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1144046262788374702) (lf 693631314334793740) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7822230218758660702340) (lf 3441021) (lf 8781587021274110623786) (lf 7822230218758660702340)) (node (lf 16040468655) (lf 9297996768450533867548) (lf 16040468655) (lf 16040468655)) (node (lf 14295916693) (lf 1112503468578963498) (lf 14295916693) (lf 14295916693)) (node (lf 16443547861) (lf 9395961868) (lf 16443547861) (lf 16443547861))) (node (node (lf 51129505521677) (lf 123156845821996) (lf 8191345269503022563398) (lf 51129505521677)) (node (lf 1515687) (lf 9298194933431208296488) (lf 1515687) (lf 1515687)) (node (lf 1135030266232471708) (lf 1071977669606621276) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445872513900345000124) (lf 114359142055956) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274414891845003001860) (lf 6641530511643681980440) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 68723570810925) (lf 9150548947436481200212) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307497681061) (lf 7674584199774221926408) (lf 130307497681061) (lf 130307497681061)) (node (lf 3318163) (lf 765702099425329184) (lf 3318163) (lf 3318163)))) (node (node (node (lf 95118293049477) (lf 3293511) (lf 8117459195324550135844) (lf 95118293049477)) (node (lf 59926403964965) (lf 8265105198911463276568) (lf 59926403964965) (lf 59926403964965)) (node (lf 127008023060679) (lf 1062947928283119636) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192107217) (lf 1152998479010988044) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 18143619751945) (lf 117657945423896) (lf 103365904662576) (lf 18143619751945)) (node (lf 62126769446957) (lf 8264898036627138740254) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553853078) (lf 12013928496) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754200477940) (lf 693635708623208468) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 846763051944411276) (lf 126455917625396) (lf 8191345275000580702288) (lf 846763051944411276)) (node (lf 3825639449) (lf 7896161321232462676012) (lf 3825639449) (lf 3825639449)) (node (lf 140202699612375) (lf 5460866824533992112136) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099733975230) (lf 8781713109969049321492) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6641602578041397330052) (lf 8486213926217247342616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557138589) (lf 9372063014101892137072) (lf 106115557138589) (lf 106115557138589)) (node (lf 1108016365720846502) (lf 7305757404690416893960) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227925) (lf 1153014971685486624) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 155655) (lf 3162395) (lf 891816085010481184) (lf 155655)) (node (lf 8412526040113757855876) (lf 6862945483724127797272) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 103915996946589) (lf 806225706286743560) (lf 103915996946589) (lf 103915996946589)) (node (lf 16846266603) (lf 7674737322161552801800) (lf 16846266603) (lf 16846266603))) (node (node (lf 94568470126724) (lf 3293521) (lf 9445624768634053771300) (lf 94568470126724)) (node (lf 26941055082509) (lf 8855446045267516456984) (lf 26941055082509) (lf 26941055082509)) (node (lf 117661167575174) (lf 891811142845382682) (lf 117661167575174) (lf 117661167575174)) (node (lf 141303419347153) (lf 7674584201973245181964) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 84628054252200188107210772) (lf 138548666662936) (lf 8707755012281399296048) (lf 84628054252200188107210772)) (node (lf 11216124835161333678120) (lf 7379472340983537303592) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 53332287348809) (lf 891816092325429308) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056315) (lf 84672327663636) (lf 2056315) (lf 2056315))) (node (node (lf 990895282651824268) (lf 105565599039546) (lf 122059750096976) (lf 990895282651824268)) (node (lf 8120639513) (lf 8855446056262632734764) (lf 8120639513) (lf 8120639513)) (node (lf 1144037465621479582) (lf 6493884492663606050824) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70927023841393) (lf 84668301180954) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 13959299104) (lf 2483134469)) (node (lf 31338833158153) (lf 8264916047727113371672) (lf 31338833158153) (lf 31338833158153)) (node (lf 8523341871) (lf 990890333439754248) (lf 8523341871) (lf 8523341871)) (node (lf 139104127639781) (lf 8191345235418162102280) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14161207443) (lf 3244383) (lf 9445732855025110859812) (lf 14161207443)) (node (lf 103915460059277) (lf 7895918118056491204636) (lf 103915460059277) (lf 103915460059277)) (node (lf 761937) (lf 114361222430752) (lf 761937) (lf 761937)) (node (lf 2007219) (lf 7674638245168773726220) (lf 2007219) (lf 2007219))) (node (node (lf 120407194837147) (lf 92369580261406) (lf 130853695766576) (lf 120407194837147)) (node (lf 1080969475564863656) (lf 7379535391378320605224) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14967087323) (lf 1112518863621029958) (lf 14967087323) (lf 14967087323)) (node (lf 70926889492541) (lf 7305649324896429572116) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 53330676293663) (lf 131955623329876) (lf 1062971565098647640) (lf 53330676293663)) (node (lf 94905178124558541550665754) (lf 8855464075059188760628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010313297) (lf 7674512142180183867400) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926621089857) (lf 8117360110635189665818) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1122439) (lf 3391797) (lf 1062971565098647584) (lf 1122439)) (node (lf 1400875) (lf 8264952076524132401176) (lf 1400875) (lf 1400875)) (node (lf 70922862469153) (lf 1112485874379390988) (lf 70922862469153) (lf 70922862469153)) (node (lf 69826438291503) (lf 7305577262904345001996) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136283283) (lf 3375481) (lf 891806190613872682) (lf 117110136283283)) (node (lf 8707709976289488486540) (lf 8412490002516081475612) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 98417297260580) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 8781541968785162420236) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129505521691) (lf 123156577386536) (lf 140750105870396) (lf 51129505521691)) (node (lf 134702591025301) (lf 8265096200508301541416) (lf 134702591025301) (lf 134702591025301)) (node (lf 139103053766869) (lf 1153057308252569680) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719069) (lf 8117414150532183326740) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15235080355) (lf 138553901154406) (lf 8781713150650979549278) (lf 15235080355)) (node (lf 33539064504349) (lf 9150666030031676768320) (lf 33539064504349) (lf 33539064504349)) (node (lf 140752589652176) (lf 846751500763136008) (lf 140752589652176) (lf 140752589652176)) (node (lf 9482770506747171700960) (lf 10335485978) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 9740205152083657170948) (lf 3326269) (lf 8707628904894762926116) (lf 9740205152083657170948)) (node (lf 1053937981860438178) (lf 9298023787849274884120) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14295834757) (lf 1153057303689166860) (lf 14295834757) (lf 14295834757)) (node (lf 62129856946257) (lf 765688905285763084) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268893331) (lf 3539327) (lf 1153014971685863466) (lf 10268893331)) (node (lf 16040583343) (lf 8265105201110486532124) (lf 16040583343) (lf 16040583343)) (node (lf 1098999269653364884) (lf 1112518861741981738) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 974951) (lf 120955675049996) (lf 974951) (lf 974951))) (node (node (lf 51131384569869) (lf 139649520484396) (lf 122059079008326) (lf 51131384569869)) (node (lf 1466519) (lf 9372080988917983051816) (lf 1466519) (lf 1466519)) (node (lf 69825364418591) (lf 1112518865231642718) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023726687) (lf 9932832788) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 125905424130211) (lf 8264843990133075312664) (lf 125905424130211) (lf 125905424130211)) (node (lf 95509714830349899516968988) (lf 9372026971011221946454) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16443547813) (lf 765686709349597192) (lf 16443547813) (lf 16443547813)) (node (lf 3227913) (lf 1062939679260966944) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3293467) (lf 12616957984) (lf 1106053)) (node (lf 11342766243) (lf 7895963151853741735960) (lf 11342766243) (lf 11342766243)) (node (lf 7084401006900703232156) (lf 135798813097992) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16040943787) (lf 936823495189987336) (lf 16040943787) (lf 16040943787))) (node (node (lf 1425542) (lf 3473751) (lf 114360215797796) (lf 1425542)) (node (lf 59926672416781) (lf 9150611964845915668504) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 135800021516314) (lf 1646665) (lf 1646665)) (node (lf 1153054011731837136) (lf 90169349013516) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 84122707067016) (lf 98966515908636) (lf 114361021104176) (lf 84122707067016)) (node (lf 132503030849709) (lf 8855211866882985787432) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106505241) (lf 1112510066856788028) (lf 48934106505241) (lf 48934106505241)) (node (lf 17114833147) (lf 846758097832902676) (lf 17114833147) (lf 17114833147))) (node (node (lf 52229017165851) (lf 138550948364346) (lf 129756331606096) (lf 52229017165851)) (node (lf 16711622837) (lf 9298276000423524368428) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051153) (lf 630578720528236552) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023808609) (lf 1153006175592382490) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11074084997) (lf 3195179) (lf 120952453791776) (lf 11074084997)) (node (lf 92919941079177) (lf 9297933715856727310360) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575583) (lf 16577003528) (lf 12953575583) (lf 12953575583)) (node (lf 132507057823917) (lf 8707863076682223829000) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 29139004497941) (lf 3514795) (lf 9445795905419894161444) (lf 29139004497941)) (node (lf 97318390243469) (lf 6420223628153316507676) (lf 97318390243469) (lf 97318390243469)) (node (lf 761869) (lf 122057803939872) (lf 761869) (lf 761869)) (node (lf 2023603) (lf 96766418878476) (lf 2023603) (lf 2023603))) (node (node (lf 120407194820755) (lf 123155906297886) (lf 108864268189756) (lf 120407194820755)) (node (lf 1482931) (lf 7822284270745919422504) (lf 1482931) (lf 1482931)) (node (lf 14967070931) (lf 114361222496336) (lf 14967070931) (lf 14967070931)) (node (lf 68726792364093) (lf 90169885884436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10625612834976808796184) (lf 126458199326806) (lf 17180917848) (lf 10625612834976808796184)) (node (lf 138001260044443) (lf 9298023806540972556346) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332287299617) (lf 9445399573259522048008) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304358969585) (lf 103364428267546) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1237127) (lf 3359031) (lf 15972810784) (lf 1237127)) (node (lf 1342104577746755618) (lf 9297969744653746339864) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 141300197744817) (lf 1112497969007476748) (lf 141300197744817) (lf 141300197744817)) (node (lf 140203907735783) (lf 81373255860236) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516071190661) (lf 3473785) (lf 8707755008982864412714) (lf 99516071190661)) (node (lf 61026184060971) (lf 7084333436405832597532) (lf 61026184060971) (lf 61026184060971)) (node (lf 981902380739747986) (lf 16577232932) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16980582645) (lf 8191291194421656813580) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537051025421) (lf 138549740404776) (lf 8191291226307494019142) (lf 33537051025421)) (node (lf 9002857885867424759972) (lf 8855401018067335692328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890928797) (lf 135805524607064) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224522429) (lf 8117459186528457113620) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 29140078338083) (lf 138555109113976) (lf 140753461313646) (lf 29140078338083)) (node (lf 35738221977645) (lf 9372062987713613070400) (lf 35738221977645) (lf 35738221977645)) (node (lf 15772475619) (lf 999873890375434248) (lf 15772475619) (lf 15772475619)) (node (lf 9482770504547611443392) (lf 9445723842328297963546) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 110512261243017) (lf 3440961) (lf 96768029491236) (lf 110512261243017)) (node (lf 1417261) (lf 9150485864056349065240) (lf 1417261) (lf 1417261)) (node (lf 15302459524) (lf 891811142442729492) (lf 15302459524) (lf 15302459524)) (node (lf 62129856716849) (lf 936825693675978764) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671546515) (lf 94568200896536) (lf 122057199960106) (lf 10671546515)) (node (lf 35737416622125) (lf 9371954881531346681884) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976631495) (lf 1112497971423395888) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023655) (lf 8707863078881247084556) (lf 2023655) (lf 2023655))) (node (node (lf 103914386186381) (lf 138550143057966) (lf 140750776959046) (lf 103914386186381)) (node (lf 1368215) (lf 9297969755648862617644) (lf 1368215) (lf 1368215)) (node (lf 12913288357932668993566) (lf 17181335680) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 141304358985967) (lf 120956211920916) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 99517413531813) (lf 9150287705672744402968) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916399665325) (lf 9298276029010826690656) (lf 103916399665325) (lf 103916399665325)) (node (lf 61029808136231) (lf 7674638242969750470664) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178765) (lf 936842186350477344) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335431) (lf 3244321) (lf 990900775847247904) (lf 1335431)) (node (lf 11745419427) (lf 8855193843688383250456) (lf 11745419427) (lf 11745419427)) (node (lf 9298010295745849426076) (lf 806241099449761800) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1941613) (lf 8707800026287440527368) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 3227993) (lf 990882084149723172) (lf 1543675923)) (node (lf 59927477723149) (lf 9298239960631389061144) (lf 59927477723149) (lf 59927477723149)) (node (lf 48933703852041) (lf 1112519960179884058) (lf 48933703852041) (lf 48933703852041)) (node (lf 1153054011597390000) (lf 6936741460621285212172) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 101165338624136) (lf 117658213859356) (lf 11811881008) (lf 101165338624136)) (node (lf 106114751766697) (lf 9297942731852075089960) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526426865689) (lf 1062952878165819452) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114816747) (lf 990873288056242196) (lf 17114816747) (lf 17114816747))) (node (node (lf 14966579351) (lf 123158187999296) (lf 9445795929609149972560) (lf 14966579351)) (node (lf 12416524441) (lf 7084387492795500675124) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329689) (lf 8707493781512778776584) (lf 70925010329689) (lf 70925010329689)) (node (lf 70927023611969) (lf 8117306067439661121562) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1155205) (lf 3326251) (lf 130849266401312) (lf 1155205)) (node (lf 101716168319113) (lf 7084333434206809341976) (lf 101716168319113) (lf 101716168319113)) (node (lf 17114325179) (lf 1153057303420731400) (lf 17114325179) (lf 17114325179)) (node (lf 1080994218402152620) (lf 140746616209416) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 83418980840616371656237074) (lf 3342701) (lf 792726998811541546) (lf 83418980840616371656237074)) (node (lf 130304007577741) (lf 8264898035527627112476) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353737) (lf 135805524607008) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859795) (lf 8117414146134136815628) (lf 1859795) (lf 1859795))) (node (node (lf 981871590655615122) (lf 94569274638376) (lf 12617187388) (lf 981871590655615122)) (node (lf 1482805) (lf 9150449844055423057960) (lf 1482805) (lf 1482805)) (node (lf 16846119067) (lf 999913478498795600) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672121417788) (lf 93468420816916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10625756967207516209176) (lf 139652339056726) (lf 9445732885811436437596) (lf 10625756967207516209176)) (node (lf 9224218816401005428890) (lf 8265042170506912530496) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345490653) (lf 7674539163777948139528) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224751857) (lf 936833390794637338) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 1153052355081388064) (lf 13356032135)) (node (lf 129204361732267) (lf 8855274908481676066840) (lf 129204361732267) (lf 129204361732267)) (node (lf 141300197695665) (lf 990890333708189708) (lf 141300197695665) (lf 141300197695665)) (node (lf 140203773485231) (lf 6936669403027247153164) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6641530511650192507012) (lf 3375485) (lf 8191291210914331230250) (lf 6641530511650192507012)) (node (lf 11879702695) (lf 9297969746852769595420) (lf 11879702695) (lf 11879702695)) (node (lf 12544308436063486623764) (lf 891811143919124522) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549861) (lf 9445669791436188024844) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537319477269) (lf 105564659515436) (lf 990900775847395398) (lf 33537319477269)) (node (lf 93696104730989123072213014) (lf 9150593959243499175976) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008927827197329564) (lf 16577691740) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139104127525053) (lf 936830092259754004) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88253503491431971867082756) (lf 6198808653873847435288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723839311917) (lf 9371909869724328706120) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 1152996279987732488) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 140747824168986) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7379454317793297612932) (lf 3211591) (lf 8707709969688055742500) (lf 7379454317793297612932)) (node (lf 59926672416811) (lf 9150539907251877609496) (lf 59926672416811) (lf 59926672416811)) (node (lf 1468229559387750471) (lf 1112510064172433428) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 70926083956785) (lf 9395503116) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 14429642887) (lf 105563317338136) (lf 8781713122063677227050) (lf 14429642887)) (node (lf 62126769446959) (lf 9298275991627431346204) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553951430) (lf 990890336124108848) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445950812216) (lf 140746884644876) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506572181645) (lf 117659824472116) (lf 13959364688) (lf 121506572181645)) (node (lf 1515577) (lf 9298023798844391161900) (lf 1515577) (lf 1515577)) (node (lf 140202833862871) (lf 1153051258992459884) (lf 140202833862871) (lf 140202833862871)) (node (lf 140203773386943) (lf 8707863083279293595668) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 99517413499013) (lf 6862900447727854010392) (lf 99517413499013) (lf 99517413499013)) (node (lf 139100906021037) (lf 9150666049822886068324) (lf 139100906021037) (lf 139100906021037)) (node (lf 127008828350631) (lf 96766150443016) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293453) (lf 11408850976) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 872488965) (lf 3178789) (lf 1153030364848504864) (lf 872488965)) (node (lf 15503515783) (lf 7084324427007554584600) (lf 15503515783) (lf 15503515783)) (node (lf 8523358271) (lf 936847137911209992) (lf 8523358271) (lf 8523358271)) (node (lf 13429788193594314358828) (lf 9127526408) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5570256915) (lf 3244381) (lf 120957285662756) (lf 5570256915)) (node (lf 130304007577771) (lf 9372080980121890029592) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027399305) (lf 98418102239264) (lf 14027399305) (lf 14027399305)) (node (lf 2023669) (lf 93467883945996) (lf 2023669) (lf 2023669))) (node (node (lf 1270046982769180699) (lf 131951865233436) (lf 8707854091473201627184) (lf 1270046982769180699)) (node (lf 8855301943827497320616) (lf 8264952085320225423400) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 66526426767385) (lf 990900781685899334) (lf 66526426767385) (lf 66526426767385)) (node (lf 16846119099) (lf 1071938082556870676) (lf 16846119099) (lf 16846119099))) (node (node (lf 35736342749213) (lf 139650862661696) (lf 1062970465587003480) (lf 35736342749213)) (node (lf 1531963) (lf 8265006135112823734324) (lf 1531963) (lf 1531963)) (node (lf 70925010329633) (lf 666607513789169672) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889525345) (lf 93468823470106) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1105927) (lf 3211569) (lf 1062970465587003424) (lf 1105927)) (node (lf 792726454291169416) (lf 9150368770466037219352) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1581121) (lf 135799081533452) (lf 1581121) (lf 1581121)) (node (lf 1957999) (lf 666609712812425228) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 3457393) (lf 7305757423382114566186) (lf 99516071190675)) (node (lf 130304812884109) (lf 7084324429206577840156) (lf 130304812884109) (lf 130304812884109)) (node (lf 16107962577) (lf 806241101328810020) (lf 16107962577) (lf 16107962577)) (node (lf 8389599349) (lf 8117459182130410602508) (lf 8389599349) (lf 8389599349))) (node (node (lf 1286173) (lf 105564391079976) (lf 8781641074365243818044) (lf 1286173)) (node (lf 93091568025198314593337364) (lf 8265042157312772997160) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12839492374438441811996) (lf 1062963873282097232) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067180253) (lf 96766955749396) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11208532131) (lf 138553498501216) (lf 8781713149551467921500) (lf 11208532131)) (node (lf 35738222026797) (lf 9150593972437638709312) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709958095056) (lf 8707556831907562078216) (lf 123709958095056) (lf 123709958095056)) (node (lf 141304224555201) (lf 8707800036183045177370) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 9740205143286557491204) (lf 3178813) (lf 7674611236765148987428) (lf 9740205143286557491204)) (node (lf 129204361715875) (lf 8265006119719660945432) (lf 129204361715875) (lf 129204361715875)) (node (lf 1153027620231151792) (lf 16577036300) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1144046262788341934) (lf 8117261023746805940236) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7822230220957683957892) (lf 3539325) (lf 9445669807928862441514) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 8265006121918684200988) (lf 11745452199) (lf 11745452199)) (node (lf 16443482325) (lf 990890335721455658) (lf 16443482325) (lf 16443482325)) (node (lf 16443547829) (lf 1062926485121859596) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384602653) (lf 125355869110316) (lf 120959567364166) (lf 51131384602653)) (node (lf 1515671) (lf 9150666016837537234984) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 1153057309057876060) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 8707800032884510294036) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88255274414894044026257412) (lf 6862891440528599253016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723570810909) (lf 8855446078252865290324) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369789605) (lf 738665111585325064) (lf 15369789605) (lf 15369789605)) (node (lf 3547567) (lf 846766893925957664) (lf 3547567) (lf 3547567)))) (node (node (node (lf 94568470126724) (lf 3342663) (lf 8191246171619522560036) (lf 94568470126724)) (node (lf 33538124898317) (lf 8855401009271242670104) (lf 33538124898317) (lf 33538124898317)) (node (lf 118210990497927) (lf 1112518860265586708) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507192107185) (lf 6272631652368769122316) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 48930482233365) (lf 123155503644696) (lf 8707709976285125509168) (lf 48930482233365)) (node (lf 62126769446953) (lf 9371702681051725103134) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798001593970114710) (lf 16577331248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284664) (lf 6936669407425293664276) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 990878240020267148) (lf 131953475846196) (lf 120960238452816) (lf 990878240020267148)) (node (lf 8120639541) (lf 8265096202707324796972) (lf 8120639541) (lf 8120639541)) (node (lf 122610245099679) (lf 5682227753418909384712) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881518900173848766) (lf 9445795896623801139220) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8412526040113757855906) (lf 8855148807692109463576) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139101174472885) (lf 9372081028500401651824) (lf 139101174472885) (lf 139101174472885)) (node (lf 1108012517094375590) (lf 846751502642413576) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3277077) (lf 936845484885409824) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p37545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x195c2525333828a055c78047e78fce018a998c8b90fd10e5e0748396a65f040c000532d8b32040c0d847fb89d214823f3c7e500cf23543fd4065918a1f9c000c06700020192995c36b08b14ca618493278fce2314420531fa63e1552992c4df09b24c02991c43d0ef94c860749232a63f137c98ec4d926054c6e3e687c7072a116298cc5830de203d427d47fd918a1ff298bca430792294a98ac1c104054c4e30884a4a623184c30886bca61f27b49198ae0a61b06bc985c80711a6204a984c047011d4c1e023802b00e94c16444881d90d22072981c4a52603183430586bca5ff11040d952fd84da005c04952fb84060d141ba52f9813202ca97bc1c904d94bd63bb8586a5e71a8c3588760a54b19342524b2d8e2a0eca430c8d510c12c8e59683bd164520b603192a510594bc61c98458a5df042c1ba52ed854648ba975c5b9097d218e45c8862a5d3005c04752e791722062972c82d11a620f244ec8d511394b8e30784a4a5c3149c2c352df8a4e16dc2c3525585c6183c92a52dd8db21d6a96dc0a30ec54b66023808ca5af183c13652d5814614cc09b52d39086221a968c6f10dda1622967c6f10dda160a966c3650d7217f2965c01f00c1203645c880ca5931a0c32e52c7838209b2962c04d09361222961c2a12583070410052bf866a0ccc00d45a1a57e16842d7903aa57f466c2d49030a36f1f4432987ca908722ac421518da57e46342ca85a1236d463695f91850b1a463295fc5970b5a168c8be52bd8022021a95dc03b09c211b295cc60909490e5e03a8073072e044295bc03108dd4ad61cb8114a567128c2c2464b8c961292958c0f109f1213e3768437109d1df6376877ca55f028c00d52ad8732090a955c7090dca1e1c322876887630cc41d852a98d0212fa953c4dd0d794a9646987e2876310d41d852a38fe60184950c8c50fcd214e37588528e0b1bac382529f872201c294eceaf09624492380c6eb0e014a6e935833e91c710c43d98460874f0cac1d348e191c6238294cc36b08c120d6455883504994a5e8f087eea52b130c27d487190e221cc46f52938da211ca948c0b1067d215e47188569b6305446d8464f8dda193c122528f86d60432946c847067d1bfe37586fea51709ec84852898cee19cc3369194a50f10ec32d527b8dae49ea426c1651cbd1f7e3ef884c867f0ca419f52858dda1c3c3bc488b91b6222a936c6ef24d949fe1c286e324fd20ae460882aa50718c43af48cb919a232a940d06f20ea0a2c7474355865e0d5293fc22b0df220ac46088cea4fb0cbc1c48350a4f718b43ad40af815e3c3a93cc3850dc60ca436281d10df20cf4423c847119149de0a68e54a4eb1fc446a88149dff3bfc0a88f46a4e71b6c3ae52719f963b9c0a1903ca4df1bac36a838f0dfd20164238804a4db17242ff526b90da211e46d8846909f1c6c3be47e18fc2213c1ab4829919a20a2934c21d0ca2180245fc8c1117d3bf60ae8efca4cf1ad41ba52658dbe0d4a931c15102863c5a1a7c32f069d0d4e1978352a4c3497c85e82951d29497e13d827d1d6142c614b90b0a4bb1c2c1d2c32b0749496e8388e8120b30a0c82c52598e1e1dea92bc60924ab07041335253945a144c5114221837e08823ffc8b90ffd1d8e2968136869b0cbc1a6475f8ec61a843af525195662c6c1e38b24a49f0cc438a83b6a49b1bc407684c309f1492e37586d114ed492636b8761248f1ac42f4524586620ec2920c6eb2481487e36c8760966f1bac90f4b2f8dde08642e885fc88c72cdc5988503165d045e35086b309cd043e08b835f021d117e231835b08bd490e59d8b330f1e2cda920c3990da61c0a91fcbc317da1e9c5f8523d86b60da41204bfb978e2fec3c58bfca47700dc0405239872e090a91bc0cd246b00cc040523387260452227c457089e0dd2918c2bd245f00d4041522d8722090c1b4845aa45700cc0bb808090a70e543824839806e11ba169c2d306ae20e44668852a44f1bac9135229806e020a913c3990e09488e911836b0efd20ee210842714b11db637284270eda0b4c47288c1107548960768114a4471bb427c86b30ef1091610a8600847f08fc1ae824494ef0e643814a7394e629dc5408501151148861cd8704a43f0e6c3814b4ba43e2d445ab85011695487e90f8b4d0a062d1a90fc5090a262d12539ca7114fa140c5394a718a12144c538521d953a2a142818a7aa43708742e485fca4331b4437e52178fe2235441f5215811a023c03a807301ea10e41cb91dea427234c416521187121172907c2af010548362588ee2a413180c9048013039617fc2f2865908e618d438c86d92417131435e52098432085c32d52078dae1af2902c4af23451f763ee8834a407180c25252018d1612fa413c8ab104d47fe29786bca3fb19f43018636905f235441751fb8a6612928fcc04500c147de167824a8e031b3c38051f5802647ce1558082a3e301d403991ef872e08f2461c8db118521d64698874a3db208446a87e4a3d70d5c42288e3109d47a611a8074a3cf03f40d851e5905a234c3f751e38cfa12f2064c43d0e1e03228f0c8d3100d208e462882281931bb42bd87ad0ef902f605e80c90035477e377821506e9477621b871b076907d60f381f50035476e1c98110a3b308542fe51d781da13e28eac0550919474e1bc83bd089107c60f181f10035) (ReplayFast.packedGroup 6 0x520e0cb819906e94e3621c938ca3d300bc02391e8a903132c27d547f803607b406f547d8a8e1292a3dc16d014604ea9cdc357008a13ac9cd5479827651de38e83b2a8eb149c2aa44f189e2133aa39c0a528e313bc267546f8a4e1292a36c475094151ae0f6801aa8d30d6c0cd5467831e0472a32cb2f0919518e027805106e9518601e85370a6a498c239537d83264df2a2fc0a323a651762ad813b032621a2a2dc2b103fd516621b871b0765515e98581b0a8ab005c10154538ee2171aa28c05706e9513e08788e8a89b026405a544b8ea2138c2ad54498c0647eaa23c1c90ba95116087944381fa23a2a20c5e527a150fe2f28b2ca87b126c01d84e101b2037c074838d022950ee07e805ea87308441745437806e021aa1ac2670026021aa19c7dd0fb54fb60dd93eca8630af401a8086a85f0adc042542d8ffe1fd2a15c4d9283150a625294278c0e509630286bca847035c06c86e1069d508636f8354a83f21e444f541d8a5a1292a0dc4eb08f150669bd86bd282f181c252541585c609b2a09c6370c761d2c34a54118d6e13e2a07c0a5099d503600c8200a71317949b540e1a7120d4206dc0e10022036aa05c609053e099aa04c5db0bc211949bd855b280f189c2525405a6f64ae2a01c5350d7950061719256a7ff18d49ebc75127ad4ff60a493a6a7f7179401e938aa7a3180c15893d0a7f31f7440053f7914a15aa9fac2e3011d4fce3a58634a7e3126c2f292b6a3cb009c0dd807b23ca47da9f7c2ab24514fb63ee824aa7d70e2c1a853e987161b841a853e7856e48a29f2c2c127c700f42f28472a7c310dc38d8780a79b198c9e653df8b9217f29eec05327b70b5404753d9847e24da9ebd37b09494f5626184f8a7a7180c9e8c67f0c6d4f3e1379228a79b175c31b53cb85aa495a9e4c1c104d54f1e2199348a78b15ac9e1c8a910f54f0609585350a6e09ac0e486bca77f178431d86d908e54ef606a8350a7771b643ae53b98a4e4ae29dbc8750fc54ed631d855308e54ece01980dea763131c05553af8ee2160a9d6c099029a04721dac71f07694eae1ba93a981de03cc00d53a7813204729d2c1bb04954e8e36e85e8a743013400d539f8bae076a9cec0d90dbe07e41c6834ea7371f8c43a84788097012c03853998f021f22436c44b10b32164436539780a60b340495395837e006a473c85d11cd4d3601d8472a4c7177c2f386bca4bf1b442e485e8a44702640905215805e08d403851d3814604da596c03b09c211ca538c2dd011d236e16e809091b3014c04948d5846208e41ba48d380a60232462c04724292306354934c917309c492f48b18292498a457c6ed24451ba628e8a708be31b9c2f844ed8dd213b237bc6e30ded1bd637186f48df31b8c37c476b8dca1daa3b4c6e50ed10cf6194833c90e7106c8e9486986622cb242ec87310b9219e4348866906f21a441b481190d22042401c86910051f5646a87d490432354410488d915e2232455c8c11161228e46d88d890b3236c42c48659156219244cc8b911311f5e46287d6912f231444b4879918a21e23e9c8d30fa51f6646988a2801b1f6400647d58faa00323edc7db00191f5e3eb800c8fa71f4c00652ab8f82214a213c42725554ac626592b0a4b31bb492c52698dde49a2910c6eb24414866375921894ef1bac53b521b8dde486a122c6ef04891de6376877887730cc41dc43b786620eda3c0c6ed0f011dee376877a87670cc41d947038dd61c0a37ec6eb0df91dfe376877e81570cd40554351865e0d422ffc6ef0bfd17ee37785faa3b31bbc8ec45fd8dde17f2300c6ef0c01072e19981caa3af1bc48eb44f78de213da27fc6f109fd13e637884f889fb1bc427e52cd8d5e4b3292bc2a524ad22a645c88a8a72700f426f93918bce11ca9bdc52b26f54e3e0e0801aa71b0b5c1ba538b894211ba324c7670c914e2601c8200809701240258374a70f0084080805ea70b00ac04047ed90d21fb29b6c6d70eb5230e2dd84be90a30114965469d820616940db4357808a4db2103c3570d3a230c42841ff840e004c0ff538380a20b9404753818dae1d829bfc4c50a714df60c88374a6f714a435e5339a6f6056c99c537b9cde053c7c253798fba203a42ac35710e621529a0c3a11311202646a8808a6630b8c9a04819a66220629bbc2a324a94dd69ba815302be3e129bad023028a3ee29b9c39108b14bde30892f6a6cf14cc0ca93669f073e0c7358e57028e3ada7c1cf83028605747d64f83a01605447c153718fca1fc646a87f0a6df07cc11f536d8206125402f536b807a11ba8eec33123b94da62938556a6cf04dc9b2c01501194d8e38c877c96cb2d945ac878f16cd4d861708374a6bf011c0168070a6bb1dcc173865ca6b70e4c995810ca6b311049a843b5866210d41da5357885e11641af819aa6ab040c02f4e559caa056c0a2815f1cbd39569aa816702a639529aace73029e3e229a9c72913394d461d08986a69f16e4954534d8d6218342ff8660a697267c4cb878f13354a563789294a54b4a94048534986620ed29a3c3a11ff113ee37884faa68b1c9c3979042900f201c05a88d30ff1233630986bc91672334459534389861af2963c2cb058e0b8c30792c6a683183c32e533f806605a405180dea67b3f0c1d090dea677005c10052fd85c6183c97e5339828a396a99bc091266b)) (q (ReplayFast.packedGroup 6 0x3f6c1db9350a42b4b2c3aa87510e8e452436d86d90dae1c84ad195ad2b623dfc01295a900f615443fb88652b6638ec82a921507ce0cec857802f28aa01c290ac441225a56d419d90af005e515490a55b591e606b44bc55b38e8e1d4482a87470ea21b6c3aa91492b623dfc07e88f306764e4c85755b18dae2cb2ad6c26f052207fc85752cb8eaa1d1c36b86d90ea24524ad692cb1c7556be1df8972a597088c96555ad8db21b5cad5c03108e556a6474890f01622452ad1c13f02c2036c7bf52cbab262cb423995a308d642bc7bf801d006e1fdc3f9848f06763bec41392a125960a4400481d6ab4f055c0a28f7f267e3f6aad2c90f016605c404c8fdaab47564c5968473215e3dfc00e80371df60584ad0c29100f5567e0bc80daab3b145c36186f6ab37153436c8758ab3315ec21e877e81a305ec04340c181a2030400d406f80de1282acbd2632b2556564bf8999077a2632ac9c03d08e556461ea83db07962e5a5b4cb6907822aec1de8abe87832da41e083c716d5561e14b9586ab1f0ac4a994b7196e243cc14b90c096e30a0c13f914296d32af45b483d116e15636635833b197d3a8e13f828b216242f274ad0b11d460a0474a558b94d63ac2ab2d5651d49416e14a828320b5562613c8ea0ab0f09fc148906696e7561c5bb8b6f077a2dcaac3d58716e20f245b5558787860f4c5b450b1850642c2ac2c4b11ad52a260698a88ab074774330558181d6039c00d557f8ca212229d9c32f066a4ecaabec4a9186155ee33d9532aaf31fc403d4bd9804a2f62834c0f100353a0619981c926f52f8e2f9848c97b34ff40a4880d0fea01ea5eac4a91d4d2f4e25186ef0dda1982544c6e106a52a067408ea294df0a5c14a906894d729ac87f829120e129ae145828720ed147e1428e908a3725744ad850912c51466077801a8a1f10e421a92d68a1b1434287851914da142453745198a22142c5ec450f8a1a2f4c535851d17a91436286850f14fa1464540450f8a3e146c5f1450d8a0e14342878a88aaef0d643814ac98952461a563cac9158e18645665575851e0a241468e82aae728bc5158619145155c6251956f8cf618d2a64c6c529911f7e3ef88deaadb232c45e556b894655a637786ed0cb13a061498e8097c301542444bdd8072035a5edc4a918f929ce24884931c3d1ba653986e917b6142c2828be097b72f7428a8be28dd3145c374851117b553be01c80db01b20cbca775567896245e2ab2cead09d63aa2964c77125910c062208300aac7128c098826caac303cc0748072a3df01cc03a821123dd557e01594b8aa4b04eca928136aabb05ec1598084906b20d440754a78062529aaadc03708d95566304826aaaaf0d0c06b5555827600641355553808a11e2aa8c2232595553e051954d875604eaaa5c77f0ef20d6c35086feaa931944aa3c21d0bf949fe23e929506de17fa02dc05b0a3e49faaa2c53302711c4e00d92bf042e0dd2388c7110e261292aa1c00f002e0812aa0c2cf04991f363e787cd0d9e29daa9fc70d074d54f62159348aa770ff422e553980a6023aa9bc6db0e2a4d24927835b0866495c1a755358c961dea083c0e30a2e02c408355338c0618e2387c70f0ef954c614e9228aa5f19fc32d552d8ee2197aa95c71504d554a621e8780a41f00d49075527a566160c21e877a9093180c31a482b83aa0cf4114882b10915176a2e8136aa4b10d443455238a4e1612a90c4a30c6d547e2518556aa3b013c22753af8b6e4ebaa8dc03302ee021aa1dc0212875546627292a6aa2f137c26c852728515456299951382d2474aa88d2a106ad543e296813aa84b18f431b87112849543635b8614aa170b3404855098aaa541e30386052a0b137ca81c4d90d7954060dd87d4a9ff3ad40808e448fdb1fb444454fd8e961552a2dc5e528b553ee0dd81daa9f3172424454f78b6e1562a7ac13f010151e6a3c84a4a9e7180c32e52d5832a4b529cec037273950563079414a9e304fc91d422f846e08bc0f894ef81420dd2a76d499061603a49af54eb894220e2a74c3b30e3a1292a73c71526914e6e24a939aa9cb4e34a71c1970119538600b8266a9bf14c430984a4a9bb089450154db8a6214bca5454d98b9a535e10b81caa9ab14c4252539d81464cfc9ce8086a9a74b6421c9308a9a3066496c54cf8c1e47ea462c04d11895336005824aa99705c404054c986fe1bd2a61d4c30169531e3b389f2a98b15642ab86d90e221af2a61c00700bd530638e825b291952fe04c9466a97b1c6c21b877aa977065496c48a391461ccaa5cc2b7010552de44c887aa96b174c0e554b3903206c2a58c4a5295f14dc29a94a8a95b060491d5477806e51dca55c29d010551de0ca8533011a0244252801505b251dc09e54a98bb6178435e54a7809a126c462c487118a1222a52c23f11d94fde2cc84eb10124fda1cbc39700e5528e250846ca94305c491d549f89364aeaa4cc047271a2354a4c549d805a138459680d901be1b7c085834e970713ac5c1549b86ea5266085935ea92f03d427e54958dae17a23fdc7fb0919524e051801b037e0dd40c982d9011552460a1818f0ad62294453880910f204740038478a71b02349c6808ea91f133c35e48a1871a0d42401c8031141523621983b2a9170b941738374a913136ca13548783820a941005485808e48529b0c2df26c1) (q (ReplayFast.packedGroup 6 0xb4af6476b884a1daaae8c2a12ba154de1f99536aa7f1094a9f4f8787fa3e1aaf2c6092bc9511e308944695130e3454456cf81da4a52958c6f125615b364e8899f0f3a274a070c0e103fd5b2e1c48460ad931d5cb5b42638e3a098c30a56c7847e0e72b62c32d06560482943d2870cb157c601c95f0ad871ff440b400d8ffe003296dc16d25b55b069fc80b2ad7f126c95b56bd893e4adab5dc52b29515ae624995ccad6f14b40b9855aad6b18241d48268ad670afc04156b18b3213ac2b556af8b6a12fab56d2d926125aae21c82e8ad5316bcb53c0ff0361216e465885aad4b0aac04340bf817e006ab51c54309495a863048636a6274c4c35e569f82e214b4040808500221d8c09d84a50326096ca3c5513aa3605dc01980a30a5a544c99f813b01b2156c36d843510d20e34151834ea97f0504a5f569d857a18eab4dc16925a95a663078268a89b0504a265697acf60c3ca9c569591fe14444d656938da61bf2b48c23f12955a3e02e800903b55a3626c854126055a2e34284bcad13196c32f843d0c1a5a1e2bd877ca71700ec9c556858eca1962b41c0fd2d03043c476567f8e221d72b3ec60904cd59ee24c84bcacf31a2c25e56778a821292b3ac031093611b2b39c49909710ed609883b4ace300cc043566f898613dab36c04714e159a6143807a87ef0fdc12a9395886621a2423d669108e53227c1c05727291cd63858734867f1b2c19f4e559caa3e0a450c6e101a62282acec6c110af0e1437a4387870e5672422c85710891f6e41387daacd71afc37a48718d8e0cfa225c3830d7e0f0c385844b10e21cca29ec53d226959a6362833caccf1b6c1a7566584f63fe2b31c27d1cf159861418fdcacbf0a54141905e8def1b1437b565d8d9e1bf21d3c70b074d596e209965988660ee2b2bc49f271159562f28204aca712b476c424da4260932b28c27b0506426a3b5c70d0ed5563e33f958eac9f19f425c564d8bca18dab23c6d52c8d592e217845cac930e3c1a85647871e1c0a93ec38f0daa0d3a7e2c4090ab53e1e37080d524f93c5678a8f8702a240ba78ac14302ba3f12781cf030286052478a4f039e0605547c356458d12590e3a68638ac83075c8f6805cac7f1d5c31c563d8b5e19bc25a563b887201cc03a9561072e042c1088374ac73100422f563782f65872b1ac171010d58c60dd91f6aa9b14b4aa647558eaa1af2b17c5272c61553e29681732c5d010e0b5954e80830104021563380a6006ab18c5b50b0d58be1d58138ac5b06ec127562b82d248d2b14c2852bbd587601a961cac4f4c04a375625887e1042b11c0350572020ab10c035010157661d095f700165762b0fc193014651e2b0ec2b9010d586e1c88460ac3305648f355fb888657eab0bc18901214e9e0a093a6ac2b0e341a6561382ea021ab08c1cb0035583e1d0824e90c30264033880910c202ccb06c11b03460f8ab05c4eb1359582616e953880ff003c03f533b801e4ceab03c017165e1222b02c38d03fd17ee2fd86010d624bdc98983690a664d2245dc8371175580e2e485faac03099400c813aabff003c04155fd8056020aafdc72907c957e640787dd049d57de1d08153024157d60b89384abe70e2c1a655f1869207f2af7c16b25a957b6050810901b957ae15d86092ba157a62f185dd0d7911c6018847088470cac2118854abcf0eac13455e5854a4f22af1c083001e023a1a5c20103fe070c1a586bcabc30afc04255df88820c229e2c495008a13ac9e28478abbb051c08e55db82b601eaaecd1e12426047c124950b8312542aaebc6210c522c3aaeac047072e4b62ae9c49908d557460e083ab04d5573e25186230ab55736022847aab9716d425d55c9888e16c40db55c78bb617849bd8554ab8b1c5ca9a55c383820992ae0c49908d956fe05484ceab7b16e434384b8ab771b6427355b98b5e125c081897b096956de08188eeab6b1d3431e545188a208cc19352cb8a4e16dca7e46f786fe1bda02ac05528a14a3e965928eab67065409e55ad801e024aad4c03708e5010e02187e0ab4f006400980dcab4b070410253518b62165c82352cb888a110c802528fa022111c87f47ed8fda12d28a4c677096944b607e8efb867627724bdc7ed000125d60298486922f0e4c22e491586d60d6c08a41d3808a506a035c06b0aa225d496587550ea21d1c8a486db0db21b5c36786a10d4a074c77d84ab232e16d482a91b323ae056c49089150a06245a0e9c55120aa4524ad393511236243c48581d5215d01ae4ba80fb25961d543a8874722921b6c36c86d70d4201ac71d90552b523bec91595a726a23dfc94790af00420cec487893b12f625ccad2897902e2074c11281a70ff23f6c4a9912d23c2026408d829d074243e2ad4c7510e8e56b4ad45455801e5152ad6c7550e8e1b5c3a886db259625d40358e3b01f6452482a95b31df6056cad655b392ea01ac915810eab5b56b400f807b0fe64a8400f84bb091e017c022849922e156c612b84a4a51f0e4c947845c80d725d436c86d72b6201ac2395351a2924d449078441225956c636c86d708d556a62559196ab47004423952158032080a4bad2cb0eaa1d443a391490db61b6436b86cf0d42485477d922b1efe25d419d90af241e4d44896844120a925d64c0897511e6145c8d95351a29207fc90780350546020487c817108be) (ReplayFast.packedGroup 6 0x36d40a48da2a0ef561c861827b20ed08b6119822d06e9607e13d82912181607643c8830b0370dbc1ae8110b033001ca0d421b8e26086c1ba560187565802a95d52b278d2e2628b85151711605e2d991a8a01b451c2d9859b20190486090800b049d605641081d6b02700b4bb280df066a0dd2c08c1bb2c1d603e2da9200b01b13ac2cb8be58ece2f92adac2b52b69602e251855ab01310ac19253698b6a4da2c03c3f301bd6016867827b21055996b328fe6b0071d5c31d4db19b623732ae7c7572b9d60061cd8110ae4b5c9489951d382d6474abffc455064d5ff61b9836102215fee197833303f955360b9954caff31a3446152fb80725da400b804f25f55fde2278324a09740e4275904aaf930cbcbe457f58742093c005811a87cf1c9c22283e6afe71d949a587910f2e26f2bbcc69f0d521bb4bbc57f190ea554abf7c61509495fb643a95ccafd714e425257e78f065f9c8c84c97992a325c1ba57e98be6511abf3c665232513d66178c2d06e9015602a84f509195f96376865e9ee705840b38f72afc71b4c59b57e1a80604f2befc5370d795f760a1818f2e7d5ce629681730ab158ee02393092c764b62a2fc16d0a5a517a97bc16d2e71233613692f7119951d62da9474afb7153420957d9a3ba4bf258ac59916295c662999718afaf05b496a578d81425e32beac66923215f4e0e1801aafa35ddc66e57cf85c6024abe6c21d0c015f2e296813caf930e241ba5059852a4162be3c67723995f16143827520cd5f0e02984892f8354e410e96aa81b70d0c06d57bf8202053405a57bd87425502bddc34501b55ee61d08910ab070b8c0e0958324a95ede3a787d0af6b4ac424657b3828a03f497cc33b25f15ec6221902caf5f0514bc8930b2eb15eb60ba961caf5712b4845577b8cd25deabd4d1f725ca5dea986c18f261a52fabd3c10301fa3d5abd2c27121b55cde07f9736af4710c43bf55838542560c96b57a182a65762bcfc5af0b52444abcec4a52f371c741db5799831e15b2bcbd4470d795e562fc848caf270514bc8c3a12df15e3e817872f20115e36051819aaf1705dc2ab5225a562037c06c838d24495e260e185d4836b06240da578788825deabc2c3a1028a2b62bc1c145036d373e2c78dcea9ef149ca7b57818312047a960c03505464b02bbfc5b70aa95df60bb855aaef70b3c1398304aef31d843e457778dda1bbc171860f0cc15dd62038202aee70dac1b782e8aee310bc2008458aedf1dc42db87ceaedb0e8441ac83502355dae0b782c2aed30cbc1998202aecf05ec1615765805a042405080d8aec7042c1a1959eaec30da40cd4251873e0942bafc16b02752c56275856a85df0be41778b14aebb03a41ba55f1838257c2badc01b01424d8207cc109014203e2096c0ef025957c615095f0aeb3063c97f575782f2155abaac2a124a95d4e13e93a4aea3199c893574f8cde472aba6c59d0b415d2e21982e8ae6709ccb9957498b5e12d29cbc189272d569615095a4aa9f0654aa752ff828a4bfaba3c19905ce2362ba2c43b085a1f2aba1c2e326115a3e3b89330a6cb06549b2813caa274ac400d48b7876a09b2433c867116d50d60bd82a728694cfe41392a12d1d3f1699f81690a5a546c7e295128173002c05c574185ce0664049573f888e167c0d9573d866e02eab9dc1712e7314b42ad573782ae06da403c0fd297e050404c8806ae6b09cc0a283a12a824de4b7c456b831e15aab99c44107420c14126883cae631d9c5e556e98a665ba2b97d4c509495aae46996ab2a715cb6287819a825b10d4096819aae57463cb94c4ad22fd587e296961ea8f714b4a3d5727888a06cab92c15b02c23c4ab91c047005e4afab90cfb9297e3d6277ec2d9012210bc19148b191623bf40aa81631f113bf64588efd1e0951ae0fd946aa81b0044a06571f84660d140ff571dade604ec0549426ae3709fc148905ea9c7013ca715719832a5c5e049801502795c562518638ae2701449c6571185b20242b87c6ef0de2014c24655cf8c7a573c31d570dae1a059c0b18f0eae1b402c0b08f16ae17053c0b08d9cadb70ad43ab863ca3bf40f40b18f1a80db01b4a9c82d905ae234c023802d2dae4d7c95f810b29325b94462c6ef091901b6a9c82d911a659b40238239118a01b42448487259a03d48ef48c5847254e416c82d711a659b402392bf118a5b9424686ef165e5b6ab84c2b52c7d5c1e711866b1c495c1631a84a30aa95c0e6d38db7297e384ab80d08f04f64362b7fc22300015bf60ff95430626023ab7dc0fd2876001c05954e5808e5392b7cc18f023d5bde30482d504d15bd61978331082d5bce19a833102755bc6046819127195bbe0ca808caddb07049e354038a6e500a9e3c26b278e099aa9bc2052a6e18eaad2c03906925692b75c4a30c75587e96d816d2c3d5ba6051813cadcf1b7c1a756e58de203d41ba56e38822049420c56e18e9a1c3ab6fc32106460e4412056dd8fa61f8ab6dc04711aa01b428c56d988a20c9ab6bc10926bd5b560748110ada70d240ff5591808e4f6a9e0c4a3278150f6a1e92ba88971e7422543c1ab220f02083c37d020d4e769ce95a8a3cb09d48f2484786fe211ab35c7992cd5576e00f95da9d470eec7514a6f851e29ba858c28f2161416e14b905aaa770e24a9d42638ba6098ab5ac2a92d695b462178916abdb)))) (q (q (ReplayFast.packedGroup 6 0x1b611c81092cda01b48f4849f1a8a483c4534239821201b4b36920f04723bd2084c06d290a08d4084836106e647a40889493241e127c2b58d410956318a2b5c10900da47a424f84a91a790426036920f008e15bc11c985504720424b07806d241e011c2b79605096608e411a94851de64f8ca2d930911420e34a728be48213011c2b79499021201b4907856b1dd9583e2549605808e08e42b7985300da483c76854ed90124e9a11cc4ab04713a16a1398028473011c11c856f30a6619a11cc2390962011c2b7985300da08d4a4291871d0a463aa49d3e30562179406981fe9d0b539415885e52c0908e603691e9008e15bcc2984b10abe123c11a9485204e45dcc37918f09d616649f182b10bca52440ff8fbd04722282084c06d290a042c08480470ade00bca494c658e9e5ada453c4ab18c901b6742806d114e317a742c031008e01b435686ab0d3e0dc41b9955f2a6248ec2f481cb2b52006c06284e72bea02aa453c4ab114e34f403648a780da1aac34f849f2d7a59e42f4406d808e15bcc2988a700da59b4a7684a91d094fdea5f818f27ed53b6b3691909d0b3bd4aaf91ca915b22b4a5f48a780da229a11cc047305e1714c1882392de1229eb3684ab232101b6023806d0adf00c495f408b8ece165c275856e80db022ca76806c903f12b4811406d8116229ca4c806d103e3b04c2984ab229d207e04588a700da207cc2998571d0a6192ac8c29f2ded3a16ac8808b00da207c45398611cb23a147368e992dae06ec11c987530823accaeec145074257e4bc8481f89566184ac8808b114e614cc34802700da3ec4862827b103e617a453c8a730a6022ca4c95dc903f06ecc29808b165a5b5c2eb8223047253ecc3a881f2266484cb0755ddb0e23bb2453d861011661cc2b5d8531cee3b4476e8e610b3a1244275818f023a15ac75c88a5114e202443c941b000e577477384e12ec661d2a4cd4e329ca0d6ca4c585d89566172c39d86130e55b5e02396d6b0e7614cc3984ab204d61cec29808b095661cac3ac04709c205e4bb2938cb0e745dc7de859909d6524424792bb30dd6186023808b30c25b5e9af96d702164e32c38c4ab230d61be25584af22fd618611c80472de1488e9bc92229d0b529c74242518956423a045d85301160944aaf96d5a11e2e8e25490a88117614c128808b1745453625684a922995b0659781cb282212325d1d55f1746529c8b54ba38952619a46ac5cb0c2a1a842f4408b84a248a4159826f2a62557c023808b231e43cc8268f79228646ac07f88d523825bbc9848fd5059a5b0246ac4910b5e04747ea95f50463129c8dc408b811612a4813408b84a248a4159802b2a62011c04594e32dde534498488d5059a01c407d82312ea620c43fe84a91eba44cc7de83978132612a118c4a921b1022e1289229056611d40159531008e61840458397091e5b54038823904620c641a6937d292e2e8c3339187226645dcc228fbc97472e8c7ba91a5228203fc19d8a4aadab48ec01596d501d20d741ad819b2bea048c00d81cb0d6e1a8c2e6986d89ce11cac30c2b308ea00ac023830b061e01c4076961530c2199c8c391331eba45dc19d84eb12ed61865648ba389523d74899917709d60cec5d14251b0a66184747986104a26152c2bd4a71d756156a538ec284a36154c2b98611da2011c7798251011d61ae2538ee6915b15ac40888ac84a300c473b8e4f04de011c16682d505b23a7c0dd82791d722f94a7196ef29ca023446a8e6108a20624038838d094e4e9c773880f0eae1f74128841097cb393c73b804705ae0b6476e80ff0b5e00c423a966d1dda13ac5f28239011a5b54b7288fc97cb3bb4c1880711dee1dfc2e280ed17c961a6a539078b0c312acc30908eb0cf529c8a85861b0ae09ec255959121b1615ec2b8e8f30ae011cc30808eb0cb129c75f5861808e0b5416694a71c9e39dc7618e9f1dba4e94419880d1152618477696ef011a3984c31c189274d618602398592d61615e2558ed130ae423ac2fc4af229961762579022b0b701c41ae96d4b0b306240465857808e023c8138f5d02aa009c16682d521b24e943ee87f700f56156c2798538062127cb1d585189623b42c27c617095260ac768584d8d661d6ac25c02902ae612ab60c029274a055c19d80992d81612e19d80b281db03b427e58498296611e1d081bb04f257e491141df8676077ab6cc2b52db161162cc811cac270accb09581984fa53eaa76d30925b257f416c94ec823b13ac0c7856b028a2294453880910f2606408e57f585025fd263fcc7f18fa0dd2a05c2d52815610e01797fab0833a6413c8eb28adb2024452856cb07f22a4419583d9d72051473b4fad82923eb2c1dc54f01b9607e31584a49ae735cc6ba83749e0b607c832827f20e93bfe77f814f02ce3c1223bc4eb08ed60e63b389c0a9375b5ca4d5837996a32dc1ba58358c0e1deac18c2b5306160ce074819ab0631a24bff582f8eae5ce2c16c57909f160ae258918eb02f1d3cb9c47558b3a605a3a1c7430ea9601609e813707d60fd4193565fb00a0a54141905ca517597c94590da95db2b7c576878b15dd60a614d8266a4cf1aa493358278eb660963518614a0ef0f4c566505ba0b641dac11c6270aa96086296817cae175c6c89955878b7248026ddc4db014a03626d8cdb102ba050c6dd4da3ae16) (ReplayFast.packedGroup 6 0xd8c1ac86ff0b8a171c4c085270f221e9c4c2953512fd510e1ac8367022924a64c4960d193e0d641b38331065e16dc679892928f631ac088934181fe23ca494ccf9193e0d8c1b3832f190a066c0c789289313311464f86b50d4e0d8c1ac8331288611646758989245600cc67b85a92a261d8491a808302d20aac642934119a52626a218ceb06c60d6422c8c9f06620cbcac68cf70b5226244bc83bd132d56361b18359288611646758c9f06660d9c198832f066a5cac4b88989130e56340d6803511ea006c023810cae570d8c1ac944308b233ac64f8c6b02ae5cac0b88c8506ce0cbc1d08cd32ebe25e44b981ad11e65434086575f878a56341de82a312ad5cae198832f1222243c1de8912a887327c1ac83672e5605ec915954f18d64e146428c17021a0504a21572bae565cf60ba9234ae57327c67b85a92e5654461998335006e5442b95cc6b193e0d641b38c17021a03f447f56f386b20d9c197833502ea00ccb36c11501ad584e15f8086ac1b129c67b554f8a5a5bca622c4ab188934062548d00aa270cc419795132a9e2ec41de8ba4aa9f0cc419783c307a62e62a89c331065e2e7c5d683c917815446023801aaa1b011c2b754eda84a1d4431e54cd892e4d52a59c4971db944f602989752c0e544a808d4b300013f3607a88d89f0b13e4359950c9ca303d427c4dcb8962553a455d4cd0169218ea768814903f173c2fe47d58e3a185211cc2d5053608e22ecc4a91ba5025e4558097006652e491583390faa176481447d59156025c91583390952207a19cc09700da218c3ea922b006652e4b9e84a906711f5643180971b9612ac03687d52cd9372e431809700da36343ea960c848b0914b018b2f0401218e4558097006652e4b09922b2a62483c914962b04de218c25484a72e56467c6e5802310a9372ebd5972b227a60447e64863a26648a4137962b2456372c0118e5121b645e44318fbe9ca3008c2568fb921aa218c8b948ab915612ac45580970faa61aa702c4a91de5378e4178875110a4e94b5c8643096922ae04b806d1da2223cc37489182f24aeca048b2c911f11d41964863874258b442ad51110611f5623a806d065b128495d41cf8066584a04bc06d039e025c7c2832d0d934f9c6e9432d9f0a025c0e7832d27ce3c72196c1cf10c6394404b8f85065a48a401180452a6209bc15b82b31ff24044a428f8d247605c42ecc4a7207d13b61599476865b4f9c7f340979ca2218c0e7953100da3e1404b832d03ba54c4036923b006e48a409f82b7056638146df94cb0673129c715432d80da026a04bc2d1012e4f9c7bc40978046124c022943b012e1f94aae8067247648a40b882b71faa5ecc8a142d1a7ce42a20eed3e71b59026e9f38de2812f124c02280fd004250ec3f287e32542019c4108875110a5ae4aa984a70dce17bc2f6972b2f5606ecbb187d50c860b44196809b012e12d42d7859d09da223c44888ab10aa0ce411381d703ba09bc2ec86c92ebe0212bd5d3e721d95d8e41781bb279e092ab95d3e721413e1625488629c0b3814c238dea90c73d7443181cf24520adcb954dcbaf564242431cdcb1ca2073ca98806d10c6073caae91331ca254c40228021247648a40b8826f211e4364a428fbc9b9739440e7953100da3c4c6e58fe11fde01140108037245209bc15b82b3205244cca428f852996207aa42c1bb2909218e6ee8de510c648eab9ece11095a385aa2dc44f064d394690781cf9ca2073c7684e93a7c63a4ca2d560fa8b21622b00c1950125073e72881cf00da11d49fd982a9d271344b9e4e898a6606542c24e51839e11d403684ab1d1239449fd960e9ca311d474984a927f63942749c493008a50ec9508885094e12a4a728ee71de63bdc3a582b10bca1a2431e4e8d8b6e2a1a744c4ab039e11d403693fb304129b622a97b6839f073c536908e9c8312bc8454a6d80da29b42558d8294db01b4249810f095639047328e8901fa00842d7835727364a847468885094e539474597631d25073eb008a6d039d60862548e78ad7714a4b5d4a6d94da5dfe2558e76aebf04fc05d4a6d80da043c249802309565d7c3f192a110ea2214727849329ca129c022847500da03f47738edd09423bdc2d7941b14da16dc77657638b6e23fabafc04506ae50ec72557018c864e920e7c1cf204d5bde293977eadd30b5414d83ab04c915b60c7856d297d15ae0ab833b05261c9c2b541cf839e559ec378ed0aa9f12b476641cfac02073c76897a700da043c01184752a9e0ad42509177092a4e6c510918727725c02aa7c02322660a44aed87f325420d5c8bb41cf839e3b42945c5990fa7063c9e241cfaf4e008c02296e92ace12c41ab939b1ebe1f943f1918902aa1fc4033807b2516553c7df80990fa6073c05956e9804644ccb92829100f61fcc95083572acd5b5e2538dccacdb129c6c85601ac0201b46ca560189565802b0ad8210ab9583e2548d96ac1b12bc7085605831e2f62b00c06d1c2953962d9866b0969526627581d30ece22a643d88a90ad1524eaed93712875521604c83a10fae20c4b1651e984f26042431c13f2aba05c48998db704f20cec04c83a12c5a20c441987fd101a218cb06984a826f14cc0ca813697cb254cb0a88ee914f0654b7448a181465d7a433c2b302de02122b5c3e710ce187a11cc52d02e65802084c6db06a9)) (q (ReplayFast.packedGroup 6 0x1e345e14d5d80720d241024d5981d203ac0464d539d6e39140a68e568b2316448d1858f22f535263c88d298f0a2672692d7f3138116462c8859b22e5347e8c691a922ea169c8cd4d198c0a1752089c36f06ba044a68bc0ef024603149d84519839614641ba4d11811e10e40464d0d9a1a477c73b4d0d9a1a3b9c0aa8f6e9a1b05640ae8e4e9a0f1c341d24d058ae6129267cc5e5007a080249cc74b2af520de0c7932c9023132c07880aa85a7252c49f82f71271048640888370241039607282d299ef014c2444cf399fa09d46704ceb86660cd4b194ce98c0651ba66fc23d00e1334e1b283591876334c1588242989b0cc419782b5189932661378bdb1931334e199832f0bca080a664c4e72b51321e1b2835906660cbc6434cbf99c25c046b64cb58e9a0b0264fd2e50605326664c8cbf04f6334a64cc28704ea32f2643c24303f931d61998331282930e696984b48343068461c4c3d82f21d5c293855a981b0aa45edc333066255620d2c4412f0906860d09623192e011c0d243c782825aa20d2c1a1034a0afc61e83c705d606840d282bf181a0d641b2823b2afa0f1c1b3835903425bcc08682bf044a2f6c613c0fd11d930362548cd0834b06941e382eb034200dc1b28359286e034460681752a2208ec253836706b204346558c75184e03f4a6e4c11854e48a20d2c1a1006e0f1c13780d1181a0a2413884a71ab2069466f4c0d834200dc06884a71991301e249943a834b182464f41a1aa22068425384a9078e0bac1b1835908b20d9c0d28cb51ab230c4220898918fa043407e88f6834b068425383c705d60d941ac832f19ae08ec0d28cab181a32644c4822518d20cec49d41a5878e068466b835906ca0bac11d84a706c61164220893f18220894613835906ce0cbc4c4810d180e0cec61180ff1485068625384a9192e0f1c175836506b20d9c6508d171a1a335c4c48cc1008e306c11d810d190e0894476419d834206940ce8ade8343297c0d089e0998f0cc4197897392e6261c1e4899c98230f1c2208cd706b20d9c6088115198e040c47b4c9f86660cc464f4cd7806e0af461d4c9f855609aa4c4c4e11311325e01b92be992b0cc419a97ca990f306c07e8c6c990b06ec0efc02903bd320e1598180986705e46194c81806211b2626c74d082130ee199832f2ca9305e1998331053e556211ac23530850f1e1e38c17187600dca5c8c3d895232d261dc4ab1879305e60b8c3989563172619c7572de9305e61c83c7182e30cc538800f29720b74a9c806d1876301c618922b095a309a61dc3c724520acca5c86b50d4e2f6c91587612886313461d81031a1531be2f48472989b0cc41978c4d18d7040c47988f50792241a626c4a71a9130e61e38c17186629c400794b905ba54e4a98806d0d6a1a9c1ac8367066202b4086920f24520acc61c8981299630a46b28d111aa61d8407e872f120d30e6198832f187203f447988f518760cec64183a1197930ee2598d070942124c47c4c3986620cbc6048c131822306c19d83a112e130ce1988c331302129c6808d5298670ccc19a8c39031230cc0298037003530cea98806d09660d641b38331186630ec19c8c8719ae31ac0868c6f01fa23d41d08d072aba3132635d22b189b129c68f4c3b896630cc1b2836306b20d9c64b8d29092630ec91584a71ab930ee6198d29008a54c4674806d06b20d9c198810d190203f4a1d88f50fca0e844048d19275a55746264c3986ca0d8c1ac83671872023400794b9095235ca61cc8d309660ce4046800f297212a46924c17878e12cc1b183670abe305c0cd84a71876236c4698c4d245630e40c78c950672321a626cd5d0672347a61cc8d3186601b41ac8367021a23ac07e8c3898770d8c1b3855f033601b461d8c6b031e167425588d3189a4f1462a4c3b895630ea635c4ab180530ce0368c330672307261ccc81067231ba60bc3c71872129c60b4c5785ba180ca974c3980da0cc419a947b0a5a553c09e813f02e205cc0c48c39095601b4601849718a930e62ce8c390956300c624802101fa06c440a881700ce4a84b7d80010676088c2548c411d26318261cc4ab1871305e1e3806d0956315c60b962b18e9305e613859d0abe12cc1ac8367015a03f408685bf11fd0f1e1e3950d182d3116199833527410f1e6758c6b078e33e464f8c45092e33ca622cc4501fa00841998335006e006c01f805f0fca2024a5f84a7190a532c67b4d0182e2553a675cceb257e00cc6224ceb80a633aa676c333066a00b49d04ceb878e583435d836709fe33b467c8c9f06c60cc4a3d8c850336063c67984eb125926260bb93b2878f0f1cb0649818a664d92494c3790d5f0ef494d8872878f262464f836306b20cbc19a85b708c234146798981078e03ec07f8c6b005a60ec06b43c79252262464f835906ce0cc41e3811128f632146808ceb088a0514357931702ee311298bcae507922b62357c36506c60d64357832f0aa21534c094d0186ca0d8c1ac86af06620cbc0bc97db30250f1e198832f078e33ac680841302f63112680c7571a0126061ac89890b6e1a9c37f8cf31a0a0d8c2308527193e1ad41b38c17022a040c47b89050f221e9c484953512050f1e198832f088a4c5c5298a67078e15444f04929925234141b1835908c22624259832f1301544e0b9954e930325cc19786b50d4e) (q (ReplayFast.packedGroup 6 0x423c126811b21021264457411b82363cbc9408de100423f9412690a32736426208dc8371d1e046c915909e82374a6c7f28ccf1f3220dc747896b0236423a667c8372c563a3a666c4e11f892a6624a804503a64edc9c348379fca20dc99048af92ea014c24484bd11a6023c07a94112a9120de4b5908f2502378400f824d214642649cd9081093220dcb3c906e906f09344b5908f2502378400f90a321324e6c840849912ea4ac40298489199e333441b8f99115e3cbc01d846d003644f427284dd0ba25f7c90148af92d6423c12690a3106e3e649408de1003e42649cd9081093225d408180ad021e4b9425c84af213e14b42dd9203215a42ac3c187670cda22bc54c52e592d6423c12690a30d0e19f485688af21561d9c48446558caa087440f528192d6423c6678ccd30a52e8eb5f849b009a53e4972496b92d60934851909925023e645d18f2f078e3f925d1d57f02ee2e8a9e1d41b27865ac21e3c18f078e4c2ca5f4ba3999e333495d8b2d28122e8aa1ec0a32879510e01880a302da1384a4e8d739ae65adaa17c171285d4a06a50957ea46b56a4a1b86330ab542a6a5488389317172c2f4496b894e427a168d2970c75094615f80d0849b0934747932105a225ac847824d1d1e09446f0801f199e33344c5807b095e04fc84f85270b6a155c832d5070949262e1288de112d6423c91a8499210242641268e8f003e1fcc95083571fc90b464b5908f049a3a3c1689065050609d4854906f301e510a128c24d1d1e262c1268e8f04a248d61268e8f2b96510a83ac5b52ead262e24f825085a30b444c5909e9323127cae5498b849a3a3c9dc932092d70934abf46118c1218442f442d1a9ba0936914824d05a205ec84f82bf25350b4612688631f32538cb9e8f2f05a202049c28085001e378415982a7011e34447f282e9028203f41ae810d11d1218e0b7936689db05ec91d424d849a48ac84f923502d23e647f284ad21524a04aac424d806e093416880830102218c0c084ed12d35bbc0ca898100a25d2c048486381060934abe909e849b3cbc83a896b1fca0934afa8171288a3782126cf2f20ea3e641269229033206247cc809920ea25ac29382d104de218c04782cd12d25db48324969811e149cad8486383123e647f2907500a2011c0298089094a18046f0908101fa25a4832953120de110443181ae92d33e647f290752156091c1d09245131625a432382cf0c862644837898d0e2e1dec3468338849b3cbc7f28527006e020c13788d301224b640469081059a378401f84a504ae41941d0824d0fc650ec24784932b96423a4b5c1571fc90b464b5906f2c3a3a3c168908f0d0a5abc84f93e725350b46b0e8e8f12d641bc25482d0ad531b4c381561dac3a4c82b2ac1950b0d58ce007846cac3b33a4a21560d8c064a5aabec2ab253554be924921f08e553762578e8e92d725ac7f25321896242a294dc4ad215125ae990934f215a111ca9784992102127c4b5909f091e0baca6e8e8f095a4a6c85454dda1323784081922924765374b1c869d11ee204c08780cd244221d44c9899b0a06554a990c96b2ab2427a4b5cce9215255f44b582cd011e011c6f08091269e16d48569099088e16c40818997264223fa4b5d46f2c1a4d3c2da96af215a426432685b112d5583667496d4aafb12a4847552f999e3334a97908f2afa427cabf95d9aab65636992946eaaff12ac747557daa5e5566253908eaa830afc3a6957aaa6b00acb59552fa3c612ec85485b5095a427aa88d57f097953760ac81471e5e5a6c7cc52e5ad7e4e8cb3a52d391a612ec2bc8974a53719f4b579442a52f536c25248df91be1cca41bd28102363a3c41b94bf1e5e333c66684af1122427a41bd29b199e33348f0881330a6378441b9098a503046c747907525a6428c97292812a224a5ca6e52e5a5ca4b4c851818f20ea046c747929b00da5fe49008de1215a162c00f8445213206cc9cd8815210220249ee979120c94b9608d94431d1d4b4e969811b1d1e4a6c08c92e5030654bc940890caa5f1a2c4868efd1e0a537c9a49590a5cb16d490092d320ea046c74792812a221fd4973907520de1104972845f12ad4b4e83a811b1d1e09bca8887ef23c2537496990a2aa23333c66695db30a63782a6ed29b02363a3cb7c94672f220e7c00190652b2201ec83787f525ce5d642cc9098a5a7046c747811925a64e84a21c4af213d4e862da8527303e1562969c18302fa16d4293981f09c2155208dd29b25a64ec483a93a1102a204c404882f0236020ca5c826f055641bc83283a12bb25e44aa0909f214642ac2da93b38cfa12fa08dd0750232003c019808d03023cbc0c48099297e046c85183a1277241929d8c2bf24514e8694d90752742020cafe800f006637840468f2f031203f40d881af0b161104900906ea74341d408c82b7055641bc832844107424b9422f898726cb0edc38f979ca5cb1a1c25f858b0b725d6485152d382320204af08085001e41d41558d1120ca4914bdc529b827e05140a190752bc23a3a8efc01f00f546a60b7961c9d27011c04943e38742093442f83e29caf08642e885fe9ae705e4051980728f535b60e0975a9acb09740e54b698dfa1c14351835d0bf90f065b483c11aca2b4c1df8ad49acb0f3c1e28ad88f2735943c98bbf0f2a2fc23c9c7930f562f3a6b2c7a70f4a) (ReplayFast.packedGroup 6 0x3cebc6801a81cb4ac400d848301c703dc27e40cb8ed219e445f88e480b7016408a40418412273c01980810106483c175805b0196272c020894f06160c5c4b7899d07061e9c4e584b301c6271c10a80e5119e22fc33c863f0c8a18042fe881f13a6127435884a5247a12fc2b9878081cb1bd4a6486c3130603544d540e3841a190c079404180b6032c4e58209139e00cc040962b010648aca5581cf241e0bac2598223070a108c4e3820b0dc6263c1958041061a25bc321842101e61e0c3c687a513a626fc218845d06be039449980e30b8103ce33c88bd1166232c2f8869b0de901060e78033295658ac02d80cb04461b8c4c7920f2972020c0408209139e108c4e389cb070a09bc91582eb133a0c943d382cd05b61b943e885b900823fdc8778f9f2182063c0798932808301047e584ad1fa9010620d832b07421124437886b10520102372d1471fae0e8487a42db9396273c4ce87a708760b6c4e987c90c82473a371d24508666022065c209139e58ac01994ab039e032c9b2898e8847086417584b3139659ec211821f043a023a211c5ff02361a8c2e489c303aa260c061834f00360e24240899d0f4e108a10cc2190ba2072a211d26d0c02270c31f809d2b39016e10489cf00b612f2104c1cf241e49f44c182090846253c9258838884712f434683872432270a1c3c1d50235082690781cf006658aca5594b90412253c920924b2b51082693e8983023607544e186d12146126423285e9166e1c0c4d580dd0d62241c22b80f1076e26744da898f077a141489b40cb8066020c18d899d0d1a0204b1594ab039e016c25b89bf0f52451c7c783bd035a260c065890680b700cc041830f12de020418c894f04120bac4d0838713061b1402d8907246e11b21c3c0d5019626ac48386c300b5038eb1580332956073c922898f0102020c90789cb097e16e4071899d070e451c3ca87a713a6273c6828717244e1dec32b832481c70c3418b953b122e11744b7894f1306241c1bb83950412038c4e786e30d8a108c46894c90df21e3428889d30aee26d21c3c3bd1306032c93e8907139e068c3d38f8e81e758ac01994ab077649144c78081241e1b944ce83bd1306030c93e80f3139e066c1c388c700a202246a4832507162e7434f834e9a93267434686851f1e35243d489d32b3226fa463c0832956483c00d808f042e0c3c0e584bf0ba614662ba84a481e70cbc1af836f06e603cc1a786a30a311b96195808305d60eec18d830d062e25bc4a7820908420394079808e81cb272c0cd84bf0b7215ec2bc964b2da2274c4da8377120e1b9432280e4870f157c1dd83bd088a260c06a80cb24fa26ac48389cf035a0e1c4df88c70af623843b589d287a305d41e85479a48a0ecc051853728f15d461b4835b04755d3e1539436a853536ca14572b895a4152b80c4dd09ca5092b7dd4db2a415bb6a6d96718c521292ab6c623094950ae32e8659043a17fa9bcc527165a138483a94750c4f129436b87110c4e1d6a5b7c91530651f8695d8b2d02ee502239cc49f23c51cde00f939a8dcf16d425c43e18dba50aa1efc0ff28990f6e30496ec87ab0b9c04943d1857e59c2115c11f26f209220fad24d256207d403b4229845208ac1f083db174108ae1148b7707be2daa114c3d507b20f445b7409daada19e2020c6e7041608a411587e100464e940dd8041013a50ca34cc7370d321ce27c7cffd07423e3a5cec32f07160dd21e5c3cb078a0f741ed8adc87970f2c56983e117390f2e1e683cb15ad2e5e1ee83cd172d5be61d788cca51b1ed43bf52618d8a4a34a64518d8f221e545af45918abe46342c8525ba4c2496ab7ac3bf07ae0f3c5ce4bff8f262fee6678bfb17fe2f2a82dd14320b63a0c13e8e96ade70d741b78114a63b4dec98e56d5895a450ab53c49702064042b35c68725d547e6011822523f101de018849b009a01dab18ce03288b089408d4f4782ba05547a350b1831e5112751cea32161333e3b28cce92d71e444b54cd3807a334ab0ec6712fcd56d633a97d4a0b30a3c82c557f8cea5d3aabec6752ea1201e0108806a8a30ab4a28444b8836112a9cec169273955661389630a79317749e44c3b807a30ea683c4251a0d359610b8d64989b11546265549aa1a614aa39c52f28e5529ea8694a681f31a24ada4049809203e2a8ec00f299552061c2966aa0df03d483740f181e25202653c1a1194d34fe0d08d3e90c3055c43054c38042530a1a5d7690695531625194c4a9bb1c5c25241d3892a074aa4ec0c700354c1e0f99306a8af1c443ad5445a97e16740a080fd28ad43fe2dc9140a18731d4bbb9852a16342c4861827521fd5046011822500c14f260e185f31a314c8653893832a394b9635b85e8a5370af431b52818cb24a1c9b150ad888e451a855c4992cf612ec34685c0a14f1adc35184e6a1474864b49934ca13f4fd430782e3002e129404883b525ad4266270908f80765702840c499271141be2bc93d49fcb0a3cbe24fc585424f224afc96112ca18644af4f99aeea0802797c65314df10ec3bd4419883209542094a6b94de29aa747c1d50f12429a6f0cbff17f630065ff8c00999f37845fd8bff199d37863c687950f0e2f32600c7a118012ffe3d3879117fd333e3c6878517912ffe3ce8bfe92d71e143c78bc0906f0d9c35d84f8849b1664b53411b92d6))))) (q (q (q (ReplayFast.packedGroup 6 0x263c198832f127a24ec1de8d12ab9f126467b553b8a4e066aa97c62f2ff54d1e660822518352c8e2568d3e96370cc41978b1b07922c9258cc331065e2c8c198832f07860f4c58c52b3a68e35a4959868526894ace959952b895234eaa88c79d228d532624c8838a5671a049598cfd0d6a1a9ca8896232991544635c86a70d7617a4a88973d247656a40bd84e6aa231a9c35a94c98eb649ce175835906c6116c6b792731a2552ae0d08c8aa85312b46aa53c7807a5da2959d2b3268f19f49a2c1a11a754ace6b49277896231724c7d44506ca0d8c1ac836709e921ae24c886a9307260c1de898ea4e7110c66352718bc250a26afc4af1abd49ae4de89bf0f0a27027e7c1431f9d262e310898a8c231844134525b86d208f2925c78512a1491ec05963ea41b10b418a8460a40b53742c14e5fa1263b5413d90dc9c7b22c471e8e5f1c9a0504739519b8e3247fa8aec6ad09cd38f671e92771c7d38f60ac81471c7943a692d828921d143b688897a5212135ee3e2869692b710bc2168e928e6b256c4b2895512ba43b439a896711ae15846bd5135895237e2876c79b0f122e42874c2771cfd1cd64b2895512c61afc39a50ab8962317a732d6631cc94276296852901553f967f2925aa09712c47764fad871a034c0884a79a4e23e3c53c4fa186e25c4a7c7c14702a239da7c6c6030c752bc6389808e8c8b19143218af09f131c449394effa40a3b8a6e4ceed095e46d26bdc8e10ed52be63cd878915f135e68a18eb104e63a826a9d1251a9312b488e4d1f851e09dc74b4d0f8b425d342ca902e926b070c35e492f895240fa2b2c92f0aca24d42b0892c8acb158c2b289b6994710bc0cd45918b22347a57dc78f15f5316602b9794989714b42aa4aef837e08020a9c15315de3bfc0b18fac95df054c6a94ae99b6e0e846f24aab812e3722553d339226524be4e089ad0ace24ba14cc2992b852a6e54d983d1cc12a6e54d8faf02b63e2a54dc14f0286403a3e3c6eb0dda1f1a541caf515ee1e3457d4a79895e39824e9d1bd095e3bda4e3c4af18bd270e90691b280d301a408a484d830e5f2c0be41539386213471e81531c9921360a5884c9387058477f49b58f0a2d6a2d3c5a70b5a44d24d5c051011d199e33391ba82cf059c61f8c5902be312a0b3c1671a1e056c656416782ba059c65149a1934226ac573856715dd26ae2b2856315d126865548aa70ac22aaa4b7c051011924ce23e84fa819f51acb7340bf819e02fa107c213041d2396a0f941a91a3008426a97be919f551c24647db83761f6ca7d48c7a3c2204c12648bf893257042a784ba90d721acbe148bd894616249598657087616e43bd48b38c1a1292452c4bb097a16e434848a3aa0e608cad448738a4e05dc59684e1246a155cbbe85b70e224db2437c74b0b8921ae02995112a71203e34391428ed31384bc5472d8c120a94af281c10c6e18e42f185dd2a561c5435e853509491c8e301938305ba315c93680910cba032431a46cf8dfa48643678634841f083c00d45cd8b9a006a371c1b7102a227429f46c5a92e4ac427b84c902791abe175835f06de116411d82d28bdf1c5c3bc45ed82f2573a1bbd2632b2e1af4370820481c7234c071808c8493412c80f4207914623220f0c60904d10766011805c800b078400281d8831b1c7c9e3409f823644741128e28808306343578041013e1cbc39380332972073ca55922b2c56020c1378081027e1b14907820704921a348de4249897a12fc247858b049217b41bb90e9023a43822f6d09d023a425a1bbc7d12369092697591bc840f06343578041013e1cbc39380332972073ca55922b2c56020c1378081027e1b149078207049259ec8ae92eb22c90926346830f2a724592103c26f2d2e43243e8907c831b1abc020809f0e5e48acb158fca813f00cca5c962b1faa00cca5c94ab245658ac040813f00821abc0e7808304de1b143718769101e21ac04f91b8823f20cc406811e813f06ec1d0826f0e521cb439186f9074209bc0c4818b031a01b4048808d11b60b3418782d905ae013c12484bd106220cc2478879101a57dcb62809f10de35e46bd8d771c7647441ba95cd06ee17b42f7820690df4bac8e0486b8dc609bc435818910de1ca404888d3061e45c4975916890df234c8b0486b901e06ec414c3a10df1203e90790a1214a1ca422e90ae8ed31abc01994b9295648acb158081027e01040e7808304de1b1490786e30742157c0c79793101e20243ee88a50ed21f4485590828fa35e4c40787dd30211da6b58962d21351b8e7d090ed0e5243e434692eb097a12fc878848f0b164394b3d811d219d1b1690786c51fce3e347fc8423207e1ca482a868d25d6411c0dd90350dc61be6afc811e8dc70624036809111a6374c166901b049260740e946c5a41e1cbc9a28ff31fc63e2434692eb03760e8481d824f106220cc43c880d023e062403688d31b9a405c0e9978e8d5f073c915913b039e00cca5c96d48d371394ad446798d42491a2f8c5cd0395174e5d283bd178112762bc949689071adc358853888bb1a349754423a2864d1c7c644218b5616c42cf919a870b1f0c2e0433f83961adc35885d32fd5082654d8a790a062a0a04ec09d0de90106104804086570de443983bd24d60cfa16dc641019508361c186c50d5d082691581cf006652e490787112a5d) (ReplayFast.packedGroup 6 0x1d4c9f185e509ba24d4930569797d22fac3ce8bbc937f26fc4de879d132d53e63c087ca988b59d426c84df2d7e013424d80310a56121462294f90d795a3690c969308e5087e3009269043e023a0a4c15502923e2ab32c76712a1598e30482a92c7d59869bd972e890b1bc43778484a9cf0a94a734bf3ad765baa5f8c7570e9e1a425e1d4a90c692e4e5f88bf30f3a2f0a5c7c67f2a652dde2088b7321f92dd65c78b770f0a2dd25c7c7910f162e3a5c8cb9316f21e745c84d73807613846b9557b8e9a0aa4abd5649854e0342b16c3890722080a930c2bb1ab90dfe1bf9260abf305ecba741c5838a0b7cb3e5373aea24dcaafbc2ab0c120b8cb3e8269002e024caf5c3b525714b0615586090c7600d4a1892572bca070496082e107f2334410281690716578636d8350a5bb1c4496e55b386d20d6c1214aa395460ec455e4e518afe3942a9ec4a92e5154ee15b808691a302644685537801e0c3c04748af893222baa97c22d06493d1607e8f449ccb541c9f94cbd82d232f2697cd2f1cca399a9e7c1172b514ef637093bc9f8b326c9e78e7899370a3c64d904c89b7184c1d68fc481bf029401c81790692136c06f4c9b99360a1c2f2811aa89714bc2524fdd965e486cb3e4c9b851609d4143826f19363f742578ff2a7d734441744fdd84de0a1c13a828b19363f742578fe29fbb09bc143828b04ea326c7ee8febabd6539a7eec4af2015326e64d86090c76600c3a88fdf007a2cb40e08cf927d608126bbc4a32896522264dcc9b1fba3fac64e8d76aa57131425254e78c1257940e085e5007a54da5bdc68111852d06688819a89132dec9b78b4080af015c2fc8488a93319f432e5429855659f2974c6d92567131427352778bae4fca64fcc9f2ab149ce15595fca48712943888538a3d75604088506988aa1f226f0c54f0a92154c98f4d77a7c6541cc014d6f8c0619fcb844c83a452320c91d4d6d89be5a326b0c19b087a197c32e85cf8b9e17fa6aad40b05aa4ba2391c68b24020b74a9c87229a8700ec239947324e134beb3282952cc13486047804f06423bf411648afa5a622ba402c90b123e0bfc48946c3807235b2194c329083a47ac19e410787061b0c0d18107100a4a4237fc3950dfd33ce38f812b2a793396218936299c333a4c1a8d0499b710e49d544d788725d7219ec6c707a60cf2260c4c10162135a36ac6d52c91335609283b081ef03dc8344cd187f2539a109c21303e1331ea1885e527c6541c2a9969c998305ecaf04cbf81b203741a48182997b00ccb5249c58b2e2712645c2d511b1305e71e891e90f333f40368cfd10f2046c6698d69096218b243cd34510f233f24e2c495293121e60e6862d046a1ae4353836506c60d6435d8367065e12f4b3d84bf09f6123c69085ff09ea09046a5870310f2045465884b1020627146b488f3120623b460b872303a232fa43cc045046a20c443c941b1ac25abc2578d5498fb0cc419a85332b6527164e289af0a222402637c1a11a5d31260d08c1e8c5b06843168c5c97a31d9c2b6462d8d4e1aec01b862d27ce0104907808117a230c42a784e6986308d425f4bd18d721a9c637462d998e346c01b806d2a6248a404b920f2972020466d826f0566350c661813f2266236c0dd81890c5a20a4645462da26634fc60f8ca70d6a1a9c1ac8367065e3404b158d330ec231c4086872f01fa0cec527429d999e37845e84235846a33f414e826f18622f6c316827119c118b6316811a986318b414e8d690512046a316c62d046a0a74137836506b2090c921462d853a18b46b4828f19823172316c235053a09bc5ed8cf32bfa317211ac29d268a1a2c660823518ba0a546b4423599824d141ac86a70d1a1bfc1b186b50d0a1dec345829d04de0d94199836706620cbc3168d7719a2318411a924318620c4c18e826519ca09fc8a18411081e60dc3ac855102f204346248c7c8c5b4d14346868b0d6a1a9c3168759053a09bc1998331197a0b541324cbd8c5a330414e826f197a490c18e8cd4997b31041418cbc99ab4d146b7829d04de0cc4197840f0a964d1434586850d6a1ae4bf74c4981fa5fcc484462d99820a74137833306620cbc624924306260c74132841119aa0a0c3164cd598860a5c66a524386660cbc01e81fc9893330414e826f06660cc41978c4118920a0c2088cbd062a0992660d3cf053931266248295052e3302624cc4105263122316c28118910a76316829d268a1a2c6b44d6f8d6a1a9c345868d0eb5331e01b8cea853b185c663952b24ee18b495986b90d6a1a9c35d920f00820a7491d85e90c2a56a4252854909cd331e91492768c5b0d8c9a28cc70d0e4acc67e83650c5a003c04782e917b6303431892728c5b54341ac8363268a331c34384610d6a4acc3bd8cfd06ca090ca14898f0c5a12dc1ac86a70dfe32c46b78447248518b69a28cc706b20d8c343846106620cbc237862f0c5a10445b98d12a85354bcbb45347a4862d943c5879d0f462fc2663cd6924ee4acc35c86b506ca0d8c1b38cc705d218540478091094a003c04081271ad254eca144cc7982248a491d835925da0d8cafb809104ae129422c95f906ca33f4a868359047658b46639347127d592e58d8b38ac5b57e41b28cfd2a1a0d6411d8d13131e2c62afcc6b50d4e152c3b055f799fa4bb41b2950d06b208ecbb8898f127e)) (q (ReplayFast.packedGroup 6 0x48a4137803724623f7c41892130ffa20f4181822300e2046c8078f1b01f600a497c4d9f800a37146ea8dc31b3e371c94883a124455b5e00296d6aeff129c7f94fdfaab24a447ef5767a72611bc23685df263950a6153909ea3eb0b8c8fa9428800b12a400255ff8dde5f929d7d5ff14e1034615980d0800b5dfc002904ca6871284aad4005a7ce0012642c279190940c625095d8a01b520ca314ff1855e0b7469045ad8a521364adf44898a4e4eba002c00509524132124ca99208d001680184ab1cee4064249976723f21f8c43a955327a6068400286630cee4d0c3018ce9300e17842ed8cb3248d00169e9803704a24064249976723f21f8c43a9553254222143f58843044a016425984b5000a180c67485ad049219ec49c93f304de1284244424999d209222d6c783201a0a142218308800b5d9c80c91f92542221424984b527a600dc12887eb10861f944178821044a073402c98132ab216b4c0485d7047e403c8288ff7050a1d2c1558309000a0f4c58945ad8b3616b47f893b92061604e01b8251039a404c14283090886415c3a598090bae001411f83d3129d602625994eab00f4fcc124576780b212cc9fd811aae73179431e492f894e24ba9e9c4a720794d0e827866f200549fe9e98b8f05ba315c901960d0e2249b4a54836f06ba0da429a929c955701b45558dd4993f0b3c1128271193d279e10081ff03861b8435e4933814600ec00d45d1892a163427584d50202224a0d3c60904d9068e261927f1266174423380f6833f130c237803b09cd06760ce81a70346067c4f341df8dba4d0a05cc33b0172077aa2fc445028a2b7a1f9d50f07e65ce205dc78b0f22273a05bd23b2ece48a2001c0bb000602da97bd45f0eae4bda415d4bd299e213a1bdc37b10555feea5e8ce9109d5fc626c8556afcf4d8ca6e877ca3f3124c8fc529d8336518a5ead29d17aa0a6c1538eaf05525f9abf7c2e30c1e09b497e8e570cb6198434093238b021c649914eb18d024d8a5eacbd505360a9c7588c472a913ac614d82a917aa12c4681954897ab0a9c154829b2fde2f5475857ef85520a6cbf5c4b109564442bf3c4b11bf15f7e2588eaea53b0a9c15482a10536511494e57db8b024d8abead77126d15f2ea229120867b0f4c19e52a3803e4a8c8ef57c58ede1f22363c6c712515efe8dc911d0cd246ea995c35f26555ef681a80fd1ed11f7e33491448e670684661433d8d8e0cf43ef8732a6eb4dd4899561382de584a92dc39111be07cc92d46f586da11821c1cf870f95081e35f8383040e1bd2941c40d25055ee661f84b1196d5e761b0836d08b1562e3de979caafb55f4892486d8c3244921d2c41b10da0e9228fd14314d6147cac557b78dd61bb43e457b3ac460602b22c35f06de090a224c4fb01ea161a1d2c70b08360f0c1d243818702106c1e18448aa4f128ca93405586ce0152aaac6092aa919c633b8670972301b45c8529184e65ef266bc2b52c890df61be9290998f335c6634d1f851a347a8cdc6ed23355eae0268486a8ef01b47014069872601a25cbc3d7172d30063ca8c00a0eb149c83a528d90ce51da7f5c2bb1fd510c6218928c9903127c6404ce58f6a3392679c3eb19e539462648e50a41355ac904548584f25212bd0d1e12f414bee02892fa80ab0d7c02a4c018cc63002bbcc6eb2ef15c7601197b2a61b0504986488d89465c72425c88d10955ea625b85c6ad0f0954922471b887a5a1a21bc4370e36477415383b8af4b0ffc908579d8636117abcac42d05d1496621e9258867b0de419e431d863a0e449068660af2312bc8b2575187225d429b8d5db26e22142bc7c4b120a95e2e2558ec8af0b1b841aa51cf8cde473aba6c4b1239952de28a851716ad45c62589170916721d40e948718a6222ca0fbc28d050242d20f4c1e903ee006a422d25d108a21c298bd74d22e6164c8ba529986be4a62895d4b70a41053672d8e49029a3b32338c6710cd644aa56ed317077a0f4c56e577d82360a541498eb8a0ef2aec83b8abeaeeb14b490157718a4e137c26c9312aedb1a94c2648938a425fc4449555587560aa4aaa54998c065262bb1d4592ca9494e8fd84f89cd712bc7144e4da4a639ac0ad815f02ae3932bafc21d24da1962baed60d08dd5d6eb23924101b95c3620688e2ad5b0b04304863491c7154c9dd431d87220c744715253ae1a39ac71f81651ce51c5638a87609f8b494c28a851d1701399e73382771cd13d1e7e290049cd739ac7a396ad1d6d39aeb868e6aacab14ccb2a5757a23201b4710442f885e10b40485751885a0c4423044498f420bfc224574f81ea60b29c0c63327015cbe2a9921eadab0fd4b6a48df87220c5c22c485d90ba237ab89c38907f61162b6ac25519a95b462938558a8c7518c049487186fa21c2672c57319c95716ae284a4ad8b0aa417456bb8e32129210ec659043a1972b56c15902be3912989d4df26253f9672b801a81d303a46514ea1808a04040314e91888609ccbd44b91a6120844b5648b997223f9475088b91d215ac61e48aba97233f948744b7596ea2e42b1fc6032ad2491e9bd92029d0b27148a34db1857618f2604c1491f1636c40ad8c089b6b1d5c9234d7785763a12604cd9d181236d2605cd77301530266058c09112212c46df40df965a037c93152618a561c442ad5247ac7e35dc92349358e82) (q (ReplayFast.packedGroup 6 0x35acaec84a100da02da3f6c60327e51da6a8e8a708eab337c61792228ce3358c911464389520b4400287550236190c259867100da38e2338d229239619c41539143245646ac24887692942367c7bc8fd5078e47023b4c5af1bf236b43378441096a4c14b9b467189da0b0a321c023008a124c02c8005096648a41378671012e1da415391431f0244642d78103299a4e6c3f192a1224621d4442946f2d7212d4a72825710e6190c894810f0b6e28f23b4c023008a124c3b485af299a1fb43f287e32542378c85e4769a1ca43ec88c467184de008c0228493236216bca66939b0fca1f8c95091c7101220bc43a88852aa612d427487690b6e4744338953105664a3487b914330223f623b4c5270ed2548c7448f7d03124e9c7ec4f81a8224c9c8e44755a7de1d525dbc4412e6d1d5608d87551f020adc5db90b7222b528487396b4a1770b3c1f150b7834212cc2508c2f29d6556c1f0c5db07c12ede3aa8f81056e09bc0028493008a008c5db85af06ae4e6c3f287e3254220bc43a88852d7212d485b87ed0c864e9485d50b7a16e51bc8e150b780b212cc88d4bb780b20afc15b84b3226e46b41968bb70fd6210c8e491169f4b1674bd74f81abfa12cc7c08fa5012e38d27d2c74b1f021a2431c9715000a068425980231f4a4e6c85b8097238542de2db92cb259e541a7d2c09723593e0600281a109663e0470f8491006e0944b1a8fa51c5a380cc228dbc9f4b149c2db92cb259e136493894ea9f0300147c08cc100463e941ab939b0fd6450442191c3239244827d2d51b176e44dc3f287eb1012210c8d680372c6a472488a90b72f263e928e4c66f044a58a27c0c1a10a4e16dc96584df09b251bc967860528312ede022849323f250ec79e4755800a12cc91482b7057e117c5db90e70b8a3a444cb85af0ea93a468569129088a43f25dbcf8124520adc15f845f000a12cc74885af092247242e28df7057e12cc85684a1176d4726259946f223718a4a7550e780565344915804726120ba4a1c835d042e47ac0384e919c465c1c7128de7226e37c40dd8e909f03001425980590926011491482b7057e117c2508839006e4aecb468629021e5a643f188752aa613a4a3785c50a1a44dc7c090e722523cf42d9844501fa297a873c66f0fda327c2d990e69f0347247c0911aad6b4b6498494d32ee6066a605c62b18155a66022849323f250ec79f55f58fca019c001548592b6237a45dc029290919261679559117619223f6d4110cde1fb28e4c5b30b3a472287dc66f193d3e06a0892a1110a12d48a480232252451c337822528220a1487d8f810fca06ec19d981485a30b44afa563d80da48ecbb595fc817300a414280b8abeb129c25491b8ab630b74aff556b821e03fc4f640b982ae02e2a29d56b259d4ebe2548e2aa54f56a434d92a6a3ff1104bc14e39812e38e28dfc097237d0b4625382d123fe557c77351ff85a2001425993e71d163b646c8802306ae1f8c43a96b90bd6025c62b8ee8967f1c448ff4a73856e4eba168c4a705a23b9c00281a114e6514c88e4a73800a06842598d57233a08fc04f84a114e600dcbae85af0b7e2cfa9e9c02327350b4600284a71dce0b448ce8491023646ec88e93d32c790b460d082d081b75d941ba810b01b542b622090aca3df00ac02391ef261155ee1718266a8bb1d3430186352af617c28ffd56923fe12929e9c883105e55649e942d1823638a48dd8d57013e4474249866f23f2327c3f592a121d6210c4428609055658a425a94e5227616748de91b50e9a0b42a29cd57005649cc02392d92bfa4e146e396b3270643ac6888cd51f96060489d949b08820e8446f8986a7a749cc87552f9853e18e264ec67f19394b5e15697fea523514c2c44fdf85624f8c2f284d92a0e18ec39f89e69bab12bc81e4c9d856a1d04a994c0f895e40fa002c4ab000924d615d89350c751f3e2ba85810f9d2ffe1d482e104d12aae15493bf125f0aa4abd860324060b8cb5a96992cfa0eb40e48e570d7a198429797e6907b180c023920305c65f3c1da92d71cae196c330867b264500160028e768ceb0e7c1d0947b1f1517660b880a928b909ae33a904c831b06341354005800a20f403684b3155629c400794b90bb120f641e9229247609bca148c0f25b24c240c482cd125e48acafa8cdf17fe12a464e4cdb87423f7a64ecf8b02f604fc2118fdf1e392ffe91494290342337c05b9393247605ecafa922b29a6011c98492d9270600dc7f48c9d1ff2378433a95a90bbe07ac0f9937b2752006c66d8071094a4cd40cd881107364bc432685832ede15445fd8ffc925f00dc6ea883d181e534c023930925b248a4a14923b006e12cc49794bb1b8e049c09182c3094a4cd400d81f10c1a19340f5807108e64bc4bf185bf2e5e1f245ff9050925f4a44497422f808e08bca4d5291981e4a44914826f247604fc96c818926120b347c59231094e402c7f1822b874206ec1155291907a48a4a14977e981f20f400281a10966303cb6b85d92447480c294852b295253aa7efc0991069337eafa94d3008e00ac96c9383246233a40cd835f1ab2337a6ead6b3125d371e96c9203024e4e126e1c71f076d20f6254883c9b3f57f429395b1261120f641e803723e6413241ec037247604fc9e9922b299605ec7c58d9f008e400c7fb904f0cde4134167923b027e) (ReplayFast.packedGroup 6 0xb4423a8c410c590d2e1a5826f05a211d45558d21245209bc45c8ed30a3e183c171957b25c62ffc00b8e572f9e196c33085811d613486137922f15563bca2c3c7710b72161a555c26f05a230ec9148aaa98c709cc142905e95570b4423a8aab1d5d30ee01d8603277e1794b2693eb187618ec33d92310e221d746298754988f51148874c43a88a3aba1a5c26f05a211d41a58c430c5b18b4914806d05ba311c769868527065b7a623cc570dde49fa621c2d11883510491482dd1da6318463186851a410d2e1a58d9704de48a4779826f188248a443c82d11d4e311c72191fd2c1a3ab454c8ea8988309bc168847524522aae301826f155619f48fe95692a665d7c94395a318820a141388e9718865834b704c41988239fcb0682732dc23a0a555c60304de314c6288e87050a09c48998e9b2af6004c5554d9786960b4423a8d969df3429cad44d9784de365c98f8ef9019248a46c34d9784de48a47698d97218622e298fc26f2452180c137931f0cfa47f406495332ebe17842ed92871b06300c59f82852dc2362298fcd8d18a631447438031050a09c48998aab1d3524be901860305c631d4afb97772af624bcaf380171cae1a9435085392f9e160433040c981924b621a5d31f04de0d2c91793eb1de50d2e137805905a248a41379255007a3a9c6298ed318a23a6c2f293e30c064efc25282730c761314899871106961af4b2295b3038617542fa93d1973a0812943c36924da4a1a98fc2d104de4c7c91793d11b2e4fae2f291fca7a35524b2b8c62a63f09bc85b8d8d2462385a85bc4912bfa3b4a248c03d27c6180c9df8490819319f48fe860327665d7c06495329df337bcafe8ea69c0b19f48fe860327665d7ca998d052dc1301e9309596926b180c15d964c819f17946d840a18142033a168c4ab05a11d569f184e509ba509c2f289348c874fac047449189ce131490142d189520b442488643096611d43aa809700da4fec77c47558922190c3aa8ef50cde3aba3aac6431de6190c7578e0505a24e242478755287e5dfc2f29393180e06843218eed0b3a12d4444881d18be3b747278d77216d381616893e30eaa06843218527094a317ca834db18eae36c2271c4e3291112462488e04a60b00f498252ff8f06171206fc17909c2498406f4e458a4e12242db874f0de24c7a441c54d27c512463018755180e0b4432185e50922198c31a85e527a21fb4301978308be3a449018ce92d4614b42a58eed1106167456f449185a21d54674943f0921220e30185e52f062a6a248c2d10eaa180c32185e52f064f446038eed0b3a5e1c44184910969220e0c788831112202440e94bf1c864bfc7225787a40614b473057838576600abaac6030cf61962460c77511814b1e0368047005e0704b6b975524aa006c09692c68fdb19ec3f65503a72600f423997892a05560e30795828923124476e4e058c863812bbfc4d927c548560089214a9ab181ca6a576f8c0a5e22b4ac47527f526f626484f680df01bc913969513795daebbb883d1557180c55557658a5a4b8a12ec8a704ba3a4ab83d4a91659568e17195a32af55b5e02397ceab47395c32d4ee9894e3ba2a92c52d2a4a1534ad156b980225492b4cc33b02c2000ab42d7d9266158a62558eae85a312ac16843a587860e92b07c4eb1361577e37084e6a76f4edcaa9530589425d9a95ec1710a5a60bc2ac862b257a5492321d3052942190aaecc0a902794e9e3bb865c85a311d416846438952190a8ffc527259e5632321c07908ea0b44907847500f20b4432193052aaa4492603c4750009190e2548475000a0bac98291ff0c8658dcaaa914308824c14b1b9143008a11d400293a701fa301c0ab87e925ce06dc2d791aaa74f4e9c7bc51ff85d64c148ff86432aaa3f528ffc475000a0bac98286432aaa58dc8a193a71ef238cc8d580ff0b5e47fc40a880930c64b62aaad637006e12cca1893e30bca0af4663854f0aa64ed437586ed2f3a18f430187cb0d29190e23a80790c8554ee31d874d0d29218613880292bbe0cec1d08861107d2c0e1aa8b02aa5b175ca7546df8dbe56a2a8ec35b069954060149500a9df00acb5994e583020202a66d4451f5150ee0bb80332a7630643f053a7a4564c12459c8b30fc54c9ebd08dbea60b01e43aac4750ea947e615181c1031a12928e4c175286d46c6bdd94ee972b17acb4242ed85da2e5288dc6832a5943eeaf788a70a660654b0750f785765b4a778c5c708be3a444cb4de3910e210cbc3475585a21d54c354b1582be110434e4755895248c411842d1800a0b4432187551de212a40d08ef318be480c67485290a5614b477694a91cc22cb41e38e4e947b03f47254881a162393a3aac4a90c860b44002811b0eaa3bc477984b31dea28f424885af0cde5d244418881110a222441787d925422074aac91f91b2a3bb474f8b151cc2510c6f18e4f216f2edc75c4de38a5a378a778c6431db916ce2d9859d1de13e0630482a93005378e0b995548eab046c76e8ef327721d542598ef5147b025c757475589223bd43379749110620bcaac8e9e8c870b4432184a9147a001408d8de30eaa47049e98e331c7301b471c4755947a00140d084b31f0206842598a730ea93e0602c93d30ce138e6afe9429016d378e0d084b3235635345398d6399be488a51ec4a928de183c67481a10966)))) (q (q (ReplayFast.packedGroup 6 0x18dc31d867b2cfd1a76317869c960b54642394aab850e09d482f4935888e16ac5de492f892a214234ed50d113a011c01892030bb624bc904869c925f180c901950d2ad25d7c38c94db295e14e244ec0312ed51f6eb2295b327a11dd6329808e8e1f0d8437597d11a8e2f4c906827516e91c2e32985811d251b1629c833f0d3b133400d462d926a17ae9dd93e288f71dd43b785c0869702940518538845f120c25242078f5a1c3a08ed5bb0c6903cebaf863481930d2c16880c9023a03cc7798041231d03ce0798ef30066020c04093832e7a427cb15822f224a46e484f813f228617ac103934f209a450c7ea90f308f64702103d143027e58e43af820720aa43e47ed91b308825e84409869c8bd738ac6f58dd31b7e0e84993847b10be38bcafd934f1c7508beb9e91430066020c161962b01024b64a69972319aa08bc6818ce7196e5e749ac8c9288f7164cbd74249ae8657f498494d32e7a0b9411782c2823b032423a811d05d601b416e80f30d0a023c9c18091001e00fc0c48ef3241e5a2c0418081097e123c159813f0b1606040ca8127094a182c2ff865f2d121ed4192822308f617ac12480fd202117ae78e8f311ed24f4c7bb447b9ba65d5c9e18e2e823b03240798ef3023a11ecb11823f023644947198f79044a043c476810101fa40d223dd229247638cc7bc847b269e46ac54c91c088f746e4b1c875f040e4732124c2492069081e8a1928f26a50476afe849f2d7a4c1c8f740f385a2463a064c34b0d8a0324391862d056e3102064c60308ea032423d83d1240657dc2f5867d2706478c9d9962b091e162c079823f0fb61e0c9ae934f248a120c2ff865919ca1ec43d6811d129e24fc49e894d0e160f0c103411d90560474a2297cb299a445c449d845200504766e88e1f1b7a0474716482bac6243f23edd3b30cfa180c72185c11a0a5d7a079d62b00664b6402394d30aea0cfc07945eb88f60f44afb92030192180c1688475226617ac11f87cf27161f6c33d935d2ebe51644158633112618cc1e895f708ea180cbaf945905a244cc4a7893f078624f2449d71318b520ae3b887190066021c0b4853909ba4d0a3edd1330c06117c0d18b050c5e18cc9438b3916361f6a0d1c1a322651f3e6238e148bd70f4490180330c06011cafe930925b2534c95f82e52c5617ac33d9569293608f446f835f07321f3c0cd45ebac560f4498482cd0066011c95f94d305a244ccafb84750fb6198c2f547dba406180cab48e432ebe58349b145eba21e43647de9733204d11ee0648c41007617ac23d87cda13e0b022fac58d09d62d3223dc0c9188211d423d803b0bd619f430182a902363b9c6ca8e9f1dba01146218023092a01843f287e3113a208443a94fb03a6175c776934d0c6a512426887210e9a398477b8f8f0b4614fa2f5d2030c0619f4ab4847523fa54cc9df85db2ebe4a1c3888c5d233652bc35e96e11caa060c2648c03158655947738eb91d3e20ac73b447ba40619f401692d9008e12fc69093831a2215d42e0945d01e5032616880c9057a30ea0d1ce912f623ffa064d4010072180c23a8c410cfa55a490187db01924fac9c485e527c6334c31a84d109ba139439087110eba1af49ae81c30baa17ac2fa81a3017e07bc46f92390f9a120c0518bdd08f636447398eab1d6e3b647728441020613ac52e447b827e123c23a847b1556361c75495650b4a040c44947cd8ee216e43e6447b891e04fc0c1893321f600fc555892f0b1614fc23d889a955736047388e7503a616345dd492f925e2aac2208b3f1db6164cae68bbba83e14fa59fc5a50206297a555ceb52282169408184eb14f924be6c48d931b1e11042c984eb177502fe0e1803925f65f4c10180bf0186031c8d8482b967e1af477685350b265ebc73040c98c0619f4ab49723008e03249c18d11045d1f6e901867d0c060aec8fe80c92a665d7c2f185dd250e321c8cd96e08d8b1b14539872318811b16301834b08ea1f6c901892f0cfa48c4555882b047e365c8f19203246247d4555882b247648a49d986030cfa55a4baf846528b234140c0810f295e1b1443c898f1d06250c4a288ed0a0a342a555c67d0c060afc8fe92871c0924be1688475125e2aac73f4e838bc218cc1aa8c5a9cff480cafb882b05a244cc08d910f1c2a43647ae9027044a008c02281bb067603f4b204d979b2e56a262dcc5b129d390ead486350db259fa62dc93b079224f2555c2bd155524be01b8475057e584c49795fd27f62ab6168811b221e385486c8f5d204e3ef41128029008a06ec07e80992dba0762415d2d92476049c0c047db8c060d2c23a8c410cfa480c72187db23fa18d455682c12fde4cc41da91dd2f9e14d4415800f0e8a61b2556c6030cfa1f6c31a91fd2ad255249018e43047e1d4c3a6840302363abc6ca8ef7044a252c49f86fd0f4e253223dc87508f51f6e301867d2ad255249018e43047e11d494387db030e393460182c1155a31566218d94980719f4301975f240655a463a97ef295e47723edc67d08ea180cbaf85d71c8639fc154811b1d5e393c6ca8e9f044a00a460180450fb602647304c03a89252bc6018c5b1532315273fd5330e9a5b84b069449065e0cc41ac817f08c2103a721c5e527c6365e97486349a4320f40644c4185a23b4241ec83d05812aae9c490b709410d2e1a5826f0c5b) (q (ReplayFast.packedGroup 6 0x52441f8ceb007631c241fd2030a5214acb878d6f12f652a44488f811e763ccc571883f105e3112621c05712f6329cbba8cd51ade1f3c7de860318861fda571d2030a5214acb878d6f29522b8c3318c4e9887209c421970f0eae009c69d910f188622443318f5d06064e5c5ec4cd592f644cc1488ca700ae33543e787cd80ae335411f87cc99ab0bac43c889c994f25ecab34c5ba7522d0262bcb590f162d6a3e6c7cd126d314662d8634988b31149d24c438c7218d415485d729f64362571c60315c525ee02b897b187312ac6ca4c0398720c224bdc97b019231024bdc4ab296608f42558c032e1e068444e92030a5614a4621897a989f0c0c622c2cd2a7125ee0d08eaf29521fb45968ef71c9e3b742cd810112f64522601c4ab047a33a47764b278eae2fca571c6350eae5c3c301863727fe5fa4160489d8c0619fcab48c57240617cc29494190bc24ffa11ec4ab30d508ae3da82d280af032411e80571b8e48ecafe927304de0afc899822b294e41e2115d309059a4b640c4813f294e3ec411590c48d3b4e7c3f640579806015a2b7c04700da4e0c5718b4080af08f46228e410d3a15bc67680568adf31146278287004e2c9c2b7869d047a38f403d87ef23c2329c628950d1139329e257972098a31a7411e8d3700ad313e622823d00da12bc885456f8d3a180c2b74c458d3a08f462880569807342c34e4b278d3a329c02b469d847a01b406491011d7641e468d8d1d050e1a74bba8ce924063ec48a7852b0a5240540c78bd92e0e3d2a34ec23d01922c9a1e3c4ab1d1508f606483c700da068466f8c032bfa48ec96c93092daa0b9415f94d324e6371c622869d294e01b4691912f1f664334a4d8441074208f41c889868d3b529c0368dc719be48ecafe82bf18063114015869c988b529c0024057913a015a5a0cb410119015e30184a5188a015a1e3c3c7034222741e38d0b0342015e02b8cd4913b00c469043c78192358c00284ab034201b47528e59113a3a641e38ec119d261921e3cc4f03423e9475984a71d7e224472383c71d79358e301856f0192358a6c0cec3095e457a6b1c4ab2eea61926a3c2790fa1342e62292028adf01342b78d0b0949348624d84852eb9342eb5f849b090a52ba681c02d255d327607f8520967b08642464057809a59d4b5f849b0bb6121c02b84850986077c64e8b3c99ab013430180312cea5afc24d84a50bc2121c24284c5295e139c95891d709f2060c661c35f284531be748891298b30d7422c4c4189563b0a60fcc1f20d641cc139905c983f307c85f827121f9307e13c828521652f4e5728b26809300b4ab080488d8b1b1429c84c918b12eee791828b1e492b9e1488ae6967b493403b823d06be13e2593d85f1d752b9e14390fc823b180cab484a52c1a0472572c4a709563afa34ed203008e4fd404693830d3a4d34bcf8d17019a006c7f2807103960cfc11e839907221ac42c085752eaa44a44718e91172625ac5df4ae3808e34441af8d59047a012a08ec52f023a11ca558c44526192ab62cf9726911f138497b470f80762c12064c0c90c0651bc387483d804e0094794470f8e1e0bac43c84750cfe0b74a7992030c062eec3f686352fce151c21e95ad08e51c3e44792310e1e180ca3780c88e1f0324387943f111d1c3e38782d1019220f4bba8e5a907b0b443878e49019239bc7678c511d4e223c0c794bf028247844098cd51079223e44780c8954f110447b488faeea1c3c1688475111e33f47538cf11ac5223e38782d108ea223c6208aa7198633149114aa7954e180c387888f188251bc1688475240614ac660913315c60edc1128aad22ea3eec86b8495074208fc2508b26955b11d4168888f0e1e3104553860328de33045718225240614ac1db91330a5213dc556817700660cd411f84a119ce2ac459e84eb1f6d0cd619a832f06ce0d64b364ab188ea2b941d08ab1028a32a49114ae588ea2b92556c88f154e2ab2572ccdd24452b8e6108c1f24452a9e3878c411547180c17194352bed223e3878cdf188120f6b9f8ed68e1f2f4c44780c900f20b443018047240651bc296852b107a00bcb91940119aa1c3c8998aa7076e068c22f93e32d1a17142a3854915be2b9456c8ae30f364cf241ec88f0192480c295852d0a52180ca3782d108ea13dc41e8ca9194e409481084eb006252a423987ed165a37846b6902d1e26165c0a48ae6907b2f4c1688475111e0324901811b050e14ac2948d03107a34842478d3d1a7652a495b483d80f2480c295852d0a52180c6378d311f6e342c018889d2952050c0c79133107a434c1d093b515453486901852d05a213ac2cc94911f79342e6378d311f6e22440c78bd91ead340e301946f05a2461a66ac7ed0cf617742f1963e8e1f480c29585290c061d5c15d9783127218e4af487750e1d223e5e982d11c2a223c14380c905a211d4301804509424aec67394110fca1f8ca3787f110ea480c8ef852d02923352673c49522ed3356aa98f5709d63d6a447c2d1111e5a546ee4cb781ee13f2447c0c905a211d4301888f27f642247948a9928de4232649cc7318e21af2447c88f0191316e9a687112a31311e2cc931698770eac0c34c039b8e53ba064c2d1019245fa5e9c2d1221d032630b84af01912eee33f82dd0c0655a462b960d29624a1c936836f06ba4a7258dc603277e) (ReplayFast.packedGroup 6 0x1eaa4b5c98712d529ce301956e936b1c4431648118c623e240ff47ab8e22180c2528055279255a4316874519a6482c9f147a59022006a17ac7a50f562f32179c2f515c22ae41798ad085eb26d417b82f5156526d655782ff159d25c64b88aec93135a5c4c48bef0f4e2f024c4c7a10f3e1e645df498795ba2b4c56b83c315a902eeb6680bb1a52266a4c1c94f24962532225c9111242248c225891292f72d944da8b5692e710f4bf3497195f22bec57b496ba266451c2d38938907f1b9441f43d583260f5249ccb9312d62fbc3c58bbe918b1bc446248618256129241fc67f228d1fb6051940302751946029865111a519febf996cc8ca319fc30195390ca2123472884a48fc34e2402a43cfa7e201521e2c3cf078a56ba1e7c971079e261a2e9c7e10ba62ec23f0c7e107a60f245d647e197320f0c5cf47cd9332266c3c6899e8dcb25cc4c183c307a625c2362c1c1054a081233fc05527e2334c30195692792314233ac5e500a919c61e58acd2d622af22f9c793247e2fa43c88bbc877f2b6c56283bf15bd05967b98e5302ca3baa23ec47d16e62e5c5d083c5175d0a76667829d17f630043cc8bce88ff569caf692ee88fb10fcb7a8b72834b16746e64057a882015602b80551885021e3df87b52ebe55c202bc7cd010e330402b411d93121f8202bc7cd006e01548998057010e04743e7823f240614a42958603283a5c3c5518ceb0fc252a46e187ed2b52068c22f8de109be0d54928411d85d621e42f940afa77e2c0a043c05700aa38540d287cd010e55041e8805500ae20fc3e7823f2406014c64b847d015e170c08e8465021e164490c8a11168e5e9ca5b9020834b1f3404380372c2504769e7937f2b51021e0d2883f00a61f3464b803700aa015c3e7823f010e04740d1845f127d021e3e695f700a6480c02a86c50b7e1c64388847f010d06963e692030a6a14dc299805500ae20fc3e7823f00a65c3c64b897b215219ecbd480878346117c2c88b3280ab1f3402a8cc100ae03243e68055010e29cc0d08aa3034a19c433a9223000a34247d28cd88ceb0154bba808703421f3402b80c91912488a338c7cd00aa015c04381a1019233bc91141a58f9a015402b808719d20684338408782361f3402a8cc10f9a015402b8087034217cc301941d19d22a8c7018e2d1b7a37dc6f48fa51ba1021e3e6805519821f3490180552e1e0684294852b010e123c85440878f9a480c3018055283a2a8c6e1970f00ae06842f9823f0a5214ac6748037295211cc3f685c51bc2021c1378675044a069233ac45f21fa44a47d491212006166ca2f41a588be069433a867f201e3fdc7c5905107421b9233ad1411fa241148e290ef1eea19dc43041a588be05dc0d2867f201e3fdc82886750dcb110c592467f8b3a3a445928c030cee1b920d2d1411fa241140d290ee8be7480c67486030cfe0adc5c7956912724f5c2f9928095c71d4c31d489d8e3e0eca02ac05502350476b8787cd240614bc43886030cf61dc432c8037295217cc953811c8aff11042ce8c028afb16fc4a3447d8f9a180c252852f10e20afc1e88037277e5c3ca548cc887b3459c7d990b11ea101563e693b100a902be01b82bf0c064efc90183d1015d01560648055094e457a02ac057107e1f3490180552892014c11f95f72e1e14bc43881a10c0600dcb06975d2b520f6435e92a71b2e11f436986e1021e19ec246845f073a2b8a1ecd20300a615fa02ac7cd2bee014c02a883f2406015c1ec823f006e1b1435087190e2216fc2d0857d08fe027c415845f0dfa38dc5c9872912d62fba2bec5bf0b4211fc22f897916663a446eb447f8c0619ec9ae931a87b31f34b878053107e480c0d080570c0614d411f803712f652c433d8b1b113a31c41ec447d88fe11f42be88110cc22adea6b801a92f3315c59940afa566556a02ac057107e1f3490180af00a608fcb8781a10c0600dc4bc97472c1a14bcad48ab7023a139c087867b0dc21b4c22f839d15c6123402a857d1022086c3304ae3ae8e5c3c2fc865120192ade3e681a12e1e25e4b0688712406014c953857f97c615fc46949798f9a02bcafb803712f116862d0858f1a1d25e6029938311a62d0419f93a89237243c48d81d512150f6631795a90b2216f427386e112f102be3e68057107e2fcc11f867b0cc6480c29a85370a66068430180532e1e52c42e195a910724eec247889d0b2212d444292a1156e31c427386e107b202bc5ac43d9a88a2b8a057c45f1666000458f8e9107b202ba638c0370a6a14dc29992a706962f8c8eb8cc324a52ade7788ab7189f51148014c45806605a40434bf38f9a06844bd4ae3a23a43f40b28f3e92f7180cab492030a6a00dca5884730c6a1b64273816912f526e6253809e92f325e44a381d5137125eeab494030be617540098080913b049c46945a98b52373a41fca730f9b25ec41f8e87194e5dd466287330f9a22740a488911e51227665387cd0eae25ec02b889d019220fc83c87cf24063a1c6ee906d003e33143998bf300f6485c57147cd92f6015c44e80c9107e41e465387cf1d0e41b4899828b0f99227641f897b019241e46538733113920fe4bd883f188703248a8495792a625541de8956907f25ec7688ca719aa1d5c6b7970f240620fc5f9c26f19322fca41fcca700ae33546b7897b0f9e009cbba8c4300f6))) (q (ReplayFast.packedGroup 6 0x12c0cd489d8ec2487c9c8479f85d621e415893930bca5dfca1246cfab8e5c122f5d08522620cec7aa45bd8d9e1e0c44e85eb0b7a18cc91445bd806e11cc2a685bc8bd701543c186cf250a248c2f58767139917ae44e82d100aa1b3c2f5890f0a9a59d48b645eb913a015436789230bd6243c2a693e3047e449c3cf894a913b248c44e4957ad5a18f2367c05512461e0c36785ef07ad0f3e3c18beb0cd60f3c3c2885317d1248e2f580550f1d1de62f086348bd71de43b385ea92431794b7346cf8f060154b4992190d9e1c1437e968d2b5611ac1af835d0d4a003c25084f91147207c246466b8f062fb4bd19285114517ae335878300aa17ac94289cc8bd70154335878312422734bd185ea9243552c4e643cf8f060f3a487c05510210f3e1e788a3aa9626223bcc05527ce1de244ec59b137520462558ee88f53129c8b1477989563bd22f7c5ef2d761de23c9cb35231a2d8a3c7c811113a443a3a9cfc50ea517ce3c985f30f1e1ea43cb8bfc8f1f17cc3c98bcb0f1e2f1a44ec66d23212186251852b0a5257a431a4849931a272c1e4897e908b0ac4b9c48118cee19ac89347e1913a53a23e8d69327c51d063d087408f570b9c9d347a795ce2eea365c70b1c71176629485d887e705cc1f9437b8d960dea3cfd4451c690c5e18b925a86f330cc1bc44c18d661302265c01109951b5690c86d48eab157c62344938926339a385d55f19bd1b3630492bc83bf1bc40ef418d89460632177c49505dd0bb628282ec82a741640a940f386ca03ca357c52f28e119ee307957a86fb100cac540eb8d9a0df2034c0eb00d1015e29780568ceb1774bb7462d8c961a04329932301210dde01e83768c230dac35745fb807232fa2f1d7cd0bf50de60bc8db486530de419444f18946228a260c6a92df112462d796a687ff0154a09431d87922112177c0211d410bb636684c083df16dc67041538c2e43a2079c36f1f410326ae1861080df09f43e84057814e13c202ac0c900ae054c079806f0c06015433d867525361d2c5e9406f80de032402b815301e6015430193e3007a179490187110a8e18b49dd81ef0c620ffc1028e57063907be31881ff07fe2042037c06f0192015c0a980f300aa4f8cb49920310e233a431693bb0c621e9c248870b0eaa171c2258d2c830b0d841b8824280df032402b815301e6015430193e328fa01540c280c900ae4e249f1966f0b7a16440379157094e452a0c2c6750192015c0a980f300aa180c0c2863103fe33e472b81ef0e7e1d5c596950306c257820f7c0550192015c0a980f3030a18c433a803d1636032402b805502a603cc0c2863127c619d40ff86db0c0643dca9584e683c70bbc1768b32830b032402b815301e601549f192030e22151c31641538342346a079c0570c06078c079860302a60154ac786750c760aec22f415383c6015c301815301e719ec3b880f282a7078c02a86030f4e19d4b4e85e3008e500467497410b8e054c91394490c7621c490183b9057607bc38581831caa25aa0a9c1e319d21e9c2e380472e820154a0085e30c0619d4b4e802f00ae0324a24863b10e2480c1dc82bb0a5e1c2c0c18e5527c65a4c3c8815312e234b20a9c1e92fa654640a98185130e44ba3c8d215018e577a3bac00520291946be9948e83c7078c33d85e38c0619d431a41e38ca201543d380570192180c3d58047240614ac2f18635011e49a469195028097011c0468d11005e0d7c1b98d592752078c02545e38bba178c317963e8ca3015430186510f4e1e4402b80550192180c33a87ab0576011c2e1859108be4f8c31a87752d2624e43cf47cda42a2f723d5c6751f1913fe4b189650f0a259a265c4cb09fd1e9e02b84a10fc11e7ebc591548f330d042084795a50e5f9cbaf4791ab1e015227fc0f709fd015e9a2805500ae5c3c9c9805500ae4f24923405780aa4fc402b4753944e2e245bf474185fa44a217ccbbd170e0be45aa45eb936a17ac3d087a7139d17ae4cd87991339015e2f5805500ae0aec9e486030cea18dc31d82350ea61d04a25970f0d791b56937922703fd07ee1a081ed03f64eaa17ac9bf136a1e7c17a46518bca5a722f5c5eb00aa015c15d93c90c06480cb8785350a6e334ca0195e915c517ae02a80570576180c33a863b0e82255c901444ba6965fcc69287a913a10f5e4e489cd0f0a272a1e7cbed17d61e2c5de405780aa179402b8055006a0af458d4237878244ca109c999131a0f0c4e5405780aa17941e7805682cb00bc11b838d00e1015e3d580570e2217ac02a40bb8f9a02ec3d3879513a102ee4e487911399015e328860302ca0614430865102ca061402b87ab0daa489cad9922d00aa180c31d860303de47ec37297e70176451a0b2c84900ae1eac36a9227245a194402a861702ca02ec490821302a631bc2254165a28e05941eb8913124607bc1e9890e8427489cad9922d00aa084c09c95452dd65f9c0f780bb0dca451a1ebd14702ca244c49183d71219084e02a86030c7656cc91681ef24061b9409797db228e084c95680ba936b272c4e4879d13311b5602b86510f56015436a89b49243194c92b94588dab117c726818712263a44807881112460f4c48786d512421e7482849b58f5601544da8848955f44742578eae95474cac8ed49578a7213149f147ab80aa4fc43d543c5878a255a3d5ca730cf6) (q (ReplayFast.packedGroup 6 0x2a1c5ef851717d1115e440970f0a5a1294a8396c90c0e2c9c3a58689023639dc7278eb902060cec5d0835b08ae1f843c087c92c8e293c52183c314812e86b8780532de12e5626f84d92a0e50642ed93f297272c9cb8780530076138459688910bc2176ca0c80a500362e4c5ca4b27ae1e4ae45d0829f164d2fae01e82331fbd165676e85951dd92f8e2558ef30af3149c252970f2a0e1814293970f00a654e44698655091a13bc2bc94190ea21552462c4ab1dcd122e378848a8b7b198c2598eed0b7a3bda440ce771cc2220477645b38c762314a13459d8b3a16cc2d790468b6716748d3459b8b6639d42cd8e7c97a710cc3f04ab7895e361a240c03701024fd49c19623156e006c0558d1709012ec6914973d0585030e01b80d5018656a42f8801a975b591427c4ab7839617c477c46d78dae4d324c4c4192cb5233e469953900a615d4ba78988867f2adc5e09773094a0da419f8483119d26b602988d9034e2ec40cd8369175a0cfe95884f9003613749f1833e8ddf26b437781011e192f06bb980532e1e2f025cbc0372d4a0aac30492b9277e4f020b4c0372c2605a465e8b96979b182415492b92df6536ca9d4bcbab6650e21dac29d2251069e95c83b51ca251940d34ab78076181c30286552a3212349f192b1156d2f06b5597c106ba1234958821a83930aac0e44b8f806e0204469805314e254c49078b8e97432e846454b9380a65c3c5c982b10bca2d8c1a296fc977f182497c4b8fa51a048c5c7801a9607234c0298bbe8e3b1c745814bbf97622d02564d7bd02062b225ddd5470caa08ba5dbc4b11ce12dfe2f08b7e97630dbc07a8bad891a17f440f822e974357acac84b9982624ae25cbd2d50146014c499803b165e123491284dd09f20dac0c8947902692e5601d934d0be22484b7980dc97270d7c1ae96c0971f014ca9c88d305ae0644b604b8b822e18520e4c0370c124efc25294df0a5e063400b81c9118a1af25c4c1c904cd2e1e26e947296ff509ca584b738076528a5b2c7112e5e4924ad44b63a7c61794b804b1f856e52e4042803303012c6eae884a300852c0e38f84a4886f011ca42843700e10976023819504ba340a57dc28b051a3b4a57cc04724e652eca689309247653bc174943926be085c05e4af7894e4472576c4a705a2457a572c28b051e450a571c35524fa0d341c486a129f12b8600d8add8d6e072a56dc2d109523b1234bc69700aa1a52569c4ab15a52b5e1688ae495ab19bc8b647a5890e581c3d24ad385a23b0a568c4af22392ace55981f522492b3e27588ac956707d4254910e937f4c2cb0c424d82ae09324d6c1030ddf40046f880fd1e79122e377848a930f00c4596944309c205b4051947e903b12a46e547558b322eda2b4c5992eb109ae5ca856883eb09ac4d6849103e9158e168916089230b448b5426ba94e2acc01b8acf135a34fc0fa8987157a167440e957f04d635ac8e68e332356040c3aa951b199a2cb4270826f1faa175c2b1818f137e046c2488001004605143f2914310425924a7d90f28eab00dc8d58e33020635ac2ce810f1ef242c47ea96350a5a4b8c444823f137e0b0c3aa8a1091135074305852d25c658dc9c99303263a176240ecd3f1c665c3c55e84b51112207456889bf235656e48264ad1ac6e450c56884e10ac52b468d5904d176e3de2567c9ad046207d2566cdad1c4203fc6e94ac982023c7255ed1ab092e38ca55cc0532d565f04bda8f828b3b16542ce9034956726b477984ab03e927462028134939f05fc60b49bfa88a38ca4d6c4a903e9269e34f915c84a7094c62d495b82363dbc19d913a8b1f50f496d41a58b1e0692424d49701c51d563a78d6d2d6d19ee26197aa8a432edc0129579102907d60fa918e8927422c19d8f58890356a4136c6a525c907d64c3985103ea1484ada8d3b1a7a409c70a826d09a25ca426c84df09c24c0c7ae852d100e3ef2136ce15204e45dc08185991a7a34ec24980372b52556c2eb953d04da4e4cb1b85df26ee44cc9bd90d92f5e4c0c2ec8fbc84db123c70a87cf0236000414480230fca2084a7d81db21b206e433d82e30c1e12041364521a04e61440fa85212456043c4df89028ac74e4cad485df26f600dc0bb9225281e301a290c755130d124e250955b09a20c5c8138e1522a214848bb43179c2a124c8a841f5b0a2261c18b8563009a126cb5f9675090e07d45d14563ab6a45dc8a884eb204e166469e8d3b006e4b6412494971eba26b445685bf29963ef218bd4a7062d10de4ad92f0862f614401b8987062e59bc91d92290eaa26c42a9854f02f6532c4dd91330ac6158449889cd086e10f4424971304250c5e01b95a9247648a44d3826f0eaa48ac0bd9133062e26642208775204213ac4e789b0862f0c5c99591db008e01c23aac5bf0eaa26ea4c4c4a50caa12323aac7551312408a4e7c4f70d4a1adc2f480ed09fa0d7c07b870303d62e2c28b8a2a90ff07c49af4237881e08da090c12110fd14860e984eb10f6226408185990a4127260ab8efa937f5e9c6d389b581fe5e9c707499d81ea5b5a265c019099526263aa858d20411206252865d0cb610dc24081338266006a4c3cac92381172641c955b19ee17249d14971895a40ea0efc11703bd25aebb9946292cf461c56484ab1ddd259607e89029247591c9208202921f4b64afe94d32942) (ReplayFast.packedGroup 6 0x4bfc5aa43c782d208c4058806500d651bc1e39637157a450cabf90f32356472c8268de32e910f1e11880b100ca01ac17584b311aa511411f957f0d262cb41e34231816208c21e3cac9021e285a181ce3d02fe23a211ec2eb11720b14a2293d882d30c0c058c0532e1e01940d0806b05d612cc02a823d016200dc1e38cc70bca4f8c15e8169279e429c1e2848d09862eb44f343c780d60bac2598055006e44f4029970f078e03bc24692b1079a541c26c84a509f23944bb98092879b00dc029801b2e1e56a42559409079a17c2077d70f023a00dc0298219003615e4ad4950701de12922bcc037227a5c3ca04921b27be0f360b8859a878f129c03582eb047e5114259805502d216fc1e385a1021e284419fc33f0206040478f433f9ed603f481b4169806e014cb8783d102d20cfc4d640b1847a12cc02a806500d60bac058803d15710f1659791d90bfa080c100835d0dc20aec1a840b1847a01940d0806b05d608fca2284b300aa014c1e6808d2a723444be196ab2ee62f040cd835d2de600ec23396c9069a1164476894305821f8449d83c5016224dc3d394fe895711cca6c801a879b12cc2df85a1128d08f611e9231047a00dc25980552e1e01940d0806b05d6511411f84a7079a12ac2bc946f04a2047427895070186043c2db869508be2d245908a17166a02c48568f1e8af34684adc9040895712cc02a86630cee473c8dd8b9525950f36a22803709660154175866f078e51bc2938251023a13c4a8380c30b6e56a434a968d08be501caeb8b5f16422cd45b083dd2a210f1e33783c7193e3f8cadc9096878f4384adc8ff2847b12cc02a806b03420bac1e381dd04790f1e259805500ca06842bc88110af201ac33784a7079a327c1e343cd89563a72099d2cf2ee1019609992ed079a04cc03582eb288a08fc2e4848f0b2a15f4383859d096a48ac4428ac900c91c1e01b964900d6165417584b310e651bc564810f0c1e1a4c50b457d80d60f34175823f0af916562ca85a88afb511425987070b3a15f2383c2eb09661654029894b27ea1a4a2cac6630cee55fcb4791cc879b04cc0d0970f0ac604ccb87923125720aac0e280530c1212cc02a8247034201ac1759445047e2e5c01b93bf0136120c2df85a10bfa2c3424684c909f214e41af87070e221c7c38c870316b22cac5ad897b16ae0f34212925d0d7e217204dd70f00aa2f3404d413382660c0e2558ef2834f0baca22969082670684255806b0966015456d860905d65c3c02984a5026661ac9dc852b0a5252a47c083ff04de069ca5994450606210c443859509692b6e3378ef4834f0b340d388d8826757940e0803d0266539a2d4c2eb0966198c33b81f4834b06942d48e2695a732f4b0f4aad828630224e5c2a91fba3e0203ec0532e1e01f4a9c88d32d563444a718d1706ba1c4a4ddc21128c51b1615295e524ae521c36281c508662e724c6c19511a525fe3a3931292d7053c60448cf8e961a245df414b9b4635fc0a58d7c8dbf53540ca88630a66260404892b929191b0e0bb8c0b2a3516be01c92570d8a0d1436144578a5a05c4a6596b90ab107260ab8aac81a3014c4698b4101ea2cf49d4406b81a201ac2538df30392115c2d746c9abf2427a2d7c06b01a2376c2538df3039200dc43c84a91bf250ec12880c301a201ac2538df30392371443c943b1b4200dc12890fd067637c4087934088af555489a40d180d60344259805509524492068c1c900d6115c06895552c6e00dc25986932afa199c43984a91592043c80285af2231199e3498ab30f065a342f785c508be17ca2d7c58f0b5e3a322c7c45f1d22298a068c58f05a241ac6778005006e440c254910704a2047487e80c31e72043c068458f806e5c3c254912504a20474061810f21fa3cfc08d900301a2445a2b1c03704a218241558b9725724efc740818c88af01ac57b41ddae1e014c9c9803d287e17949f1977f2a0e50641ff84a52fa60a94077d09d06be0dac077896a839301acb14409b972e0722035c457094e01ac2b1858f241e12a404d866681a30cec9a0409b806e0344061810f03ba1b7c364809a8dbf00dc06894768d930cec9a093e71c411b1e13e811a8ccf12a4364458f88ae129c035922b0ac74f9c9d7445780d630e21dec16d0b1d01ae253845700d60ef42598055006e12a4333856301a2450c1688f5329423ed4a988a71241e433c01f88bb2105199e259805505a248ac8b043bdac1201ae22b84a700d654c42599229006e483c9f382b30952450c1de922b299600141688f53219e420c7da85a7ae3a4fe48f443bda7ce46fc8b040c386aa137c36f406b88ae129c46995392452483c9f3923b05660c34b6a80c32456043c2548ac9228623dc47a904d07860ef4222890711e601ac1aa40c3a47654e4914830f11a65b5418682b3171e4f9c90782d700a654c45b28b03190602b45c380c3119e46e433389bb131a272caca899912fe169c36348c58046008479848818046008479544578956115c25980552c122b6a367c33b1439115e22b8ad28b7b074c275912a88af129c46284a90956115a2cdc8d906de5d8222bc8792e1e3bcc22b9393287e5dfc3cf82b10bca2facb7e8d7706a1115eb878be30b362e4c08784568b37162c2cd874b0d122e5436744579dba5c3c25988810a5a1294a8384570b8a16f4625956d2cba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1784272934c9b8738a424a915e9b7f57d40314db7895a3bca6dac4af096536b640e8c1e9b4f12bc2588c1e9b1b12b466e4d6f89b24c426b1c4b119d93516258916a9a8312c464b4d3f89623de262cc4b1193127262588c528db705c467086db139110b62168c588db70d5436d86e12e7526d668789b517c534f607f89c88d9f03fc3674d3b8d0e230a5f0c36f0bfa2f8269cd581022934de14e8d3588fa451a699c5bb302d34c62d889469a5b3b0c24a8d949a5716d4b684afbaab6153c91d447188e21612002c00515f50c5e0028316846f001411b4493800a124a4dac0051369318e0028c628f9f00143e7483d800a20f20d1c00503452ba60028ae8992700146494aab800a2aaa694c00526653496002937483ef00140fb414d800a0532691c0051cbd348600290ec81970014065409d800a027216dc00505b53476002970a9a370014b924d0f800a5e9a685c0052e053426002971a9a07001499c4cf9800a4cf2678c005232933be0029190984300146104c8d800a3232676c0051a81339e0028d3499c300148994cdf800a3b5266ec0051da533660028eca99ab00148154ccf800a3632666c0051cdd33260028e5a998b001474d4cc3800a3b5a660c0051eb932fe0028d449953001469c4ca7800a34c264ec00519513266002918e992f001470b4c89800a4242642c00522a531ce00290da98e300148c44c5b800a465a62bc0052051314e0028f5e98a300148884c47800a45e2621c00522113106002910a987300146784c33800a3b3260fc0052301305e0028d32981700148b94c09800a45fa603c0052309300e002917c980300147674bfd800a40925fdc00522e92fce0028e1297df00147994bed800a3d6a5f5c0051ec12fa60028f5897c700146d34bdf800a39225e6c0051ec52f060028c72977f00147894bad800a3cea5d1c0051ead2e86002918a972f001470c4b95800a460a5c9c00523312e1e002910c96c300147de4b55800a40b259ec00520452cd60029020965700148bd4b27800a3372581c0051e012bde0028f9c95db00147df4adb800a3f0256bc0051f292b560028fb8957b00147e14ab9800a36da540c0051f61295e0028fa29373001488749ad800a38524cec00522ed252e002918691cf001481348bf800a464a444c0051a79221e00290d2910b00146f2485d800a42d2408c00521a91ea600290c48f4f001486b47a5800a43623b5c00521bd1c1e0028fee8d2b001486e467b800a453a33bc0051e9519be0028e068cd7001483c4667800a454231dc0051d7517ae0028d1c8b9300148aa45a9800a42222d0c0051c2116760028e0e8b2b00146f7458f800a42322bfc00520d915f600290948af300147f04563800a417a278c005211512d60028f288967001474344ab800a424a254c0051989129e0028ea6892f00147684491800a314a245c5970ece19aa0efd0a703bd121e01b88bf247511c692c858287b3209c64243cdb0923e2a1e3c1af2d8602ca1dbd575150103be2408180800b0014a5384a9096603bc02a8490809b4b14018804d0936121c07283b709f2267410c43b7893609b433d8470860f013424d848b00625d9c5d142d1832a4a44744425191ce1daa118c4d5193907766cf90e6838b1a249f940ef85a203ba0d2c047011a0664047943930b60ba20d0d5ab2a0e18ea08ed42106aa137cad540ef834a0684077800524e63102077c005023a06840779115188106960d084a922d50686002811d0062126c026949f2d7e026e04d913c823b2bb4a53800481df01b400240af89f23944bf8409b99ee1e9490d9600800b12a4002406b800203f47a64065822e139c30a952a800b0b4400280651c15001603282d122d601ac168806505d612cc02a809b0342001469580372aaa04741289085018644c42f58225050a2b54a75823f1642575c31780ae800b068404d806b05a2019417584b30cde53ac01b955504a2511411f81a5183e575c002849701dd001616882eb183e19bca378005038a327c839857f20fd071616890bf0afe432a0d2c03705a21824155946f2a3658d41ec800483430b440328c4081370b4403284b300aa1ea404d923101360194035866f05a200dc253907d193e47cc86440efa0f6327c86340b1807e023204dc06515ad01f632a84a480cb0194719823100a65c3c03281a100d60bac2598055006e01f40ee8563013644f4077848d25620f3426c84f92ee63f3204dc06b05d612cc02a970f00fa158c0ee811d006e094406194d50a4e51bc27895070b6e56a491a845f2dda501c0b883b708fa380a03ec4b300aa01ac175809b006e014cb87923b2a7234449148bc12dda01f4ad4409b89660154058803700a65c3c03582eb2462182415592b9172e026c0e293bf034a16fc241913d0bfa123c24684b50992394444384f90a72024c421835f0e221c6416687030c721a543e5843f13720c1a118c065187105a6bb98b40816301ac3378e3480cb019403581a12e1e02c40b48231078e12acb1b8889228615e42ce91c121e64134bd78fd48af305a411883c703425c3c255888900ca58dc9b29393016201ac17584b310e6589c564810f09de122434b97c70b1e108c52b44ab816205a4118806500d60bac05b43c782d200dc11880b100d60bac25983c70b3a12acb1b8666895701ac2d482eb0966511411f869303ea) (ReplayFast.packedGroup 6 0x552c94297a316ae2d643ce8b329ec71a1c7b14f958cda5cc27b1c6090552590a5c4d31117121af2799c28b04fe2172750c76f28553a6e01396689cb712bc78b4e27aca2439414a90609c2f5a8c7994dc7895e389a5e8c59f17a133c63498ab289831a842604cbdaa0e5c22645c4b1235531166708c73052e3312606c2d3064a43f2407c80f19c10c261848c08824304840e94b9f87760e849b289de8ff733c404b8c8486130c243fd8b9f27ce371c04b8ea0973f2e3c64181cf19c22e3c5cf815f11a606249f39531241e12b408fcc7315da32241d0811f23d12e7e9f38e5a9733613c66e4af9ab222e64645482f99be025c31d466f80da2e5c04b866e8673335404b877482c72ff45d083390cf505460b181511605208613f827909650c261848c0887a322ac3f243c58516576a184c99d078a26e418484af07a254d424b43d186120f44257810f11ce26d4410882f2762337c6628303059e06544c088f112de5d2a417c3d111ce26d40878e9a904326d40878609181a0aa474d92b90a6614bc1818037277e139cad4846d29b65c3c250481b95ee479456b43d186120f443fdc4af092d0c2618483c5895a3262184c9b9095e338447385a508820c241e284972bfa00ac57c9385246210dc2df8e41173e330419d811a878b0c2447383c5021e26d49fd881a878b014c473830919c2057c4da8f63021e11042d281b7102e225c01b881b0bca4e249f1848f09a2429c1e287fa90371f3ca52430999c2239c22085a5095e0c2401684972bfa2be491d85bf086e265a184ccef11ce12bc24b89ad19c22c540818815102e20bc950830904de0a146228cbd0c1247e408d43098206338458a88172542206c4218815105e20842208309197b385ca1882bd0bca4e249f180d5091e5bfc0ff43098c120aac65e91f9023608940ec8009004608940ed93cd06113e360808bbe9f132bdc00591f69157019c41788aa9f071fcc7b9d2a10ffa530a362cc0b095e33622d7cdc5165a176ca024039a7c6179401e8feb054a07046e580390b5e013c3624f6b9c424f9c6c74ad5895a2b527b1cce1030e1104489935b11d139fe02a8e7e9c5f180cab494b0985330a46158b7f1c5d3d8609586e49ebf12bc8ce4f5d80aa311a7add4451c3d3d66257919e9eaf12b48d14f55895a13c27a6c4af013d147e256915e876f0edc28f4ebf895a3afa6dbcdb71dcd3d2e2578f6e9e7b326c8004ddd9bba3bca79dc4ad23393ce62568f649e6718d4798c67d0c061e52427c3f7109e3842794c33b17493c96b4992192b513c7e331867315653c4e25688109e032a643354efb8e4e1cbc6034ef9928e253428985090a3a250c4a296cf11d93bc62568ee69dd712c46674ee99cfe307a772d32528393b6682084ad20a53b5ea8c908e9d9b3b3480b4ed5895a39ca769c4ad20793b466ea8e769d9f12bc73b4ecd895a406a72fce5f2079375e6eb81011e413b2e1418fe89d83192c74c85832eda130ca3a4ebb9d6a060a28cc6030a313ad633e86031c1e103431a4aa58d165b6a0d4c4c50ef106760ce89d503522a92758c52d2572129427192f68ef356ec3bc84e69d53117c3724065a14e01920d4c0fb035a06a2753c2eb0d2656d44814ea582be169407f84d50dc53a862568cf09d3f060c72a89129d3b009c03d4277851e09dc6624dad9cfe36b2498c02d02160e64038492b91ee26542828992924f24c449382ff12552c06229839c95530ef419649fb9d3a316a0d4c9fb160206a45544e9d8962330a74dc5bf11fe300e2cc85a518053a662da8527263258ba371c4410e5e1b8a74bc9c917bd176629684a50c164b8c4f385d926013a366788ba109561a54670806f15b5148e27585229d1703fc0818d7c9d0f1c4444e4b058c1a182c5824e8391aa56a25cac4ad1729396627090749b8739647194b8ba14e2e2a44cc48f2576370a291c47910f622642914c8784f631ca58dcd732c3d17ee62b84b11999178e9c9977f164e35da26dd4d50c12178ca2592972f2d0a8601d8b1b054257c4ad284db190e59140c285df24c64ad4a8c80a50bf53a062568cec9cff14ec2578e189a8335046674e6f892a406272fc4ad2099396e2568c569cb312548b54e4982aa36aa2f6d80309c617b2242c499090a11aca8396769c8f338468d95a083bf1264ae081df08dd390e0aa89c89c8350841aa86e12b5138ee48188f991f212dc47f4e39a1fe451a715c2b116c5386640e8cdc9c2f046caac87a4891718fc24541f58cc64a240fa480389aa2344401853e9c2b12b464b43db8c12537c8fd83da886f100421b41a780b2069a57cd55f15f1227601e889c860f543418342318b4a08c2114c22920ed2b365648acc8ddf016437743db854a0f6a0fac2eb03e91ad6251928089831ad4260469f8d4e1a7a569c3d115a51ce639c805481e70d740794e138a6a56fa708d49900a91c8e39180549c1f47f402a4e07ac9e0152702d3b300a937e68f180548cfb19f402a4651a57e194241fc7cb107d07ee19781fa9bdf1544a9249e789be4c7223fd76913cd0cce199847e817f1aac05f4deb807a5d9a3c8c4c70f21012e1b3804a9bcb12bc6f94de38962377625791b88267149c09947598e221d6234fc69f0d4a1a8427295969bb75a4c90c95929ba712b48e64dcf895a45aa6e6c5a31271372e10093e90409371e2568c849b8b)) (q (ReplayFast.packedGroup 6 0xc423680a106124b6405380470936039c1ea819503c1039e03680a1014e4b64184805501de1b1445c82c50936543401880472706344407381fb046e22241ba810b05730ae45128b850a2e2df215cc2b9144614445c042b98a0a140c51642378dd624c41ba41fb933605fc5618ac10a0a140c4ec9801159503be023806d24762ec4b1e80ee83c30c2402a806d0b7e13f40cd963d058a22e408ec6c5103a315c6428c7118062e0a073c0f115c213ea053d4e3023a02842df8031014e0c2402a804d01ce3564374835f25261c0a08ec0a101ef0c2460584ad1eb9039e1b780f501ee13dcb6b8adc814f028418480a72a1a0dcc02b803108e6036e4389262814f4f8c1b9836f06d60d7c050950d006201b4b3a847324da179c2df8703014e128ca3089bd2b0604743c18ab303c24cac3de87b30cc208dc073840103d60ae406d93a92b02266c4d0833281cf01b4995835f006211cc2f38703014216fca8695fd01ce05fc1fe95ec81cf0dcc1b7836b008e105c06d81fb28d6266c4d080e706671ba45fd42378e3e59620f0d675006211cca8693e30bce02842df835f0e06029c251811d06de49b41b994612b0607848db930883c354341b99461094600c423993e306d6011c3888e8724860ee4266801b28d607acaf6840f2bfa05fa08ec06d0d2e1e52053c37306d60d7c0368047094a4c0405384cf01ea024c326933515661e0c23085f281435434018806d2b5659d4199835f06d60dcc05086972d1a118408e939327c6177c9bd8237094a4c0402b81e0846f0d7c036836b08c21a5c0cb877f0b8a24b20cbc37306de0dac1af900d00ae4c4cbb9411d86be01b41b5846100625a3434b836f24da0dcca86811d046e149c80684a52ee6097c0cb80f712ed08de03686970efe17142f988be823b0d7c036836b08c20dbca868031008e015408e96d7012617c407b897703c32acc2e297e70be504761b9836f06be4ea4a4185f10d6a4b8a050c04703c24fd40f080550f060ccc1b980312b565434036804701421d3cb5b8e45156615bc1b9836f06d60d7c9c985df26f61294326860d2602024c05396e50ca10286199835f2b56011c08e80a12bd90476199836b03c21f8402a878300da4c2408e864d0cae2acc0cb92de823b01b4199835f06d6116402a83732a1a1294a0e852b0a52565c36582cb023a05f411b41e18f060ccc1b9836f006256aca86806d0c4e16dc67893e30e96176c2f0937b0ab61cec1d681e103964ea474943ad86be56ac0bc89212bd907863c1806d0c4e16dc67892732b560ccc3a583732a1a176c2f0937b0ab61cec0f0817d03223a4a0f0c78300da189c2db8cf124e656ac19993e306e654342ed85e126f61cec2c596752d920aa447d849703c259f41d680192952133c27488090eea19ec3358a810cee0a1cb024809ad9200c4236848f11ce252ca488b608e770dcca8685db0bc24dec03692b92ee5189e3c1833306e60dbc1b5835f2b56543403685cd19e2149c80680570aaa25fcbb945cd8e96571a199d4d3006256ac036804710120ccc3c186972d1a19cc046806d0f06117c0d18bc7177217345de851313391736036878308be17142bd85270c4e0a72199c80919c259d4ad5950d00da011c45f92d9066613f40cd852d130e384c2e6873b27c61d2c2ed85e1023a156c0929671165711f4bce94188e77011c4c3852d294201b41998ce12b5633c455992e31af61eec3f082c70ab611f4091946b02391736023852d294200c4ad5950d1896155c39d87470e96048c2e686bd19da12c42484333806259d4ad5950d00da065429385b72596112425285550aae4b3c2e587470bd21af419980a501e205f424481dc8667011c00d946b037e07ac19995fd02f926962cc960a93274bc494f8458901301b496c899313661a5c40481952d922aca404d2d9132613b44d98cc316aa2cac0c4819b157a149c0a18fbd0b1626942ad8179179a03fc0d8881510124ff24d2c75713493ef696c819b0a4e264c27689b30aaa1d5c4fd49b38e9e5adcb7b819a932713b40368497137201b43c1869709da54343c78cef1112239c2588c992d924f8c44896630236264c8f287a48f1f015462c46738f1e015464c8673137126a662c8496934b12c462d499b932633340a48bbe9327264c664814117bd264e0a48143160525de29384a52a4616242db865716b61dea496c5f319e124ae4c9899b0a06265247dc06d1371041e49588fb134a26cc4bb88fd020e24b247dcfbd1352144447d4fbd8a0a140c48248c7918e52fa7ddc60f28dd3ee62cc97ae9f6f11040be89129f6b0f0c1e48a429f635b24a898fa58a5a30e48324dad861201546d64fa395b6025c5404fa198a619dc02a809717d53e7600a800f01ad3856a988eea8b43168418445cfa7060b7488d96090b9e4b222d0c5a100aa385274ac05506112a5e02392d929c612041844785952e1e1454a4be78bde2f9a5ebc4992cf108ce079937d03221704119945a915313ac454941a972312dc5eb47db808e3444984802b24e62e4417496b50fb601c268fc6cd1c511f6eb15981a8d9b30246ab95488a6314c425246759a3e3a522fbcbad241e12d22eec6cd2839091633a81c30bba09142fb87db040114c6902952688931acc2988b5b0892160a5adc53129b92d6635b861528952d5e7b380fd1c3d1e7611f8c5516b6) (q (ReplayFast.packedGroup 6 0x26a08ec0ef023a23ec085972300e2267424b815b1982222405e950728de252a08ec4e100e1045eb8785ea821700bc038922b247648c42a785532bfa0a8c08b810b11f5045e91d854f2e4647fc487410b80da1a4c4ce81a5156607d42d883ce81df011c03683bb0afe03bc2b18c63021648aca5084b515ae34a4afe83a101320b0c02a84ab059e616441a410b80da15fc0778c630ac6110439984a900e212cc0ad84e10b5212d441e8521017a01ec2c5858f0fee47fca8b884309565dec64440ef80da15fc03880ef0966056c39984a909c25dc42d484b5017a163a077c06d24565284ba18d9f24e612d456b84ab0b1e2f446784029800600a4077810b09e236d40368e95176103be014804700e236b491d9229018a033443f4029808e00a49fa83088053000c01480ef0776045c1d6818700da0eec74a82c71219045e0179723008e01b403883bb270a48c40c094bb245210dc1848117134e16fc98483d5243e0ecc025948b02ca01342e940ef80da09bc077922901a503be13792550611034e79984a704e6331203bcc331d2a3632026cc03262d00a627884b500da15fc2d4830900aa3a9464440038776073400185a1061201c4036804700aa00a408b9785243e042c1618d1124520ecc1d681870ce100a6014830900aa01b40e6807703b20c2402a806d077601dc1658071009a59bc2df811c80ef01b41d840298612015403681cd077601dcba18bb1005101de18480d30b8e1dc402a8031008e01b403881cd07760eb4165807701de1b643dd921f0e2a4cc408b860d114e19640c18219293a0f02077c055039a01b41dd82cb03b20eb40239741006203bc1148183157e11044dc4229808e4abc453825d2c020ecc3588d6480ef1dc4023974100da0eec995845925e21f143df838907224cc403b92950fc219c40c390fb0305034e18480472e8200c403683bb13260c2402a950d00da01c40e683bb04521d7c36c921f0ede1c5435481172caa092469281d90596060c1df8abf01a60f02114c05500da01c40e683bb01de0e5c11483b1ae862ec2114c3bb1a4a07340ec82cb030608a21cbc8a704ba5d8a114c229157e2b14069c0d3035a2762077c06d00e207341dd97850052061c0ec82cb045100a6a5d94ac800707341dd80ef00e201b4001922b294248ec0158553010610dc01481dd1b3e0154161402987760734038978500521b9205ccba30b322fb2014c04700523a4c219968680530ec409682590035000e03884e100da01c40e683bb01720e5c16593b9000621e42538bad099a2e1c3fc91e1297e3e9452b40038172073403683bb072e0b2c30493b9133a01c40ec84d107b2055c19d802901fe000c3ff87fd0fea205c03d875518010f6603681d917be2fb40ad802700f61fd497383d8872f02e41dd81cd00e25e1403681d908720ffc2588396899b01c4268806d188613345d643ff82b60eec0e69785133a4ee430483ff175a2e1c19d85991576153c5b643ff804e056c268807b0fe61fd43fe92e707fe133607f969887ff2fb41ecc569283a2c0a05cc06d03b20eec0e680712f0a0b0421c84b1072e26740ad84d12a1a02e461c8bad10ba541c19d80ff07fe000c2eb83d9100102e626c84df07760734bc282c10872009c0ad81d909a201ec20b87f70fe60ffc41387fd0bae02e466043978776314c6288397188d10e60ec83bb17be129c66c839786761b3c2208aa316d503be21c8c971dd610e426683bb039a03bc1618c9705261674a8d810f17c6030c36740ef899a165421c8c97072e03bc3348fbb172d0e5e26684cf006e1654220859d184231240e683bb2456532c4da810f17c6030c55c833b072e290c52587f908be1f143e091e1148e293468585132ee22912267c4391a81133621c8c971c2a10e464b8293110a06ec2668ab915d2093c41887fd0962333c9158397936a0e5c5f144cd955210e464b81cd077626d40878be30db63baa21cc59d1842312402a84390a5a13343378eb1257226d45f18885285e333c126898d17e5093613c81bb00520eec72387f70fe61fd43ee87fd25ce093cc25824d073e02540c4884d0271133621c859d039a0eec2ca84cd27722fcc55489b5021e2f8c36d8157017a333a266c4391552165414281cd077626d40878be30db60cec1608be4887301545cb8c2118922ae40a284390b2a0a1422084cd110a5cd4aac90bb17e61f7419d85270fee2f8c25286c31d3a333a266c439157205140e68ab927722fcc0c7859d0b32308462492b9047e1f3c2668b6f0b5e26d447644cd9542151457e443980aa19bc9ee8ab907762214574936504f210e466782b712a910e68f487dd0fee09e40a28e9c882f01543049427197e2c9c61c91e509210eb60ad815f186507661dd8ae7050a129a0ebc68305ba29c40489321009e064ca97405daf02024a004c33b02ae00a4142822501fa076400181d70ffe00243f4805c83b303f441288270ffe1facc25800703b10cce2c994bf031e26fa141c533032a05bc25289812982024213bc103173d08de95a88e881df185c78f40bd8516166429040a78b625cda050c66d0c9101c602380310142029c077923b2b5248a496c962303d607cc00d8071024602f40c041fb850621720f0c4a704ee3372053c0a1014e042eba1830881df02841848e7f01421b32073c04700da10e4a1c8074814f) (ReplayFast.packedGroup 6 0x20409f93e701ce48c411f91f300d20eec2f086290c6618bc25284bf097a119424780872c564d9411582a325d615c42ba845f0dfa0244166821285470a8c043962b245218a4252862f097a12fc2328037010215142f091f301ce48c49f38069077617040b48417002a0144048827916de0d6c17c422b915e445c43c8cff252e08aa151c069077600dc8f980872c564d94914862f097a123c31484a5097e11940408633027e22bc9f380e7246208fc9c1975f250e49b42f8857319ca4d8c32d8cb70f620b34109911704573ea489088932209084e1158f5b12560bfc109422b84de08ac49e83c3129d08ae2318b2516720f2487183e31f8d021e9148629094a00dc040862f097e151431988af27ce039c918823f00d20eec04395692ebe33940c094b110f2263c58c964a810f01a41dd92290c52129431784bf006e02042a28181245218a42528037010218bc25f854500d20eec14181270b82105c0484069806e5acc01b93e719c243f4918808123e621ac073823f10560a8c8a386871a7612fc9758e3900d2180c90193830456021c21b876f0f5a55c42f8843903020d2c00d8089124e403c0c78fae887301a49018ce101ce0a8c8a38687097e00dc9f391f310d634ec9758603086e1eb4ab89569246220ac11f962b2962043c6368c1b184e328221bd42b2ebe1adc35184832b5210b6b1584e6810f180c043422b84561972034cce101ce0a8c8a38687097e38e42c592eb097a48c401b93e7105608fc8f9886b21fa105c047861101220b4c0348189194658ac1398e03278a44da20bc68725d634ec073803723e648a4040923127ce0f644b7808d2e960ba4bca801506da0d8c1ad89150876105c0c08dc5069e1c0c06e87c909ba18ac9214417ac5604f425194af1b2d0f66bb980891682190c09182170035039e01b91f325b24c2439c849f01cd0a8e3c18ce1245200dc040923127ce08fc41582a307b2450420b867d0c4a18c431785ef094a56a441c85492d2612dc89c913f0b1a25ea20bc3d924624f9c415823f0f06117c6068f2501760ffe21d97e687b33384918803727ce20ac11f87830102535436f8f2508be0f6425f96af181a06046e2875d053a15dc682857b11790a8e670923127ce20ac11f878321fa18fc33682a32282535422f8f2507b21e4c5378c0c87b31e0c79294d524521894318862f094a20e425b93471e5e160404842a3a7ce43f431f9231006e47cc15143cf896a2fbc64f8bea877f59641dc8435012505a60b4808e87631b7c58f43adaa521e041cbc43b01210c1e11483d7060e19043c68a92860f487454e8a3124f2294217cc34f01b90ade4bd86ff12f10a8e08d90c10142451213cc643009e066c174809084e7401c6fe8c271e85097633e8603057e0af408494210c690926a2282f9161a0bf45994229943628543208a1684332cec3c48b3883f701044338c8283eb008c0228441265201820ecc7112b350686b2e969328e905960118b1510320d5a08ec11d004a016408781571a1e0eec22089e126e651144eb411d804a016408783bb175a15fc0ab8e412259042e0128ad716062bdc07e833b001209e450e82b714ad02d601284a9096a1ccca13880728de163a012c11d0f1e047408582191c86086408e81f5061207640d0899d021627244d6807109be136401280b5004a12c403d8ced03f6059205ac0ff00e2134403687f30fea1ff497380b52b92025409b8cf0843322244d681d9061201c40d0954f2a0e50720fac9ad06120764036811d005233847d881f483f7553c988941c83eb01b4bf541d9935a01b44ce8309023a01e4085807109a2266ca8681d91872295c5d6809901fe009405a87f90ffe47843fa94bf170e5dc4a8b81c300f5076608e8c59135a07644ce810b023a330407f807100f2266c2689389004a2d8408d944d285a3a6a0ecc9ad133a042c08e8cc100e20c2403c899b093611940ec89ad00e2137c26c950d005233846778f8111121e946bb91e5023506864d6807103ea11940858cc1023a26b4085813f00523384184817303ea126c47d807109be1364a868553133a134407f802503b23e040fd944d0ffe1fd403d826f04ea2c9c0d041fb9f0205cc09f8c8d15b635dc40d41d981fe0764012807109a201b40e1807b0fee1fcc3ee87fd289a02d47c48ada83eb26b495b89ad023a0c2462c8079271201c426c950d0dba152409f806d07c2129420b84a883b312c4a86807119da314c5768c852ee24fdc638411d8052338408e830909da125a08ec10b135a00a4670811d092e0154018950d00e248ec365816f134e2a5c2b7411d80523384b1189ad00aa5434085807117be33642488cdd023a30042cc881d060e136426f863b260213aca0e88ad1991047602a8cdd135a1244a8680712b1a2072085c9ad00e200a4670810b023a0154b9e84e11c31047608e8070838705940fd8c5082cb0a3c13a8c72823b1384184410b935a01c4270986e81df10b4bca4029935a000e00183bb00e201b401480ef2e4600bc08588fb0882047400284e102ca125c0ad81d9133a358c0e185211391070e4ce84d909c2162c2d88cf12ee251bc22482c70c2a498c0e18dca83b301c4270806d03b20dcc1b09777194e5e745e08111058e03fc50f41d989c200bcb91806d2b1a37ac4f392c708ca070c1638dca82cb011c18396bf0936)))) (q (q (ReplayFast.packedGroup 6 0x7eeaae81fa8583434413d9086843300945aa41a984321e8c3cb8b6682ef009430b84bb1c6600943438dbd0cc6000c9c4858b02ee06a4ae582c082ef37c46c78e251bbe111c0bb41a98b824aec21d81a91c59121625188bd16b616220bbc143004e0a1c0bb807a88c70104641445b99d2039221dd4f102832ab46bf81411af906a66e88dab087636f20a5cdd10006052c0cf81a9097910ee0c788c687bb37d46d98ded159e36820d4cdd10006052c0cf817d033a039430b848f021e380c0d4920101e6162c30083dd1ed636e47118e1d1b522f4471283e3aff20d2a1eece2d1b7a61146c58e0d1b4a15b41ee80ff0c8227aa0d4cdd10296380c087817d08760f8c9958ca3035210e46f841a988b638b40d48d7f017a36720d4c18f308a06a44ea445b9b1e36e470e8da90516581221dc43b1be211046ff443b8872110470144399bea36cc6f6984521f90f8e0878dd113c2387c1a9c0ff1b5506a607f8da4833f000c0be868b0d0e117c637419d81ca374400180530932573c840970f12ea067c84c967b046a1a2c34381a9090a574c26f84d92a0e039c92684f9283a14ac72885490a8e0d7c94c809306a606744c4814b8296368c6c441a98c4206a20cfc49901ca5c3c4ba819f094a12f43028607093208d43108ed72ba6130c1f1419f81ca347c24c89752b9e420400184a30352574c0cf868b0d0e17bc21c84af1b2510e611f84af1b323154b328d9a87c713e48538be0833f18d436c819e83535c3c2ed921b17c217f496688d906d252c40cd40e5800619f430192032ad206a41f184992b9e42042fc89751c0e132421c853924861c64a998635266209bc2f88dd101ca00ec6ca8e2d1b7a58146d54439893225d4264852b2d4620dc5e143e38cfa180cab4920307c614ac294843727e630b4a544437a406180c391867d00063cc435a8e0f0c6a395c3ab8547109e50549f242c19cd636520d4d7752406180c391867d0006084c4358e051bf217049ae81a9011a04bc21b8a731c1e081c3a68659058200f47f244378cfa38bc23492be835337e42478e050b161c8c901821310d614d433e86032ad2185c01f81a91c5e30a4baf8c23183a1d9445441a9807e003c00a867d0c065dd42e0935d0b16480c391800314e6383c2398721040e1d34434826f09a206a470882c125f60b340448223026a04fc21b8d8f1b22362c6c988e50a7d10de6e38437095e3824a0d8e1a886f374443e8843095e37cc1808e00882f182494b80030d0e56f44ab84990e8a136a0e3c4df09b20f84a0c8d19288e071a1f1cd1f095e000c6ca43dd815a0554ab543cda66214cc2c09684872f1d9c0d9434b895e347a17cc1992e210af60b987e085570c3c02082b32d5e0602151c1951302218c8fd809104c22f4a141c533032a161a115d6890c1617fa019d73d00660104161808284270b8c9fa8091002e013c28795630335077e3bd8199072d06ce4e089a3096e27320bbc7f70fea210c97383052a1606ca0b4caf5179258e45c64165888e11847ca411d8d0a0c92085cdd3237902d601081011b7d026e6e689390b2e46d2043c0172c5a116c121933b07f65152038cdeb03bd00a624c8053007a026c9b5400986ba190a001c08700aa0c24a50808700aa0c244ce93e700d248ec03885490a9e000c2f28cc72582323461c8c9d164e4b3c7dc8ca88007021c02a8309000608d4038923b0a92039c2a9817727ce01a41dd80c3001249cc155823f0f9e128418b8b1d160e0f745a1400980d20eec0438055061248ec0bb80c300e2137c26c84d10006198c9f3811d00520164087810b016a00241e78bac823b021c02a8309247605dc0348bbf0af20f343834003810e01a408e80590006239a08ec08711ce4f9c04380550612047491d817700e2059415e82ab00d2330408783bb0186137c26c84d1021602d4004c0290012169c42e4165810e0154184811d00e2137c26c923b0aa605dc9f38069077618f431c85db0bca5084304979b268a2caa038c08700aa0c2401b95a900e211b42ed85e109425c3c675937b094a18a4914411d810e0154184852d094a021c02a830902e214b491a84df09b250c46808ad327ce01a430386052a0e324c08e8c9c81cf5c3c8324087806e4f9c03483bb246202040739229047e22bc04395a91072134424781692c565a7c1418e410426043c11584bf0c6a162c2e08603082e023c048803f0312046c15182f902ca3d6c7b39033184e387a17cd0191c1600247a8416582ca41149e28dd082cb046c17c8165278638b217cc23f013e3dbc6138e288547400c890911727864412115c3bb0c4a1a1c252845f1ec105a604395a9245200dc0408069077605a41158625094a15240c0422b806e020404395a902d201a41dd84bf0a9e0602109c62b0c62154c0d484a482d3021cad48037010201a41dd922b09ba05a4301867d0c6a1c4447192eb248505a601b8081010e56a406a84dd1b8a01a41dd91f326ca22bc9f3821302d2005c028860104f234641b68363085e1af438886e48427021cad480370102031406680d51b8a20e445791f32452039c91893e700d20eec10984bf0c621a1c75441c7802e071c3214213a9c64a54a6a823f096e16e422f86fd2e1a0e7431a811b0426023c04880510332566427a829d225208941694213917a066404482e906e21c4a043d229006e) (q (ReplayFast.packedGroup 6 0xa1c013941d094a2ab46de807b23ca1fdc3f7884323c2067418282cd00ba37a2138cdd101de18940ce8177283a2ab2074c26702f203bc04580351b12366c07482a90c4a3614a3780a11b2503a601a808b1b1205e40e68c55180a099c11a823f01de26b41cf8dd101d218243108d850bda09c46c78e8b021e280a074cdd1006a366c22381cd18aa08fca37941d094a17bc6c98dbd01421d9c2cf8bd1031e36143ce8b3b1afa2bfc5ff854108c203a41c4959e84cf05e407789ad073e0f340b48267011605e4148966301de37446178de906f239248f24291839a08fc01a8d8915ce20ac58741798116380c6aa80351bd2365401389ad0d1603cc0e682b52dbe0b343ab8d55154a17c4bfc92012432175cb8484bd0b6a374413d93a5106220cc411880d29f6088c23288af08d25b64b64980b196e38b469c8dbd02f20ae4a5f8da8831b5474571408b935a099c0c6808b301e0d2a045c18d1aaa1a2cb3d839f2402099c42483dd0b82105c047808d031238b471a82cd052237a47058e1f1c6e4e94c1f808a882f38b400782eb10f2374461783e31b7a351c6f443e3a83a16b4a838b7f08e50f7613383e3031b0e7c71a83dd04ce3744148815b01de11041dd91e5185a30bc7168de9031a182434384af1a3e16ec9f983e10b990f761338dd10522056c0778441073e0eec0e68035086647946168c2f1bd2182420b93b923f6117c1ee8183157d10ce71a839f8e4603920c6c0e51c6a157c2f7845f1c6e05dc3b38b7882ef03940b486250c5e0f740c680351ba210cc6cc8e310b3e12941cf84b702ee14b41a5443381ca05a4312862f07ba063471687670bde267cb1c8924831b09bc01a8d9b238a063468f941d1b8237440c78bd9165a36ba0c6c03503190f7671b81690c4a51bc0b48dd10c4a47ec0bb84b71a3e16ac1cfc9972c7224620c6c4af1b3505a607780e5079a0e7c6e8819d031a05a21e6c3cd1c6d06762238e36831b374409f93a11a3e05740c64169873e0674137843328de068431583dd02d25b44b1c8bbd0f3638da219c19d1ba203bc68f8e37126a16acb1c8aea833b00d40ce8d94831b00d46e88159031a35f21eecbc72c722bca0cec19d073d0f363368e34873f38dc0728e3501de374422380e50cda17bc4cc885308be100c1eb437d8e22481a072c67d0c060df431a839f01c90df601a80e52892180c1be946f1d760e7e301867d1c0a146468288d32ebd0df61be87571cd6099a1bec0e51ba251241338aad2cd636f4301867d1d22117ca6a84a50f560f349a48ad91bd20e847014267806a36520cec5b50695063601a813f028e4b546bf40ef81de37420a5c053042602345a08e5123aa272c597818c81df37c42ca837d033a37d40a586090b3203bc6f9941d04ce0f721bec14b006a361c9dc8de484cf33f460c85951122099c2708b2d0b7617320a5c0351b0e052c6f2419f8fc2064c21980908297052c2ca8cfd183234ecbba8eb11ba2067c22f8e9106fa143c4c0437d9b4237446fd91291bea17bc3b38df1021e03fc534419f806a361c2ca8cfd18323ac46d08dd102aa5dd46fd9129305e05cc6f8810f0b6a17bc07f94c71be9052e0a58db3006a361c6f285951ba233f460c8d3b0eae116c44891291bf636845e88df52a2e51d20a5c595006a361c87e896b01de37cc69d886b1ba2099c0a5819f2d5d099e2ca9379257637c4247843881df2adc01ac521099a00d443c80371ba2009424382672ff203cc077868505ba236c25f95ff06a75a246b6926d08e503be6e8802504ce483ca9880370102185c07784bf04d3153c2a28e83094903be6e88025073e099cbfc8f25006e02040bd922b241e030ca65953126ca00d4077810f090e48a430b8663096e0c6c27a884904d211cc37485d71bbe38942b58da884d3154c3724267806a37da0b8d6a30e22609a077d47721f900d6001803504ce347a01acdd1004a0bac915810f01de2dec1349621245e58e40128b7b04d24bb4b11962102e24d948568dbd06fa00d4917922b06a50df66f38e211c4a37fc9c987270742515c5d74353804a2dec8568353004a2dec6ed8a5314ca0df42a785511c0611cc53381f91f690df60128b7b097e297c11a85130b62296c61b8de084d30bac2b640efa45600dc91d94cb02f636f413492ed26ca043c6e882eb1b56387c71a8e031bd203fc1d08441059e294c0778a3484d3046c0018e3306fa09a41cfcafb1ba212ec012437d85d60734134922b000600dc91480b72c92532ca148dbd01860e7c0878dab1c063744012849905d6073411f848f0676110449d8f5b131e03fc7058a4b1486611425b837d1c5a04cca3a456d8d9202da2b4c2e327ea183ca1494e08a43000c719439f8cd238d2134cd1f0006099e2568e3280bb128c1338269002e0e7c02e4517a3f61954b004511a5424cba27ac5270a6211245ac84f48987149c967936909865312287d7fb0fc210d4b1744f589f63a641b5877a89b726ec1ba44cfa76e2142266c4ad1a3d02d668f919d013e3dbc4ad80b489932c8c60b44b38d7613ea052c6b7014a58420f0d21f0dae1d820a8c2c5082105360a6814902a22fa20e1c1c303c110ae21583eb19e64b8c3f0449b90a61bf4b2e870514121a8450c835b0f161df450d416182c23c840ad8e5282c3055c0b08e7c8923016421d80fd02063db221dcdd72071) (ReplayFast.packedGroup 6 0xd4801911d0b4a13542698b3f14aa24a4523442b94f6283453a8a39288a082c323876c885312fca719295085216043258b8b094910a64d382350b0614bc27386d3073a1f2ca4193830d210fc60ce818101fe48a4200840d1822017464183bb00d2588c08794e30b7215ec2ba84a5076a429c5c593830bfe12049d18089107212dc32f43b5a452556cad484b726de3c941d983b487d703cc93386150d561ae49c643b392060c0e47b82ff11d90a0e077841081ff03fc1d9830306ee0a0a1d9c231021d0c0e0ce830286ef040c0808e3e833b04a409b82a303390a0e118803481ff03fc6ea4231893e0a0a07fc4af01fe04a403c821b826e067207fc079116205fc10d80ff046223a4bfe954885a301b4a27428380625752118c10f043601e40bf88b101fe23a210dc07902fe22c463b9549006a043c08188e8838714cc25281951d12162424285b9297a5c5a0cec98126ce30ec4b441599d4619d46bc413782b206744c682d105ce0b8c0e194bb050651240948533032a1294326848501e204dc09e821b08561f848e983f5021e08c4477890711ee1d044814231846200d2065ca2b13ea28bc50f8a31140610a438487a1288a032a168c19d05ce0b8c0ac94bb006a0a0ca2481290a66065425293350c9a12140788137027a086c21587e123a605bc1fa81f7021e538c27d86a50dfa0a7424888ee8583538c27d42bd820628f2118c10301fa3ce456641f79e8e399c64d8eca838714cc63e81950b6a58bca3797651d124bd499a860b2e320af426141598a660564971898126ce05cc0cf419d832a02420acc1c3297614cc168819502b2024c46c804f09424a54aad41598a6604a4a2481c3094a182c43894cf297606549688c7d05ce1954118815904de50dc0b78ce10fc207dc0ce813d1a4200641bb4231891e33dc18b4159859a14cc0e194bb006a533c0ca951505a213a44738c09133a33043d289b502b213540108231115622520e1c4970a660b44a248129032a01e404882e305ce070c16094e31302234c9b384fb062e1284359895907ea0eca160c059004a617210dc3f9272904a603696ef00a6086c25081292dde013c029821b0a660c2416892952c65086e0ca809105aa0b74b77804f001e14cc968801518fa0be410d82a3026e04fc09e8053007e01b401a84a50e3a11743f088bd0ef605ac1fc83eb07e213a427d9295021e1a945ac846d27c611cc37e898b091e0e7414e822309223bdc00f80630fca1f8c3f888752aa60b048ef412993024d9c0948486899b338413f8c44890f04dc0b981950a6604f404882d5033d11e679e8e70876f29ac1db44778d662d6222dd53903120b3466d44398566539221ad6a30c6910ce48b80dc84d713ac43a87d904d611da0afc15f0dc5105e03c8059047904460878c812ffa35b41b3835902210f7604c8021008a5b749c343db8cfa180c2dd8e16879b5abc2da852725523b021dcc1032b910e7e9f0856486f35f9c14e435384fe576a1a5c71d11990b96046808f26fa0b941ec43059a222bc2054d6b702e61d0c2d680a9292e1d8a021c2e327ea084c0488017009e010cb9642e18dd61b44381835926210a962a484a485231d9c542427189063a849bf426784de1e6445c4245886a04c40cd422b8d4260920cec1952bb105e627484fb01e211e45ac8177807e4e3a0b4c74f28e9017624c92d2806b017401a8e3282671a1409940a188ba03cc34282dd097e02840484165a7b6005c16a8091094a60a445b4141802e3e740b58125282a0b2201ac03509623652099c4bf115e0bac43c80f32ff20b7453895ff0122003c1a940c985aa02440ca93db001e4f74346823505f216d409993791d324da4a3a847302fa1a94668829b019103be38e83b8814315d405040e5aff25abc2da868509e9028611584a480bb03940a0805d2796305401a8d851ba20094345879f06950176072803500ba36141a580ef01ca017460a8c13006a36146e88025014205040b49393007a5dfc1388245283103be072805d182a304c0a08dd1004a1a1c0778d1f0b761d2c4309509094903be072805d006a12bc6c2405d9ba200940a082a517b6067402e8f63185e1cb202ec19d0282495c17080ef014205dc02e8dd102f20d8461b8c3502ca30aa0cec14124ae03bc050817700ba3744012868702f20d8461b8c35185648342238767133d05e60a082a517b600e20bbc1770e32505a0bbc3ad00bb01740bb80e51bb200d46c193b9069505de072817707b637a20bbc0e51fd637a2072c0351b2a03941a5414180ba046a072c05d0236374401280e524021a2c074c8831089039602e811b01d2374401280e5006a4f8c3e893930bca00f4bbf943f19a64e240b484b702f2541c6bb941d1d2205040be8177048a59820bcc0e91ba2009407780350de23014612827104ea146a0b4cdd1004a334cbbf85e5272605a4617942481d33744012805d0d0e16ec3a587c702364f8c2f28cd31cc902861cf8054811703cc3a682b519ae1154c188efd0c0e09041cc939880bb00d46ca834b135a0e7c71a80351b2a26b402e86870b761d2c3e3817901de374404580a1283a12949f98aad0a5214ac8f28e032952598c60940a1894618242ac8555027e541c8f28c1280bb05e407789ad073e37441e6826701d209c402e86090c4638dc6f480a123ca38b409f8d2a80bb))) (q (ReplayFast.packedGroup 6 0x2042328b2d0a9a123c4579693067a1dfc04580352a9a1854355837508a20c8c14e832504de471424882231dee007c03187e50fc61fc443a81fd2072074c80f41fda3be05542588f7e825b04a425f85c1283a12f4233808b03fa04b4131801a83fb064419e808b025212fc2e0941d27b60fac047852d0a9e12f4233808108ca2cb42a696930efe04ec00c81fd06c20204079835506f25f24b16830d09fe0f2c82d435580da00d48a3816109220b420fed69308a20a74071d74d1ded022e19e868b240259e409480e3032207f404585c1154a1194b6441fd83fa0d545eb901883fb1a2c19e812901c607f490085c106aa32cc175887900da3554b0f858b2cf200d423a94970b5a2dfc1f194ed1bde003c047830d20a2123c1bc86f3208a011478d90330202148a1aacd55240204a407181fd0b82587c0c4858b0d1601b401a88af01d20d9c00f835502aa056c7ba913727363d0a1b3c0e3025222bca4b920103fa17040368d552c3e043c39194a10bde00d415e8ef705233b0c76e8ef51dda13ac1484355806a0d4c78291de86a700d43fa92e70362040c5ab41fd9aaa038cbfc88af2cf2000c0c481292402162c036803503fa37241a993c51b010d4e036803505d60c6476e41fd80da00d48a09137278a44ba071c1291aaa59e439180f300da0bac469808d0c02005400780172972038c0cf8135027a21e44268dc506a6179423281fc86a704f429684a30baa5f841a7c9c71aad07f66e28473295e0d841a78d3901b9038e07181fd0d16325465e96c883fb0cf4345808d009e022c2e0920081c70cf4345808d009e022c07182b5002a1c8c079809100da0d841a987571abe07f4120832707da27420fec6eb0bde005c00780bb2ea25e940fe435386c21a2c04682b5002a03cc0369715300a2114120408b8e4601b40458c4d30621d3422a97b70459038e046800f2972317c046804f001e0cf4900868b0e4603cc03682eb10f204a41ba80e328a20f8c1a6c08b0b810cf616c819301210ca679d91aa8633267424c81a1891e445c8ac80452066438c13f835329261fbc7b391e1034246942579793233a2c6c7e341a1933a11749bc8f5e8013267429385b5259e00249b48d2b2a2e55b43a5847106ce59cc2594009933a16d429392b9001206540e19655305e5164426801501e2145cae74009827e26740be875703422674373875728ea149c95c800908ca36c408d8edd222e0c0e8d691e521c50686a3a85b50a4e4b3c11a951680130164087899d025203cc0d0980f29aa59ac34588af001238f40ef89cf0c02067449288e9123a190419f41a1933a0be40d095310606149cb5797f9062757140644303834254c40948059021e3d9c0ce8e3d11d20afe07e9032834326740948059021e068412e819d1c7a23a4564899d00b2043c0d081291ece09740ce8e3d11d203f45db425d80ba03920d0d4e305f203cc094920f08ba062c0d085270b6a51bcb57955d01ca4b3c12e822b046a54e41ba8355062a0e72155c5e5047d017e02f8f65037a12bc725418b83164d3c00482ab037a017c118923b2452320c01a810f0302103411f9117288a23b44a784910e4a2b220c5c463031648ec60881808317002491d8181057e00d40c59229057e06f402f8401021e00d4348823f222e0ecc0d3833f0cd22b2215fc02b0349062e02f9033037a16e402c823f00be48a40878401222e51144a388ed035a24fa042d445121500260de966b00d24fbc0c583bb03020ec422f936501020214372800f001106f60de96208557017c8ce425d897e0c4c18c95e284370204a9b8084823b0b7408e41bd85465eca004c25d00120d320cec17f0252086a0c5c6df00d20eec0c08081010a003c3158631011a12942ba84be80bf08c4006c00d033a03fc01a819911a60244046800f010602040c082ab07e2588c15f8401021e017c11f818b1ea63dc47a084950b4a0c0c71d418b81fe0664048819d011a003c0418081055606041539623047e017c006803511a60b341f88401080e10341fa810f031616940de8f231e4e0ecc24a88f8837b23d448388f311ee23b43958725044a24a20c5c8811e9e3cd479588552ea5017e006819d01fe00d40cc8091059a023400780830102060415583f12c460afc153826f0802101c20683f5027e00fc0878021067a017c214818b013212b421590b8831712b47d3405f8042234c0c58f931f2e3e4424a84d507a2017a0c5c8d3095a41f46659063092a23ac48388f311ee0f740c581bd06510cf6087803507be41c485090671f36169440188f511e623dc1d1844706790f7e01a8021021e10a488f8fab09aa0f7c40093ed217910a601a8225294900360ce80ff006a06644698091059a023400780830102060415583f12c460afc153803f1f1610a40108099090240fc7f38ff911a206ec0064481890212b47f14481804212047f68ff31fd2125446882250fcd120604c8021085706eca19975288533c447868f0b1e3a3c2424a8225004620b4ba943f1857e040c0808ac9095a3c5a0ccc0350332040c0808f1701fe00d400184ad1591066607f923b0332043c01a80ff29c606742af81810776588c0348c8300ba48a460883f5081a101c20083f1097e08fc21495a904da13ec3748f250da2497c3c1934f0f5e1c0c1ae82e908561204a228a11090b14045074481821e) (q (ReplayFast.packedGroup 6 0x1b491992b50649048e00e8015115e03cc300812d0d1a04a442482eb10f21e0c11c808b067a01b4044830d0246059c09e85350a6e0eb40f2810f022a0334020816b06c2565c16441e583d629a45308a6313f2079452e41eb85d607ac50089ff13fa27dc0fec70d083e0b6a0f5c90311fa240448481e58ace19048e1416787ea067a091c783026a4f841fb87c92f6e0dd41cd89d513c227b44f589f313e2107408cc70905b50076079812d0d1a12fc2c584bd091e0bac43c97f90472022c19e811900da00d404793db059a00740cf8123241e3a1c0b3830d2ef20dd40f2830b021e0f8c726818713be27b44f889d713c2106c1c083c310b20e9a0f2c26f007a028c499869f2fa606e40f881e903d64d343f684d1027e03341ce86f30396477c6db41cb8fee1fcc3ee8897049614940818ff682cf483c9ed808d025a1a3425f82eb10f25fe4094823901160cf4119836102ce0fac2528127121a2dc462f4123803a4f6c079812d0d1a0bac43c97f9025208e4045806d02460b240f2893303961aac35186b125e6113c1d6832714ee1f220f2c10f07c60792091c08d247600dc0938123003652d425241e5859239340c381fd13b10076047808d03124f6c457812d0d1a12fc2c584bd091e04a442497f90472022c19e806d006a219c0f2813f02d6049c08783e3094a08ac1f58b8b28a22354239801d0416088c1858a7705724044697420b88aa162c0368035064e101c1ce86f30f6236041d1829109620e8c77641e5825a115443388af01e61a3425f82eb10f25fe4094823901160cf4036803503ca0c9c10587b908120914087839d06ea42ac1aa4245825a1a3422a81e5064e082c204808f07ee12fc3dc8129067a081c96b886707764f6c45780f30c021e0c08c806d006a0bac05689330be2046c1e5824504c62e9c5908bab17362ea4a9f885b2b39098e1bf8bf703aa2d7a122c2450c8226141bf8bb517f20cac5e7424592fa0dfc5e28bb306562fd2105c12d08aa023434682eb10f204a411c808b067a03ccbdb8375048a129410588a104c624ca122c2390a6e09141d68413071e1f22105c06d011622bc096868d07c6043c0f292d708aa0c9c43383bb27b603cc30097f905d6129446a8b8b08e6004409d83ef1a1a275c4ee89e913d6082c1bd43e3806a0d9e08181011e350796096845510ce4f6c047808d115e1a3425f812910925fe411c808b067a01b495a830b03ca103c12284a507d6098ca2889332dc600d439e87b90e92185435b84e7057234bc0818d0d13ca278c28189ee83cb4f6c046823901160cf4079806d07160fac12084a5007a0794097801a86ab31fc1ba8d5b1ace1744693412d825204b4194c68502660d9a096c08b06aa04b419443979eae46ca096c12d067a04a44578849072e0d543bf808b00da00d41f183ed1db20f4480c43ed8b8201b401a81030b2e0fb4c1c916c87db165c424806d006a13acc068a7d0796010408743e3872e0d54094808b00da00d42e09045020616c48da91c10e4a12bc776804110ce043c3af8a8a872f22bc09491c506aa04b4045806d006a0e5c82881030b32170477b804110ce483ca98810f0ebe451c0cf8a8b14aa48a4720831b1f690e5e1aa8129011601b401a839707bb5cac8214397a38a1cdcbc84355825208e404580f3283a207c1aa839707ba0f7e02993dd1f0a12321eed4a11dee022cbc78129238a022c03680350e6e45c21cbc355025a528429d833d02521dfc045806d006a22bc42483970796412c1ebc8af0cc600d42cb876707a2406408188af0366242444c810e87a31d9c24a84eb172260321e5d1c31dea413c39b916c8747011429143978cc601b49a88dc323960e5c8e04355811646aca50835389623b7214cc04509d6148c53f878d15090a468239169238e040c484835712061f8c32097ec8473013c0c8808c825b0bac43c812d011a005400784bf04720e8c3b1854f08e508e6045812d011a005404882d5047212fc094941d0b8108e625185cb0faa04f2096c12901160cf40c48191025a0d541d1941d097e08e409f812502e61544ac9829902da0a4214cc2d505310a46036810f0b96486425f858b241e1dfc01a86150d6622bc27c83b107ae0f2c1a98b7105210ec68e291af1dee414439b916e8473507404592613016564c2e5936d047218521aac12906aa0ec409480f300da0224b6f84bf0b825074a3d825b16350ec69ed8b1b06cd0d56096819103120cf4094877f011601b4087835504de0e8ca0e94a10a5a12fc2c583b1002a003c02980e3292e11ccb4688d50b96096ca4a813b027e0f5c1a983cba09e19948264353821e00d41a991df05230af414843b1a83a022c9ed83b104561bf21d8d4a1283a022c19e808f27b60fac185830d05920e7420496b6874704a41b3435580da04b40c8812901e65b7c044835506cf170425f435580da03ccb6f82d5021e0cf4094877f011600d4a0e94a1097e207c1f5822b0dfa0d540b9845124c2185435b84f9091a02ec036810f006a47142488ef711de34bcb2f87371c4d0d56a0e822b0dfa23540b881fd09fe1244ab991cc83fb046c5b8977d2b12416a096c12901e601b425e84bf08ca119c2e0854f165a50740968015002e0224a8781fd033e096c6e596de83fb01b40798129032212fc2e0854f025a0054a87871d011200fca0e84bd08ce) (ReplayFast.packedGroup 6 0x2aa4087812302b6185c34480e90272041c2a780e7197a5e140b18fa119c234f4780415ba94200740368aa9024626d4054899d015e04a401a8b9912ce3a5c0aa815b02ca319446984d1031241bc9968975102e123c7b941658282162c670806d006a01e4aed8d1b0fea4b9c0d8818911a6056ec2787fa8283338413792291732133414b93dd0ff504e6057801d119e000c34496c901d2338409c88211a3a331209cc52d0e96156c09f801d2d9202bc34480e90006233c30b8497003a33840368aa9024626d4054899d015e162c2968129006a007c8ef87f30fea4a8497383570362062446981631f421ea4126866a8247007447340a9803a01543b485fb0a5a129430592e300da0074554810f05d621e434182dd2bfe3b94096876900aa02bc2c58129006a26d4091813909fa4c1405485ad0592338468d84cd2602576c3a387f5145e4b9c0db843f07a60c7caf98a1c827314b4971805500a623641ea81891366338468d84cd036249d4aed4123803a1da424b40af828214b4094801d015e05b40b98123047201b4087899d0272014c07984a5103e12341ef93d529f904e603680350672058c081859911fd048e175801d10f2015416e868314e24e0c11c95ff0122005c2278193024a505409140af828204a4175801d10f201b401a81390322064c05782dd0d0629c4b049383109257fc09a937d03ae4ad45ce839909423e74536850d226e336459a8ba30b52056c89640af8a5a04e40c8812902ca03cc02980af114612920b2c01d133a04a403680350672058c081859911fe2aa408741398a5a04a400e88d30ec604e400a84cb14e20e7c0b14141aa62557422b413d89621fea09ac0512fed04b61af836b0322518a08cc1191dd104769be94628233007440e4107822e025cad88cbe8117045c04b8cbe811344ec81e815b1dcd018e0468091001e0c3c041401d8472022c079806d05d604b4bfc801d10f2018c6a7844f01123b7c0208867241e54c40878f69159a44dc0cf909b0676390491d8a4314822d941e18a4e8113007409697f901163d64031c01d025a5fe479d401d825a1a34bfc8129011601b401a88af097e162c00e82dd012206240318ed30111018e096868d097a123c00e8a71007e01b401a81292ff212fc2c582dd0122062417588792bfe075c11c80f3089e0474111816706460cf45ce81070232040c031813505de1f8c43a941b027712b48da4135803a29c401f812d0d1a12f4247811900da00d411c80f305d621e416e95ff089e0474111808b025212fc2c580910312075c0b38323067a2e74083810300c60bbc3f1887528364702031c063278a3cb2031c02300c61f8c43a941b1ee9046604588af22d604b4bfc88af0a3d041e16e809114e2022c02081408113406c9e29046803b022c00e813f2476022482684b11ced022600e812d2ff204fc91d88af0252022c0368089096204b4bfc801d027e48ec773808b025a5fe4457801d027e48ec0368129095a02260448ec502ba4582044c03523821cdc779401d825a0bac43c8239011603cc0368035020e040c0808135003a5ee4227401d825a041c03680350206040409a97f9003a32b42578c3e803b01b401a8103020204d400e82eb10f208e419e80f306ea0464044413580823c6a08cc0fb1e36003c00a816b2aad022600e8015002e01b401a8103023204b434682eb10f208e4045833d033e048c044813507c604f419385350a6e0b2493192fa82470c94191822d05910466096868d05d621e4bfc81290472022c19e80f32a620b540b296e90982128c1d697b9089e0dd419283230732096c3e4813b03c2061a083c01d002e22bc0798601025a1a3425f82eb10f204a411c808b00da048c10592b5020e0b54260826501220c8c1d68125087e113c3df930f13b627644f886450c3a35d2083c0f3011608e4096868d05d621e4091820b003a0cf408c84550646022408386eb0732136a083c129003a0054096868d0246046422a832301120834036823901e6022c175887904164ad408381e4841b0eb49f087190279041e0b5812d08aa0eec00e8015115e1a3409488492ff241a420583f9027a14d4add810683cb04b4346812300da08e4079808b05d621e411b820a823304b434684bf00da08e4079808b05d621e44578601024648a410592b5003a1e0c094819f026a024419181e5087e113c3df843110761aa43558615094a049c98789eb13e204644f94135825a1a340368239256a003c00a97f90252022c0448311027a04d429b8187075a0784106420b80da00d4193832108aa113c91982d519c634546b58cb3050256da091c01d002e0054079812d0d1a0bac43c97f9025208e4045833d024654c416a8165053613040b384a304b60eb409d818703c208cc10583248467003c00a88df041b5d6c3e4412384de007401f88af01e604b434684bd091e04a417588792ff208e4045833d00da048c048818904160c94111820d06ea08b41cc823310ce48ec5b281270f92129438b83ac846700d408d802300c61f943f891df1dda3b0c9e18e76841b01b41b09779055a0902105c44f03d735ac2568d5683cb08e4096868d02ce024409488af10920bac43c97f90f06022c0798a3b13b604940938a35094a079422786a90d5618520f2c22b05d60c9451b8a77147e140c51c8b8b01aa02b41068a3282cf))))) (q (q (q (ReplayFast.packedGroup 6 0x538c00195310082020c031801d2ff2030c10d81350b6a149ca3a853100ba4a52094c01d00da00d47bb90f11fa642942d390468187030c8d340839dba000c76e953100de483c0208063003a04a4046800f007e020c1599143213643947e488bb1ed104a60c48edd028201bc020806300da00d490788c52a6200748ad909b21ca3f247b4804503760264c2487d72286202caae94bf275a40ba08cd3df103e10d45dd406380c604a2050d6090141032600e811880c7018c09e806f01925abc776413d819201bcb3d806f0192157c0a2813d00c63bdcbfc816d02ca059a0b6c06300de03242af8145027a3bdcbfc806d006a05b4b298045092a4f0c76a416d80de03242af8145027a018c76497f91d7d059e00e8e6082cb063c76a414581e6007416e8a710122013c6b0413d8f06157c064806300de12fc424858b027a19943b3835317ce13ac761413d803a01b401a8e631cf63b1c3e98ee0819301bc342814102521a3406485ef0a76018c036884902790506457806e827b3bb477a8ef707ae3b72064c06f05f204a429385b50d1a5714ae5868500c6185c24c80c909e904a6778806380c604a209ac7110a961d6c11584a48253483c08d41238252211c0914129951e28b430d8a9482472874524861b1495030eb57818a80c701bc03180c2823f010400e84390105046604783250122013c65140c3897e54c4907861700fe5fe4b57832904d248ea031c06f003a118c031821b027e1a34a988041003a01b401a955d1f3e3cdc87a8ff721820a4c09a4063803a018c7c5807f2aba1a34907804100da00d47d78f071fae111419d80fd2452030c087831b1485018e03f955d04fa06ec0318189043604fc342868d2a62010430b88af01ca20a48a391451e92403c5e8914080ff0074231406f803a01fc0378119092e54c464c811f1eaa04f40e78ce11a4a0a4c0a081672a72059434188db1df606240918ad5095a0e840948b3c828354c4789411f993254c400e82eb2aba48ac670811f0af2158c56b85f71a521b1c0a0816308b6234a0a0c01d15ae54c42b183a10d06236c2be81890e4e04a62228128823f5574670922b1932198c00e806d02823e2c58181672a722a0404b811f2a5a15aa0a0cc992a6205140a08695012e1ea4a9c8167861e48a20a0c8e72aba05046704145aaba338464c8293245654c4331801d00da1a0c46d8a712c12062400794f502461c9ca96861f116a478490981452fea1c1a0a2c727052611142b58bef074204a209ec01d1905047e00e8adb0d062af208cd20f092d041e7408ce680df01fc24b9531003a046408f920f027a0464083953105d621e400e806f0ff62bb46398c571912236c5389383037602a402783751dfa09bc15995dd19c101be09e81192a6200740a2833924520acc6708e8d012e01ba0b1c4ab012e19aa0a2c119020e0bac43c801d00da0b7446d814514e101be3ba87a9150201bc335413d8232041c1758879003a01b409e816305ba236c5388ff1028b4e0c054804f06ea328c91e8324827b54c400e811fa41e00dc0684119803a0464670955d039e320a08cd20f023254c400e811f027a15e42b184ab15ae0a0404b81450cd6234ca9c8189059a336c25a84ad245613c20b2c15b06720a4c036803503760e8412788310ffa5c740b2809717d648ac5ca41658cee48ac8a6415b803a3e8a09ec8e7003a04f45b0814180da00d42d384ad198248ac604413daa621e9208fd531003a1fec5768c5711a605140c4811e826b5c7419d880110ca0f9a094c3e510be4784909824f2fea06ec56b412396aa33e43b5857d157a05140dd86f88233173c45f80f3020e0bac43c82f929c60dd416e8ff1023229c400780150b9e582446d801d00da048c8188c828247230443981e1271649b4136865b2d124c04368834709ca10cc17a411980da0accb6f40a986be51a203fc003092d007603f815b003a059c24b407f815204f408c815b003a01fc670806d006a185c02a93fb111e0ce4091882f026a3e82054c13d023214b40ad801d00fe02a4175887900da0ef409480e7117e239c9f18035198204e624b8ce1026b111468e95db0fea4b9c053899c8253582408c83bd02b602a400e806d006a1a3c09a8e97027204a44ce85c5021e259c2cb8101150d04f608c852d02b6007403f8ce100da00d416a92e3027a014c46c8af9077a58040c48b99026a3a5c4b381411a3612c48ef8c570fea4b9c0e4413d823214b4971815b003a20bc09e81190a5a4b8c00e808b05aa0bac43c806d2816564414f860900260ebc9df8b8909b2528a08cc01d1d2a007408c815b803a01fc67080a9000648a415794a12c564a34720875f0b8616440ad8efb174a12b4249415b98b6322460f8c530e523ca203fc15b02ca29c40b782b300fd059600e8165092d056e0b68b8f02b505b60b2801d10ce20ba0b2c165003a01540b3c01d18b1059603c815b81520074094815b0d1e04d44b38139133a17142458cee82b700740ad812901521714c17415b803a0c2209cd61d1931048e054801d02462e4a09ac0a9003a27ea096c3152a71048e04b85c8823b26d47c640af98062cf42c68bfc81530bac00e887901520c2434182dd2bfe04b409485bf00da29c4b0488db270604d4a4b8193023a4ad41cc84a10a1a2672054c01d01522674057852d02520bac43c806d006a) (ReplayFast.packedGroup 6 0x1740618601108a03a410385c10f061d343df8e5503063a7c488891f124a07f448e405d80fe001c345801105623bf403680352cf2123c900858b0e460bacac3980f29aa538c3bd86d500be21e49f185e51c562114b8f952125a24eec08a81891aba43dc1a4801904462f7409f8405202202ec0818d508023046c008807f1aaa438c03680350082001c079807f1aaa1a2c9008723003a0174c0780c300ce1cdc877406780fe3554866405d80c601fc6aa90ea8023010413d806d006a01fc0038d552cf20bac008806723be0c647b38d4d226e046402e406785d621e403f80072cf2010400e813f1e063c540a18b2d191e5022008c01105d621e4020827b00da00d403f801f00f2007402e807b02862a6c53c8c9111223c1a02ec04104f601fc0039679091e1a2c3fb87f30fba4a849d282cd00dd004603680350206010413d807f000e59e424792010b16007c03c801d301e29e48ef87f30fea4a849739355016206c2003c0f51982039403f8723061202949dc804101320044003805d0e0d004605280e500fe1c8c18493b9008201e4691809701160bac43c951708da11ac00892710d5e199a003c06d006a010403f8723133a040418480a529aa4ee400e80f9077e022c17588792a2e149c0738ce10eae15542c582b500f203d44cd801f091e128404984692db604b4469841103120cdc8f38815102e019c95080b3000e4e1a049c07f0e460c240738ce100da12842478035008202644ce810101f2029404582eb10f2545c29387570aaa162c15a8079003a03d44cd810f25960394a378605003e11ccb4692710c4213bc357848d0412025440f865523b20da4049831f03de062421f921d20220f1c0e8857d023f1e1c3c240f980fe1c8c18480a501160bac43c951700da003c02994a2813301fc391899d00da00d40808309014a022c17588792a2e149c0738ce10eae15542c5804100f2007407a899b29aa4ee447391df0fea4b9c0d88189013203e4b2c83bf11b2003ca514099803a02645b040f980fe1c8c4ce806d006a040418480a501160bac43c95170a4e039c67087570aaa162c15a804100f2007407a899b003e477c3f987f50ffa4b9c05981b7066e5892073c06d014a03d408780e500fe1c8c045830905d621e4a8b946f0a4e4ee44ce804100f2007401a83bb1a0634240be80e70ab6040431589d881eb01fc39180a501160c2417588792a2e01b46a18b7281cf0eec07380a5008201e400e8d0300fe1c8c18493b9133a01b401a810f02fa2efc13b8bee81cf01fc3918309014a022c17588792a2e4b2c07293b900da00d40208079003a3e2c0ad8abd0272350c66040d1a8de138c61e40a581ca01fc391830905d621e40208079003a03d402993dd014a0344958811f094a039c3038129077e33dc099817d056a1d5c2aa85c501f211542348411003649941ae85f0826703d403f872306120bac43c80d1023e039c252855b10de547a08fce5111a5034607a93dd00a6039400e848d12ea04a4252811f08ce0342094c07f0e46007440f86550b35047e07a8053091a01b4052810f2e1e01fc3918309133a0bac43c84a30a5614a4a5481c50b8a2da437440a580fe1c8c18480f527ba5c3c02980e505d621e400e8b2d09c2371401d85db26f65064a0780a509e60d741b482d7253903d6072807f0e46058c03684a100fe1c8c18492bb129603d403f8723061226740368035198233bc3338099008a074c4e28877117e540446787a481eb00745b0407d92ea33dca9c88d31ca201f2072c07f0e460c24175887900da4fec9f1977f0bca4e4c158805301ce151c2d9407f808212c403f40c99a22003c16c806d08da11cc25b80c91dfa07cc91e40a189be35ba03fc07f115e326203fc06d006a010400f82eb014201fc8d580e510f233b46428c71008a125462b87fb028612bc9aa8c1f0fca4c1429387f119124b8c64391de8163062405840e5808212bc03f804100f246e4bfc91c12d5e039429382f9062501fe8d5855f008201b401a80f500fe321439b8c5681eb472c64c916b008201b401a8737138a4154bfc8c0e814300747ea40838ece167cbcc407f8d0a0512037c04100da00d404780c9007e5542031c4af0081017613d857880830174037804114e2003c099811e80bb0174037804105ba02440c48a71007e1c8cb0486852bfe018c079806d006a3b7c6308ec51cf2520c24a93c31ddd0176037804105ba024400e80a101510106020806f00fe020a020c06f010603d40019531241e0104031801d00da00d4bfc955d22862b24094805d1fb23df48298ab123a10176031808300de010490795310006017407a955d228604a4036810f006a2b24bfc801d026a3dfc7ed9055215e169c87c4135a6ca450c2f793510ece2a3452c817108462a7c22283c914d22944217921081eb000ca988041003a09740c5408380c63bcc037808305f2561ca6a877b301e017407f868b003a371485180f518be39847738f8f0232060c75c875d0e522a0a08cc0f305d621e4a7182f906ea00746aa80ef29aa1a2c15a834308a25bec20884a5280e181438740f580de020cac38ef68187014c46995391682046407a91d48107020c5eb806e81070174761806d00de48042c5803502ce3bb49e2818f1ced017676e806f03f601bc0019531241e01040418063003a450c094818b00de)) (q (ReplayFast.packedGroup 6 0xb142098d3680bf001c2dc96931f3a1f349fa808d0a3215ecacd88b9058a13fc77b84172251017600394e3270656cc0c29239173a4c047ce84a50aea023200ec5b50039012e2da95a9269a007200cd6bd0032564cad4934d021e0074003813728de4da4a3a8ce90c1e05f43a7965d081a22e4016c753001100669a78019186247fa00cc0070096119c09b969300ba139400c8003010248a425f973d0ad21d6406a96390c5a4d9441f4019800e5af409b804b08ce017427284dd2d2621c402f806b08be4a6491980830eb200b40368ef70032001c03996d318a901b6137806c805b001c035845f0106012c24c81372d7a00d403f806f0059020e707867d0c06100c31a407f800e5af403592992466117c02f81370096119c02e807f003358e41f483fb0f9a035c1628019282901fe00396bd026e012c233805d09ca1d64035845f00be1374b498871006a01b403380732da65112039cb0d16261e6c588406d800e01cca29847f117231d40364073800e08d4217846106c211fc45c806d85c62e22035c13700ba1394b49806b04de383c3ac806d00de0bd433f864b0ca61ddcbed809080df001c1379129050e09d414790f924aa42ba036cef7000e04dc02e84e500d609bc707875900be5a4c03682f50cfe11e47398e690ca6168c0f1406bad7a04dc025849900ba01ac77b8e7700db002400396bd006a16c453c8eaf1dce111c59f80cd15bd01ae09b803500d600b677f802d003e01b43f992a106ae45ba036c07b095e3f3a035c067095e04dc81e8a7923be1fd497383b90011019e0038ad080bf001cb5e813700961264233805d09ca1374b49848f10e200d4111823f2b66061402f813f0306031475d82a1041e1d64077824306b20e4458286bd04ce5e24be9803f00ce193c33f806280cf00fc17a8063a5463bda02fc0072d7a591495a81852b6608fc025849910e20cd458286bd2f1208545ce8f9d097e49a4047405d83160072025c83908de11ac25c803b046a47fc00ec0ff00390126a228bd48083001c627402f944e28a45188a1d145e28942b08e8e805b12bc821402b800e543401880472c765af4640836106e201cc8f881e7018247aa005c3c505164dc43f992a1265e01aa004c99d003a002476e922b00165a7c89b8fc72066009c97690e326ca0e84015810f16ae23d2015d22f008e26440258b40804f001c00e80091dba2674005969f004e4b6498495fd00562644161870b0fb500ae003802b008e15a40ee8252804f001c00e80091dba40cc9158f67222e00d411f8f5b2d05002e0048edd09da0072004d0331916001c88b800902360a1c013802f003a002c8d297d71f8e050c03d87f70fba35346a580d1277244dc8f490e2801700bc6a68d4b0abe010402392d9261200b4688978d003612c410b91ab2936088c0054041800e002488b8f5b1916002e0038041235a445c017800902360a1c013899d003a35346a58eb11f8e050c03d91e50fee1fbc871882723c21f6430494670106002c8d781db0d0e49da020c007005e445c004811b050e009c00e8d4d1a9612c48d58eb11f8e050c03d87f70fde1fd441391e125ce519cbee800b0d3a46ba017cf671916001c88b800902360a1c00e903302aa00bc7e39605234a4ee46748302805f001c004811b003a445c296977525720c0a004d033003a0024258943f2355002603c8041234a322c003801d0a4e4ee49018009006a00bc0d24041800e3d9c88b80411f8e581413a828f0516438c8d58feb226d010600e8d4d1a96507402084b12a0e46aa020d3e3191500767af8edd1e76000c8d540118022588476e8d4b1a9a438c01c8c8a8023001c424923b1dba12c47e3801d047e445c8d5811b21c63d6c0088287029e24dc1549136803b011c118849f00922d02008c007047e021401a400780c60044036803500de0afc037800701e601fc3918067301e017c300806d002202b408797f90bde010400e81490d16022c02e89eb13da27cc32090368117022c037800700fe4804033868b00da603c02f80e9109203cc3918601002202b408797f90bde010403c801d0a9e15440be80c907760ad4b6d96df24320de41fe8311060e46b2045c06f000e019cbfc91ae80df001c03f920100ce1a2c036980f00be21243918011015a043cbfc85ef008201e400e8035020201bc2a7855102fa5b6c90c921d0412047c1d8406f802201b401a8101000e01fc033980f2402017c42480f30e461804056810f2ff217bc020801d029259e4247858b0d1601744f589ed13e61904824901d0532415a033c011015a010403c801d02fe40f402ec041003a00440a480ad00da00d407e82d08023017403f8007301e0044031903c80bb0104257805f00fe001c6aa9679008201b401a82eb00ba019c0d0913680cf017c008807f000e3554391806d006a019c7fa8fed1ff63fccbfc89c51ff9019e008904500220174037806680bb017403f80070d164804391806d069a01fc175801110f232cc4488f1a80df01040368035003a00447c5814f04fe0e8402f81212031019e02f800700fe1c8c03680352016450480990072ff23a1202fc00701e601fc34592010e460074061405d80fe001c15882eb002221e43459201008203a402e8b631cb5017602084af1959004600380f300fe355434592010e46010403c801d05d600441588efd01de) (q (ReplayFast.packedGroup 6 0x24c2e88dce812712b48e0408b9eea4f147a8406f800e5af441c810f247656a42a785c1096e123ca6492290b1600d403795b32482237c3e487650116040c0808f111e320114454408bad7a00d4a648839247656a42a7808b09a2123c001858b01263dbc7bc8f1b02be3d22049c0030126457c8b590191d4a44ba049c003008a0bbc3f18875283604ec8e0408b800e021679f911d220a020e2e8912080df0d9c476404b800e153c25b80352e7a588c200840d080e043c11f804b00de020c1d983f10011020e00386ef142621b450b406f800e00d4be59445013e445c79f85d12209012e003894f288a1bbc5488387149d007600c804b003a010c84f401d8032012c59685c1007611bc25b8499091e4d34268801d01aa04fc2c596bd00de383c90186031d763ad4539808504de049c390808d012200fca2a82cd0446020c0048007006a022c2888841113e14fc75b83011d55022e7398e751cda14fc135889a81074a8c01a406f800e00640258b2d0b821e0c01d846f270612dc24c934d003a0354066863f2d7a00d404187bf0f6a0e14045816b08a61004036824303fe50ac004834f00de2c140818cb08117001c59682c702b2257c6ee4083800e00640258b2d0b8200ec2379383269a126425b801d01aa5af404580930dd649043dc87b12d522c141ad84a5285609c40958ddd017e054c162808316ed024eb5e804b00764e0c045934d09ca2cb400e801901261c443b0816b00da07aca8c4093800e5af4025803b08de12dc9c1808b00322cb42e0801d269a035406697b70f9211ec3b99519160a01b4252816b0472049c1638375011a550cb63408b90f2017c041c23d0069012e003801d00325af401a810f0096153c2a285bb2b26574c9719203058a22e4424823f0012038c08d82b906ce591c24d8a1d03aa28a2025c007003a061c75a83bb0032170434087832d7a043c09f80350096088c11f96452b6606140e6936b2b26123c24c924127062e74004808304de360402292a31dda393c2e88ee6810700241b381231bb901ce13a90f28097001c00e818702fe01cc75a80190b821a04b5e810f0c7e00d402583852c8e1ee43d88083024a0fd40ff88b900120d9c0654083800e061c1c296470b821ee437996bd021e04fc2c58035082209bc162803d26d6564c7cc9455091e126426881b9011e0b34003800903960d9c6c091df07660e8c756407387564b8c09392fc8097001cb5e810f003a05fc00c85c10d02061c75a804b134e1e0c31f803500e64e0c004836700de017c7cc801705ca0d04580406f800e0b1445c806f023501ce003803d058a22e4004811b06ce01be5018a2d145228aca2282270115012e00380192b26574c2398849001e4fd416288b900dd007600e85bb0096564c9a68473001e4fd40428072809700742dd96bd0096020c01d8335069e2c12041c01d2d7a020a045c6c10139020e2dd810f006a3434004836711d101ce00382c511723434486404b894a131400e868126ba55a42dd80192d7a12f49c1967b0426123c2338271047214dc02584e5066a028c35e8083017e02140398ddc810b001c7078cb514e5020e003823f24722e745ee4073800e4d749c1956908ce0cd41ba84e5015a1e0c30b807301065f8c91c8fad017e0b1445c80850ec20eec4b1837f12a50216003861711720b144af4083800e185c06b834303c20b1c0ac957280e7001c30b80fb01ae0d0c0f082c702b2257a025c00704e208e41099383098a55a408790a70ef256ec273942b0bfe1a9c37086d30f6a196ca45839d044608fc025803f2a8609bc686810f006a3774951807300ff0ddc15e8e7080e727a44f6861913e1012e003808d025e04c40f8841508fa39340ac8ac72285007600c804b096e11bc235800f011e193400e84a48097001c00c804b2b26574c9a684731092003c68893f52fce17040888437058a22e448680730d46182c37e96a3283a0ae427f8f031dc501cea15980b2cba01be15c800880db182c117406b8d621834a15404b8032012c358860d094a1ad438c821d115e17fa025c04b00325af42e080070a824b8c0ec969300c635b4197833106b20d8c23097e706ca090c9e3806a80c7001c1b086f500d9017e003806280970064901801d8a82170200cc007026e006402585b90b6a21c4b5e9693003a000c41c818b006e48a42b4923b246e4e0ca71959b006612dc26e963901aa0174305805f00c70d64121976880bf001c34d92a7030a01ba02ec007247616d40c5973d26ca16e491496390abe341414e86e51c71007600380190b7204dc02596930b6a21c4b5e8035003a00ec26e84e508de123c25b938300ba04fc0c180cd01aa031475d959b00be088c11f95b3030a090c1508359072203bc13393010d7a3414be9829d007e018a02fc0070b6a04dc75d81830b72017c198835906c631d4bb4846102a1017e00385b5026e3aec0c194e3270616e4037842f0802118402f81ff06c244a49808d05266222e427f406f873a01b498087ab06e901b6376829d1ae1017e00385b5026e3aec0c185b9085e100423081ff06c24c0468293311172105c27f8ef680bb001c25b85b90b6a04dc19a805d00be01bc036842f2d9501be0038aae80bf0174a7184b70b725a4c2da8871026e00d402f9233022a0d849808d050176001c894806d94f22012035c0072b36) (ReplayFast.packedGroup 6 0x1124a8c807f2d01007600d82a70976003c2338015097e126410f9447046a0eac38e83a904aa0fd412c951901224ea40cd809d0011003e003801b2d7a005c01a95a9269a11cc007808d011e00741658257094a39440248007047e00d403f810f001200b60518a10803b001c239800f011a34449a695a92d7a005c00a84bf0d22007403294e3021e0024016819913660212032c01d269a12ec24c96bd1092002408786e8803b001c00d8473001e023c16f808d1a224d34ad484bb002a12fc24c821f288e5af400b8691046a591c95587b70102019404284190822098400e96e3094a1bec9bd817e811714542858b44803b001c11f80352dca520c03f800901160074508408b8116028e2428a0c8117001c02085992f95021600383b681030e6c26b4065818600d200dc00709765af400b8015097e1a4400d800f006e00ec2338d11011a190c45c82c5022600b495587b700ca591c05f40658fc2020200dc007002a02a425d96bd002e12fc348849908e64a5400d82c324520564032835b0fc20214040c00702b20b0c01a964725561edc11e8b7680cb5aa4042401b800e005405484bb093211cc94a801700ca02340478643042e0d7400d96a91a2e02040514065800e005405484bb09324a5400b84bf0d225af401a805101160d6c22982e9012202ac03280c111720b1405f8a89018701fc47740c1800e48ec05b816f031609e2055c00700a2005425d80170152126494a808b06b60ba404884bf0d22114cb9e8343058a02ac3db80bfadc60a0a055c0070145022e00380a9097e1a4411a96a906ea022c032973d014722e41628084811710bc05f4065800e2fc436c8064802f001c00a84bf0d2208d401e95930116005c96180a901465aa4059834901560c14028933b06ea0fec20480bfae8a1f2c21e809081571e442638d33015502ce003820328aa06fc32140a3800e0d741a094550c85005e003808b2b2600f400a84bb097e1a4424c821f046a5af400b93150382511cb2386e10402028c1a28389014a129412b8613014202443b087cb075a066400440a5898a4dec27340a38dc20d4406380a30036013c9b04017800e022cac9803d0976005425f8499043e08d400b80a9014a020416380b195de4cec32140a5814a34449de94548153001c1b7804f0c8502961ba805112de088468b8712802f001c0459593007a005425d84992d7a00d41af835d06b64a54321801728aa4bec491838d014a0022045c0072b2612ec24c96bd2c8a490494a809524725af401a8009014a2cb472f8103011502961b3808a81471374272834b2a310276bea80fe8133001cb5e84bb012a5914ad98b9d2b2600f400a84bf0932087c11a808d011e190c0e09447040a006c12b84c7094a04bc5a080ab0892546204ac0510422023a049c0071d5d021628d800880bf0d9402f406f800e45ac1479104809700247738e771dda3b0c2d281030b79010e0038f4c805f00249cd915e803b001c01a944518aa5f2c020873722090066003835d06d2118200ac04b003a0064b5e92a91c0a22bc00a802f269a13948518759012e010c6ac92330cfe274a021c007012e38149a684e50eb2428c01a806f010a088c4e9867f24d6117c21784610712108402181f7008213fcb1c87cc810b212404289c3000e19fc0498982810b001c08180850cfe02542178461072214742858b50812f25cc1ff8090812b001c33f82b7012710bcb0d4085af1e39f2017c0070032007445788491c0a4aa402596bd006a043c03f8085244e591cb498ddb0e0a5974239835b001e5f9c9fa82c5117200bc5014085ad7a00d400e804b1c0a22bc03f810f003201be424808b001100560038019003a22bc4248e052552012cb5e8035165a043c03780152b26155c2ae82132cba0b1445c8084802b5af401a801d009638144578b2d00fe0054037801910924aa42689693012501fe56484b100fd024e0878035012639dc0458e5d1c96201c76d4093821e23a448288ff11fa1424781408b920a23fc28488fc810b23bc564851b12ba243425881ab1ce10056003806f003a12fc11a8e05255212ec02596bd006a5d94296941d0aae1564952864b0c9a119cb498ee525ba064c0478361030a005400b846107e6080c22580072252105c633406f800e2cb400e8e05255212fc025806f2eca14b4a0e8173033e192c326845f058e0564047800f002e11ccb468dcb0aa65e145ba8d3480df001c596853b0032007445788491c0a4aa425f804b02fa0eec037959308e6003c9fa8d11011a023c16288b92fce03bc054864d0e0a12942a5873480df08d42a4806e8097007400c8037097e56a491d823500961524a65806f9bc24a941b9836d0335012e003923b003a4aa491496392b52134400c94c92cde20e425f96930c5a123c00196bd006a4a0c33f91c5072e012c03781032e5501be01a804b0b1a16f48b7404ba08626948b2401d800e007491d95a90a9e20e425b93830ad25324914803700060064b5e85c100960b0c02f8e8700de0354b15806d010a005ca2a89232b66061446f87c908f64a9a042c0072c5656a40468b4101520dcc99596a92f8a4a9a037c0072d7a006400e8003107248a4a6495a90ad248ec025854f05863a1c00484b7006a043c037822306ce02142a7858b07663e1ca2a808d0312022c010809322be40f49cd91b48127)))) (q (q (ReplayFast.packedGroup 6 0xb40458011168d01c6160884880c700ac01a801500c600dc73b4063801e018c25d85e500622bec72f406388da00ac01a80151cee018600384bb001e1b7425e898b094a1504262800324764e8c33c80610122018c29c818b114a0b8c0194063801e1b744c584a5098a10b2030c575024e120a018c02b006a005473b402b808e127c018802b00e9017e0038059021e2b24510936f1415005645780791da20054007805f0bca51140048e6f193640640228061254616d4293813f280e1562030c92f1166411202fc4b12099012e01e970f093225d46758070803b12c400cc007224900560039002802314145a6400f80224dac00a88af2b260074268800f096e123c2c596bd006a0024030807f0032000c91d96230a9e00fc01cd019208a00e4b07403f820600fc2de915f22d6057c897403fa36a47040af9140803301fc030800900224dac00a88af2b260074268800f096e123c01f96bd006a020400c85bb0096007c257802f236900660038009007a017cac980351bb617042f785410a9a020c2528063085e006405080870c85020e05d916f1dee020c27591c4810726c44ca82ff099d02061e590191cee411427584cf135e26c417f866d0c82265482887b5136d01fe030800900224dac00a88af2b26007400784b7091e00f42c596bd0abe5abc0e185b9001a01fc53c80831d9e0202041c007006a040c04195a5069202cc1118bcb2c2e4042041c00708be42b474f407f800e004400785b91bb60024b5e936b096e5abc0069593007a0054001922924764bb40ec963901aa02cc5e580912b320a740854061800e0182008c00700220186457800f00c2449403f95a92476153c6a4407f800e5f7a030c0072d7a000c7578061165a2b42030c0071d5e441400480351e7e012407f8083223901260039105001200d42da91210e6e400a01fd7cd13561802008c0072d7a00d4a22823f115e002408d80112032040c476810f1ab20454596934d246e03341c6915f1d86057448d4011800e5af401a811b00460024a22823f001e005424a80451282004401f806500920a1c03092a3095e1f8c43a81d300fe020681e85b5208901fe003800f096e002400a96bd006a040c47696f3021e24546ac9233165a0b4cbdf96c50111019677a86690cda3bcc77b966b1dda4e6c73b403f800e002401a9445047e000cad48039020623b491b810e8073413c334904c8023001c00796bd006a08fca228009092a250425b81a6801f001cb5e80350976126400786eb030a004400b94451df2002200bc00719fd004600396bd001e061437686eb06e20db425f8015007a005c3c18691290e190c01f80870021005e0039593007a5af400781850dda1bac35484bf002a35c4343958518be48ecb1192ed2e5e0e0c059400f800e12ec00a84bf0932087c11a848f2d7a003c00186870072019403f9593002e071c4e9407f800e1a1c01a823f288a01fc0048ef722de251c77c84cf0a165a4c9108501141901fe0038035288a08fc3438009023601fc6988e7680ff01244a38ef90c62214c0d44065800e005425d8499097e003c34380390cc6123cb5e80352252449c004910500ca21241e8912080cb001c0049129006a538c80181030b6223fc0d9922124665fca01cc5ef0892077a00bc007001e12ec00a84bf0932087c11a9593038e00e434387d1007a5af400b80b30f2200fc0f4863100a219fc2178086807f001c0584017800e005425f8235001e00e405486870fa200f4b5e95b3012a02645ce80872a860046318867e801f001cb5e8017002248a401f800f224a001c11f811b1de601261438936801f001cb5e8017002248a401f823f001e046c1448936801f001c02496bd0976126400b800f003a0044914803f047e002408d91051d5e4484275829516150126b5e8017002248a4032803f800e00d462a801b8962001ca2291248023001c00784bf0036005c11a96bd006a0044165923b007e511403f8049224901fe05082a48093001c256809e807f001c25d8499097e08d400d8015043e511c0078011002e0b2c91d804904de007412396bd047e1a443c18663091e00d401f86a10e3a1c4430984a5014a14ac38c923701aa01fc040880f010a023488c903503ea426a046c103208e17d481f4085a036040c8ad40818012040c769403f800e12ec24c84bf046a006c00a821f288e003c0088017059648ec024813f003a134412396bd047e1a443c1848f2a320eb4b97810f031a54140c0803f094a04ac03f83e3001100fe003810f048e08fc01a825b04ae023c01f807f15920cfc0428081228209cc04681031e89023678790090ba2402a042cb6716ba191c58b4081800e1cbc05a407f8102286450383c9140901262249771054654640c0401189761264007801d0036005cb5e80350092004200ed29529c659ba008c00700360a9c1dd800f0976005425f8499043e511c12396bd002e08fc3488783046a0074032807f0d421c4430984a5014a1c6429b80ad00220204bf18d5924661f2a008c0072d7a08fc00a84bf0d221e0c4a384bf09765af401a801102060414285851d16a62ca45a883a525562cc2008c4990022253c49e8951080e109418e893a80ff00d4a8c83ad00fe043c040ca1b1422283c503856104a2341a032c007001e12ec00a84bf0932087c00d94472d7a005c11f8235006a) (q (ReplayFast.packedGroup 6 0xd400b8009004e00a42da852708924b3c0188d45003e0d5c25887e50fd200646b487f125ce54148ef83b90aaa2b943a791cc8063005c01485b50a4e4b3c00580270892003c2ef800d027e05549b48c792a0900a60058027001200340158035005205547ba87371ea100a600580270012003c2f2800d005600d401491df00de12c439b91c08053002c00b80270012003c2f2800d005600d400f87f30fea4a84973835700ba459c7a8806f077202f4b02916f225e34cc7d940178016003c2f28de28017001c0158035001e511443c800b002e00a41f08042805300ac0038043000e00ac01a9445002e003c00585e10bb621e49bd84a5280e1554310967b0091002e003802b003600d2003c00b000e0072013c04b0051001e01580350016009c0078007021e030c476402f895e12c404d402780160074005801710f2019c00ac00f0bca0374018400b801a00ac01a8079001e009c00592bb213213840178009091e4cbc3f287f1078a12c402f80070bc2004400a85b50b760f6c1e585ef2c062524320895080bf002484c800d005600d48b591430e6e39648e0400b804e00340158035001e039402f848f093211940058009265e1fa497384b11ef245ac8a181550e6e0ee48e081692399017e007802b006a003401380e501b6046c01e85e70bbe11b400484b11ad235ac6f5937b005212946e180a100e6017a06dc00f005600d4006802701ca175c06d8d3e81cb175c2f285db0bc2046c06d8c7918f64dec1f084a52572501c901980b1e6e3dec09f91e481c753f43a59614806313842ed85e126f6503ca0c402f804e138484c803b001e03740178cb701da07b4ad3402f804e03740079099006212942e5802f01e24aec24784e1007600ac01a85b526f24da483a8449269e04fc572861502ee4a8a06ec00f213200c425285cb005e1384136949528ea13da018c527137900be2709099001e501ca3a8848804f22bc0078de30bca00340158035003e01e42eb80dd0236009c1438103006212bc1e28e9b227600bc53c95ef236903760078de30bca003401580350bae046c7a580db850e0894011815501fa00c474d4007800e0aaa06bc00704f1035600383d881a7001c4b440d1800e354a066c0070c85032e00380d28193001c0cb40c7800e2292062c0071761030e00386ee8183001c55940bf800e19ca05dc0070f9d02de00381a2816b001c74840b3800e4caa058c007287102ae00392988153001cb8940a5800e4bc2051c0072251027e0039772813b001cb1c409b800e447a04cc00718a1025e0039118811b001c890408b800e3102044c0072225021e0038fa8810b001c67d4083800e33d2040c00705d101fe003845880eb001c22f406d800e26e2035c0072239018e00382c280bb001c882404f800e090a020c007047500e6003823e8067001c25340318fee4cfc3f9402d800e447c89191070ba23d0200ac011096e0102006c02b006a005473b80070012003425f800f0062179c03184650932123c0158035245248ecb1192ed005a212401980390dd21bcc381835d06b609e4b4f962b06ce4064822903d0b1a0e8a01cc00700565bcc08789152c5609e2019c007005618b43408ddb2c721ba4087922b2506026c828402d800e003c914803125da588c91d8009001a12fc11a85e50bbe179c0318499089200b429784770c961a041e68ddb24f658e433f83dc805b32cc35e400d80c612dc00780310bca179c2328469093200ac01a8015006616d42dc94e3001a1d646ed80390de203c42bb849d09f612cc048802d08ee4bb473b402da9c6522c1a280dd246600b201cc02b006a005473b800700c612640078039270649b40188033026e560c43885b91bb6179c2f285b50eb200ac00684b708ca48a491d81f92c720174251940f009e0a7438d9336809f32ec65c80da8073001c0318031006616e46ed800f0bce17942da8759096e177c0158035002a070c73b922924764bb40fc963900ba185438b829d20a100ce03184b7006600c40318499001e179442480070072400a020cb49169e14142818a17166e2d7a019c02b006a005473b80630932003c9c1926d109212dc2c580310bca179c232848f005600d4b1180332456170474380410eca3b3402288a912e2411a020c65f2ebe0b9c251940f008100ce003800f006248a40fc802b26de588c91d806309324e0c9368849096e17942f3846508d2043c019806b0cbe5d7c173804f11861544b46963906f210ec1da404f8b8222740c08e1300830104bdb87c92aee4c02020c0072f3a11641ac930080674e0c01580350dda025c3da87b116f61dcc1ce818104720dd46558caf194a17446344031800e003c0318465093200ac01a8041047e00c40019229247609b433c80710012004425b807500fe15a405b803305861704087816f0802101c206853900da5edc2f486a70da21f241ce8773266a4a74027808e80ff001c03a8063001e11940158035008208fc24c8031000609b40388009002212dc33c9603075a01fc087904f06ce08a203fc00f000619e41368033000e48a41538003001e48ac9ce81e10b8214e425282e104ae1f249ab809080eb001c031800f08ca00ac01a8041047e1264018800304da01c40048011096e19e491d92290b6a16e40068f252c7200ccb9e85690ebe077c016c29d07b900465a586d1166e) (ReplayFast.packedGroup 6 0x3b94a9e405d91124d1401284ad18124e4c6f584892c4e13bc020402d800e009400e8007004a002c01e802c80b30074012404781560e4c01f4017800e011c0068059088e005a02cd2292476027402bc025001600f400e88f6808f48a491d809d004a002c0bd8ce1007a0074553800c808702540664005808e001401996ee800b010c0238007032a04dc0058ce10612003c01e80d3012226049dc8255000a23ba023c047000e002c0068ccd19c2340c7db404f9622144c584404b84be0202023c04b0166010c023800700163384681800f02fa23a2025c0070093009466640478726016a022c35d06b60202021c00719b1010602c84a0807f0164086403d80b2043a01dc059009d00e602c8040806b016401c4033808e00d2018c14b2571000602c8000805f002c1e7402d9d4e0032015c00b017100a6005899a800b0014006402798c60032011caab00190086005814c803f002c68d401d8016343a00dc00b198100660058bea802b002c5ef401180162efa007c00b00b20472000c021000e01ec3f992a11ee6000426893e301750036003806c8017002c0078da7001e002c0068e18801f3a54005c8e7004a0164196800f00aa54e4469800b022e00ec59692bb09c233aca0485af1a860352007c9a9001b48ac001953d1931002e007800d0066000c04c800b095a022a006c00b06120064473800d002200ec23a802500b2128423684dd09a20c5c9c580030016006c2ef801501ee02bc01f401b8022000c062400d88ea239c0128059062e00449c585d70006002c02297ad239202ec137800d00363d54011941123da606200dc47511ce009402c831700225eb405d8175094200e455a800b0ac62044443814727a62bdcb4d87a6801b32240068c72803315a40084017895a301a00ac01100061a7c00588710992041c35e4011801e01dc005c8e700160092007c00f1b4e3a54007c06d11ce009402292bb091e003c112828726e212c49518ce1028635cc64694ab11222bb2007c8e7001e01b401284a90e6600443f287f1078a12c4670889119110046473800f004a007c1ab85a8801f61bc258943f1931003601194fb23da5042005d2bb00b251b2003c007115e002c006802b006a003c004805d010e4a2c046400f800e004445780370006002c0158035299658ac00780170059003e0058011006e532c0018097095a0222003c0070016024c00c800f002a000c0638465115e16d4a3794750892172ca4a92ed0c290066005800301a10056457800b0022000c91d801501a1005e256806a802b05ec1e640118016001c049400b802200ac01a800b288a00e40068007002a005c45780190036046c0048eb900464f4c14281f500ca4d3c776401b806a3af47598103088223b449f8915014900666968008802b0eec01580350016511401c800d002a35640879233022a02b449f839b071a111c4a6837f12750056006802b006a002c01c944511da040c00880071db9004601580350016511401c800f000648a491d88af04da005423280711286251400883bb2e7a101c087893b11da03ac42582ec802300ac0058039006a5114006800f000609b4457801500e2251423289432452005c00c893f0882004491585bb021e251c0d688ec8033005c3c1842f014a01fc05488ed072a24ec08182ed129a222c46486f6802300ac0058039006a5114914800f000619e49c0894f00c615a400a8465128609b4457807122861f7c0d384b7128e004429e4017816a01d449f4015806e0184236400b801e1794006802b006a002c00b800902060054914962325da58ac0fc8e8726ca006489d90eb1f961b941d0842f014a23d200cc015245209bc00b962b25da588c004800f0bca00340158035095a43cc8a18fd52f42204c58a40178016003c2f28007002e36dc00785e507763a1c006802b006a48a491d92ed03f206040cf86e5085e02946358008802f002c0158035002a06f4b1188af228244bc7a48a9900110056005800f0bca001c6db400b801e177c006802b006a001c004800b004e005400b8c5d1c9e317c7618eb900422a641ab8eed0fd216d422492e72a0a51d49b4874f027e0ee477b4017804e002400785e50bbe179c01580352c464bb48978f491a26345454c937b228212942da83cd0892185200ac00d0056002c08780350012040c01e800f0776110400a922925da532c47b81f926ca01d447988f511860f243de8906802b009c006802b006a0024081800f0bca177c2f3803d000e31747278c5f1d8634b4010815726f62a641ab8eed0fc61fa42da887525ce11240d780a724c654140c48ef700ae16149a781788017002400785e50bbe179c01e800d005600d4003922b257642642708c5d1de6317c2478ec301be4dec75c8441051a005477685b526f251d40058449269e0df445a80c9281e21d40bc40158206074c2cc984510f6398497381b525b5002e270922b000e003c2eb937928ea4d3c3908ef50cd2187a003c00d005600d4007801f000e002c00a94450012179400b90991a8a0d5c3f287f109620f1402f401580160054270800f000e00ac00c40158016423c02e80070056003c00a80198086179401740158016423c43c8007005600d400c8015003a006a00cc00d005600d404187370031007600785e50039006635686ed1d320212005c00f001617942ef800d0056))) (q (ReplayFast.packedGroup 5 0x4e008800300120034005803d000a19f44ce800f046a51bc9dc80d30c42189401488ef11d209d401185e302f90046003802511cd00260038496800b001c00488bf000a598c02a800d0026004400c80250cda007c0174013800a598c02a8009001a002c00987070d2a009422380fd0cda2664023890280270014b3183bb00d201540048013001a09d400a8cd5004a111c0aa80fd23be1fd497381b7035e162c2cf818917424b84a6a81de802b00340029663077601a402a8009002609d433688e7002a009200fc0cf0009005600682cf00aa002c64f896d12c2011404f82bb007e25942bc4013801a002c6618cdf002a33340248cc50cda0b3c07e896d1206011404f803e8013239c00480052cc6003401280550016015c00e803d0026240c15d82fd11dd004e00680250016015c00e803d0766240c17b88f1008a084401c400991ce00141dd8069004a11343c18055001a002cb3187570c2e14ec00e803d120e240c34c88dd11ae232c4708013305e00a4474840111de0bc417d800880271f0c3da890512125204213800991da02c447840058c2e14ec002802d000e002c0068ce1004a110400480130f06007c059801d007a241c48180270f861ed448289090d7e1c2439888dd11ae232c4708857084e23b447883910065009e012800b007a00744ce800d0006338407188ff09a24f542cc802b11fa30040aa85071f060f1200fc02d000e0034670844100ad004e0168007001a00dc67040098016000c02a93b901a600a40be94f700ea244a002c74b00ea001c002874b133a338445f800d088602fc5de85b111cd00162a192b9000a150c90185510ea21d2c252940700ea18ac00486eb0e020d741ad87e1111a035a002c5510e9616d4a3793b900ea02dc0018ce10c56032c002801f157d002600480130aa6564a009c009004e1d2c70796a10c6e1d4439f8035011e011404f8012806b17bc02180588027016c01981ff01c25034af08013037e012c06c8dbb06da11fa019c2110075009e02880332a864cec1c5803a80131d2c70785ef2d4200d402e85f300b2028c8a38249288a017c2a98009097e009a004c04f0011017e3a591472d42548431b855700be0f04197966702120d84271405f8e96451c051924f272a1774b0f816105e501763a58043800e171201ac0350066010a02cc5f3097e086201bc44100ea015a00bc017005b001c4734017800e3264003801b002e009401a800d288a002c01e8c26802f001c0128017005a006c02c8783006e017406082351112252c02f84730bce0184b1b91a918120ccc5b04061801a338422084ad261a30242ec8b6080bf0094268880716c2) (q (ReplayFast.packedGroup 2 0x7401e8003033a04dc01088e88007000401680070016009401e801d0b7e013447f4001800e000c0008016800726a4000c00700360044002867d00060024006800b007a2674007801311ce0554474800104de0a2c1438ce102e6005402995390062027c5a0401580824e2408d40018002123c24a807d0ccd) (ReplayFast.packedGroup 0 0x1000e3a5400b8001005a001c012800b0612)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37545 : (runProg 6 (evenMask 217) (s37545,get4 s37545 0) p37545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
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
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h71 h72 h80 h98 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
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
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s37545 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,(R (R Z7427 u80 80) u108 108),(R u1 Z3 1)⟩,⟨Z932,Z4936,Z932,Z932⟩,⟨Z1540,Z5872,Z1540,Z1540⟩,⟨(R Z2645 u116 116),Z6833,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3689,(R (R Z7535 u52 52) u116 116),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1104,Z5033,Z1104,Z1104⟩,⟨Z1801,Z6226,Z1801,Z1801⟩,⟨Z2893,Z6947,Z2893,Z2893⟩⟩,⟨⟨Z580,(R (R Z4746 u8 8) u72 72),Z7652,Z580⟩,⟨(R Z1222 u8 8),Z5261,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2224,Z6482,Z2224,Z2224⟩,⟨(R Z3101 u108 108),Z7180,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4835 u8 8) u72 72),Z7805,(R Z720 u80 80)⟩,⟨(R u27 Z1399 27),Z5478,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2424,(R Z6716 u80 80),Z2424,Z2424⟩,⟨Z3263,Z7292,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,(R (R Z7461 u80 80) u108 108),(R u1 Z37 1)⟩,⟨Z985,Z4956,Z985,Z985⟩,⟨(R u27 Z1564 27),Z6000,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2780,(R Z6866 u108 108),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z434 65),Z3749,Z7554,(R u65 Z434 65)⟩,⟨Z1126,Z5057,Z1126,Z1126⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6306 u80 80),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2931 121),Z6968,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R Z4765 u8 8) u72 72),(R (R Z7678 u52 52) u116 116),(R (R Z643 u5 5) u45 45)⟩,⟨(R Z1250 u72 72),Z5348,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2245,(R (R Z6586 u52 52) u116 116),Z2245,Z2245⟩,⟨Z3158,(R Z7201 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z781,(R (R Z4866 u8 8) u72 72),(R Z7821 u108 108),Z781⟩,⟨Z1455,Z5606,Z1455,Z1455⟩,⟨Z2446,Z6752,Z2446,Z2446⟩,⟨Z3279,Z7329,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3547,(R Z7477 u80 80),(R u1 Z90 1)⟩,⟨(R Z1039 u116 116),Z4979,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1620,Z6046,Z1620,Z1620⟩,⟨Z2811,Z6903,Z2811,Z2811⟩⟩,⟨⟨Z489,Z3830,(R (R Z7584 u52 52) u116 116),Z489⟩,⟨Z1142,Z5093,Z1142,Z1142⟩,⟨(R u57 Z2067 57),Z6358,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2948 57),Z7004,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z672,(R (R Z4789 u8 8) u72 72),(R (R Z7723 u52 52) u116 116),Z672⟩,⟨Z1344,Z5378,Z1344,Z1344⟩,⟨Z2356,Z6620,Z2356,Z2356⟩,⟨Z3193,Z7235,Z3193,Z3193⟩⟩,⟨⟨(R u65 Z862 65),(R (R Z4888 u8 8) u72 72),(R (R Z7843 u52 52) u116 116),(R u65 Z862 65)⟩,⟨Z1503,Z5736,Z1503,Z1503⟩,⟨(R (R Z2484 u80 80) u108 108),Z6778,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3308,Z7375,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3599,(R Z7494 u108 108),(R Z164 u8 8)⟩,⟨Z1083,Z5007,Z1083,Z1083⟩,⟨(R Z1657 u80 80),Z6090,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2858 u103 103),(R (R Z6928 u52 52) u116 116),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z511,Z3880,(R Z7612 u108 108),Z511⟩,⟨(R u71 Z1188 71),Z5144,(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨(R u98 Z2161 98),(R (R Z6434 u52 52) u116 116),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2982 121),(R Z7020 u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z688,(R (R Z4809 u8 8) u72 72),Z7784,Z688⟩,⟨(R u91 Z1382 91),Z5413,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2388,(R (R Z6674 u52 52) u116 116),Z2388,Z2388⟩,⟨Z3209,Z7270,Z3209,Z3209⟩⟩,⟨⟨Z909,Z4910,Z909,Z909⟩,⟨Z1520,Z5799,Z1520,Z1520⟩,⟨(R u98 Z2584 98),(R (R Z6802 u52 52) u116 116),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3341,(R Z7403 u80 80),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3443,(R (R Z7437 u80 80) u108 108),(R u1 Z10 1)⟩,⟨(R u27 Z941 27),Z4941,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1544,Z5966,Z1544,Z1544⟩,⟨(R u101 Z2736 101),Z6850,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R u71 Z343 71),Z3696,(R Z7539 u108 108),(R u71 Z343 71)⟩,⟨Z1108,Z5039,Z1108,Z1108⟩,⟨(R (R Z1814 u97 97) u103 103),Z6260,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2900,(R Z6952 u108 108),Z2900,Z2900⟩⟩,⟨⟨Z593,(R (R Z4750 u8 8) u72 72),(R Z7660 u108 108),Z593⟩,⟨(R Z1227 u8 8),Z5318,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2229,Z6500,Z2229,Z2229⟩,⟨(R u57 Z3106 57),(R Z7188 u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z724,(R (R Z4842 u8 8) u72 72),Z7809,Z724⟩,⟨(R u91 Z1421 91),Z5491,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2434 u103 103),Z6720,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3267,(R Z7301 u80 80),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3510,(R Z7465 u80 80),(R u1 Z43 1)⟩,⟨(R Z1011 u52 52),Z4960,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u27 Z1572 27),Z6010,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2786,(R (R Z6870 u52 52) u116 116),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z450 65),Z3754,(R (R Z7561 u52 52) u116 116),(R u65 Z450 65)⟩,⟨Z1130,Z5066,Z1130,Z1130⟩,⟨(R u38 (R u37 Z1908 37) 38),(R Z6320 u80 80),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R u121 Z2935 121),(R Z6975 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z650,(R (R Z4771 u8 8) u72 72),(R (R Z7684 u52 52) u116 116),Z650⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5355,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2307 101),Z6594,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3174,Z7207,Z3174,Z3174⟩⟩,⟨⟨Z789,(R (R Z4873 u8 8) u72 72),(R Z7826 u108 108),Z789⟩,⟨Z1475,Z5647,Z1475,Z1475⟩,⟨Z2450,(R Z6757 u108 108),Z2450,Z2450⟩,⟨Z3283,(R (R Z7339 u52 52) u116 116),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3568,(R Z7481 u80 80),(R u65 Z116 65)⟩,⟨(R Z1063 u5 5),Z4985,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1628,Z6058,Z1628,Z1628⟩,⟨(R (R Z2830 u39 39) u53 53),Z6909,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z496,Z3859,Z7599,Z496⟩,⟨Z1146,Z5098,Z1146,Z1146⟩,⟨(R u121 Z2102 121),Z6378,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2954 57),Z7008,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z676,(R (R Z4794 u8 8) u72 72),Z7731,Z676⟩,⟨Z1350,Z5386,Z1350,Z1350⟩,⟨Z2362,(R Z6630 u108 108),Z2362,Z2362⟩,⟨Z3197,(R (R Z7244 u52 52) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z875 65),(R (R Z4898 u8 8) u72 72),Z7848,(R u65 Z875 65)⟩,⟨Z1507,Z5748,Z1507,Z1507⟩,⟨(R u121 Z2516 121),(R Z6784 u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3312,(R Z7380 u108 108),Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z176,Z3613,Z7501,Z176⟩,⟨(R Z1092 u69 69),Z5011,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨(R u98 Z1754 98),(R Z6174 u80 80),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2863,(R Z6934 u80 80),Z2863,Z2863⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4733 u8 8) u72 72),Z7618,(R u91 Z544 91)⟩,⟨Z1196,Z5171,Z1196,Z1196⟩,⟨Z2170,Z6442,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7025,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z702,(R (R Z4814 u8 8) u72 72),Z7788,Z702⟩,⟨(R u91 Z1387 91),Z5431,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2403 u39 39) u45 45),(R (R Z6690 u52 52) u116 116),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3233,(R Z7275 u108 108),Z3233,Z3233⟩⟩,⟨⟨Z914,Z4915,Z914,Z914⟩,⟨Z1528,Z5847,Z1528,Z1528⟩,⟨(R Z2589 u116 116),(R (R Z6814 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3355,(R Z7411 u80 80),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3449,(R Z7441 u80 80),(R u65 Z21 65)⟩,⟨(R u91 Z967 91),Z4945,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1548,Z5974,Z1548,Z1548⟩,⟨(R u101 Z2745 101),Z6857,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z3724,Z7543,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1112,Z5045,Z1112,Z1112⟩,⟨Z1823,(R (R Z6280 u52 52) u116 116),Z1823,Z1823⟩,⟨(R Z2907 u116 116),Z6956,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4756 u8 8) u72 72),Z7664,(R (R Z614 u80 80) u108 108)⟩,⟨Z1232,Z5324,Z1232,Z1232⟩,⟨Z2233,Z6514,Z2233,Z2233⟩,⟨(R u121 Z3136 121),(R Z7193 u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u71 Z761 71),(R (R Z4848 u8 8) u72 72),(R (R Z7813 u52 52) u116 116),(R u71 Z761 71)⟩,⟨(R u91 Z1425 91),Z5507,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2438,Z6725,Z2438,Z2438⟩,⟨Z3271,Z7307,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3521,(R (R Z7469 u80 80) u108 108),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1021,Z4965,Z1021,Z1021⟩,⟨(R u91 Z1586 91),Z6018,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2794,Z6876,Z2794,Z2794⟩⟩,⟨⟨Z475,Z3780,Z7567,Z475⟩,⟨Z1134,Z5076,Z1134,Z1134⟩,⟨(R u38 (R u37 Z1915 37) 38),(R (R (R Z6334 u52 52) u80 80) u116 116),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u121 Z2939 121),Z6979,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z660,(R (R Z4780 u8 8) u72 72),Z7703,Z660⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5365,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2316 101),(R Z6604 u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3179,Z7212,Z3179,Z3179⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4879 u8 8) u72 72),(R Z7830 u108 108),(R Z799 u8 8)⟩,⟨Z1494,Z5691,Z1494,Z1494⟩,⟨Z2454,(R Z6764 u80 80),Z2454,Z2454⟩,⟨Z3296,Z7362,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3574,(R (R (R Z7485 u52 52) u80 80) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4990,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1643,Z6070,Z1643,Z1643⟩,⟨Z2839,Z6914,Z2839,Z2839⟩⟩,⟨⟨Z500,Z3864,Z7604,Z500⟩,⟨Z1163,Z5111,Z1163,Z1163⟩,⟨Z2117,Z6390,Z2117,Z2117⟩,⟨(R u121 Z2974 121),(R (R Z7012 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z680,(R (R Z4798 u8 8) u72 72),(R (R Z7772 u52 52) u116 116),Z680⟩,⟨Z1356,Z5394,Z1356,Z1356⟩,⟨Z2371,(R Z6652 u108 108),Z2371,Z2371⟩,⟨Z3201,(R (R Z7261 u52 52) u116 116),Z3201,Z3201⟩⟩,⟨⟨Z894,(R (R Z4902 u8 8) u72 72),Z7852,Z894⟩,⟨Z1512,Z5752,Z1512,Z1512⟩,⟨(R u121 Z2529 121),(R (R (R Z6789 u52 52) u80 80) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3316,(R (R Z7388 u52 52) u116 116),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3619,Z7509,(R Z188 u72 72)⟩,⟨Z1096,Z5021,Z1096,Z1096⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6202,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2873,(R (R Z6939 u80 80) u108 108),Z2873,Z2873⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4737 u8 8) u72 72),Z7624,(R u91 Z554 91)⟩,⟨Z1205,Z5186,Z1205,Z1205⟩,⟨Z2209,Z6464,Z2209,Z2209⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7030,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z706,(R (R Z4826 u8 8) u72 72),Z7795,Z706⟩,⟨(R u91 Z1391 91),Z5443,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2409,(R (R Z6700 u52 52) u116 116),Z2409,Z2409⟩,⟨Z3245,Z7280,Z3245,Z3245⟩⟩,⟨⟨Z921,Z4919,Z921,Z921⟩,⟨Z1532,Z5851,Z1532,Z1532⟩,⟨(R Z2616 u52 52),(R Z6822 u108 108),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3373,(R (R Z7416 u80 80) u108 108),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3472,(R (R (R Z7457 u52 52) u80 80) u116 116),(R u65 Z31 65)⟩,⟨(R u91 Z977 91),Z4950,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1552,Z5984,Z1552,Z1552⟩,⟨Z2764,Z6861,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z411 1),Z3729,(R (R (R Z7548 u52 52) u108 108) u116 116),(R u1 Z411 1)⟩,⟨Z1122,Z5053,Z1122,Z1122⟩,⟨(R u98 Z1845 98),(R Z6294 u80 80),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u57 Z2915 57),Z6962,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z618,(R (R Z4761 u8 8) u72 72),(R Z7670 u108 108),Z618⟩,⟨Z1240,Z5340,Z1240,Z1240⟩,⟨Z2240,Z6526,Z2240,Z2240⟩,⟨(R u121 Z3143 121),(R Z7197 u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u71 Z770 71),(R (R Z4855 u8 8) u72 72),Z7817,(R u71 Z770 71)⟩,⟨(R u91 Z1429 91),Z5591,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2442,Z6729,Z2442,Z2442⟩,⟨Z3275,(R (R Z7316 u52 52) u116 116),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3539,(R (R Z7473 u80 80) u108 108),(R u65 Z69 65)⟩,⟨Z1032,Z4970,Z1032,Z1032⟩,⟨(R u91 Z1596 91),Z6034,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2803 u102 102),Z6881,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z484,Z3823,Z7572,Z484⟩,⟨Z1138,Z5084,Z1138,Z1138⟩,⟨(R (R Z2058 u102 102) u103 103),(R Z6346 u80 80),(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨(R u121 Z2943 121),(R (R Z6988 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4785 u8 8) u72 72),(R Z7716 u108 108),(R Z668 u69 69)⟩,⟨Z1321,Z5371,Z1321,Z1321⟩,⟨Z2325,Z6612,Z2325,Z2325⟩,⟨Z3184,Z7229,Z3184,Z3184⟩⟩,⟨⟨Z830,(R (R Z4883 u8 8) u72 72),(R (R Z7837 u52 52) u116 116),Z830⟩,⟨Z1499,Z5721,Z1499,Z1499⟩,⟨Z2469,(R Z6772 u108 108),Z2469,Z2469⟩,⟨Z3302,Z7371,Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z141,Z3591,Z7489,Z141⟩,⟨Z1073,Z5001,Z1073,Z1073⟩,⟨(R Z1653 u80 80),Z6080,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2853 u103 103),Z6923,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z507,Z3874,(R (R Z7608 u52 52) u116 116),Z507⟩,⟨(R u71 Z1182 71),Z5127,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u98 Z2148 98),Z6416,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2978 121),(R Z7016 u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z684,(R (R Z4803 u8 8) u72 72),(R (R (R Z7778 u52 52) u108 108) u116 116),Z684⟩,⟨(R u91 Z1378 91),Z5401,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2379 u102 102),Z6662,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3205,Z7266,Z3205,Z3205⟩⟩,⟨⟨Z905,Z4906,Z905,Z905⟩,⟨Z1516,Z5771,Z1516,Z1516⟩,⟨(R (R Z2562 u34 34) u52 52),Z6793,(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩,⟨Z3323,Z7395,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z247,Z3645,Z7531,Z247⟩,⟨Z1100,Z5027,Z1100,Z1100⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z6218 u52 52) u116 116),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R Z2884 u52 52),(R Z6943 u80 80),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z560,(R (R Z4741 u8 8) u72 72),Z7631,Z560⟩,⟨Z1212,Z5191,Z1212,Z1212⟩,⟨(R Z2219 u108 108),Z6474,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3076 u52 52),Z7034,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨Z716,(R (R Z4831 u8 8) u72 72),(R Z7800 u108 108),Z716⟩,⟨(R u27 Z1395 27),Z5463,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2415,Z6707,Z2415,Z2415⟩,⟨Z3258,(R (R Z7287 u52 52) u116 116),Z3258,Z3258⟩⟩,⟨⟨Z927,Z4926,Z927,Z927⟩,⟨Z1536,Z5861,Z1536,Z1536⟩,⟨Z2639,Z6826,Z2639,Z2639⟩,⟨Z3412,(R Z7420 u80 80),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3420,(R (R (R Z7430 u52 52) u80 80) u116 116),(R u1 Z5 1)⟩,⟨Z933,Z4937,Z933,Z933⟩,⟨Z1541,Z5954,Z1541,Z1541⟩,⟨(R u101 Z2729 101),(R (R Z6835 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3690,Z7536,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1105,Z5034,Z1105,Z1105⟩,⟨Z1811,Z6238,Z1811,Z1811⟩,⟨Z2894,Z6948,Z2894,Z2894⟩⟩,⟨⟨Z583,(R (R Z4747 u8 8) u72 72),(R Z7653 u108 108),Z583⟩,⟨(R Z1224 u8 8),Z5314,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2226,Z6484,Z2226,Z2226⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7181 u108 108),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4836 u8 8) u72 72),Z7806,(R Z721 u80 80)⟩,⟨(R u27 Z1401 27),Z5481,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2429 u103 103),Z6717,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3264,(R Z7296 u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,(R Z7462 u80 80),(R u1 Z38 1)⟩,⟨Z989,Z4957,Z989,Z989⟩,⟨(R u27 Z1565 27),(R Z6002 u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2781,(R Z6867 u108 108),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z437 65),Z3750,(R (R Z7557 u52 52) u116 116),(R u65 Z437 65)⟩,⟨Z1127,Z5058,Z1127,Z1127⟩,⟨(R u101 Z1901 101),(R Z6308 u80 80),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2932 121),Z6971,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z645,(R (R Z4766 u8 8) u72 72),Z7679,Z645⟩,⟨(R Z1251 u72 72),Z5350,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2248,(R (R Z6588 u52 52) u116 116),Z2248,Z2248⟩,⟨Z3168,Z7203,Z3168,Z3168⟩⟩,⟨⟨Z783,(R (R Z4867 u8 8) u72 72),(R Z7822 u108 108),Z783⟩,⟨Z1467,Z5628,Z1467,Z1467⟩,⟨Z2447,Z6753,Z2447,Z2447⟩,⟨Z3280,Z7335,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3550,(R Z7478 u80 80),(R u1 Z91 1)⟩,⟨(R Z1040 u116 116),Z4980,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1621,Z6050,Z1621,Z1621⟩,⟨Z2813,Z6905,Z2813,Z2813⟩⟩,⟨⟨Z491,Z3835,Z7585,Z491⟩,⟨Z1143,Z5094,Z1143,Z1143⟩,⟨(R u121 Z2093 121),Z6370,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2949 57),(R (R Z7005 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z673,(R (R Z4790 u8 8) u72 72),(R (R Z7727 u52 52) u116 116),Z673⟩,⟨Z1345,Z5380,Z1345,Z1345⟩,⟨Z2358,Z6622,Z2358,Z2358⟩,⟨Z3194,Z7239,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4892 u8 8) u72 72),(R (R Z7844 u52 52) u116 116),(R u65 Z866 65)⟩,⟨Z1504,Z5737,Z1504,Z1504⟩,⟨(R Z2485 u80 80),(R Z6780 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3309,Z7376,Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z165,Z3602,Z7495,Z165⟩,⟨Z1086,Z5008,Z1086,Z1086⟩,⟨(R Z1658 u80 80),Z6092,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2859,Z6930,Z2859,Z2859⟩⟩,⟨⟨(R u27 Z518 27),Z3881,(R (R (R Z7614 u52 52) u108 108) u116 116),(R u27 Z518 27)⟩,⟨(R u71 Z1190 71),Z5145,(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z2162,(R (R Z6436 u52 52) u116 116),Z2162,Z2162⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7021 u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z689,(R (R Z4810 u8 8) u72 72),Z7785,Z689⟩,⟨(R u91 Z1383 91),Z5414,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,(R (R Z6676 u52 52) u116 116),Z2389,Z2389⟩,⟨Z3210,Z7271,Z3210,Z3210⟩⟩,⟨⟨Z910,Z4912,Z910,Z910⟩,⟨Z1521,Z5820,Z1521,Z1521⟩,⟨Z2585,Z6803,Z2585,Z2585⟩,⟨Z3351,(R Z7405 u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3445,(R Z7438 u80 80),(R u1 Z15 1)⟩,⟨(R u27 Z945 27),Z4942,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1545,Z5968,Z1545,Z1545⟩,⟨(R u101 Z2738 101),(R (R Z6852 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3708,Z7540,(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1109,Z5040,Z1109,Z1109⟩,⟨(R Z1815 u97 97),Z6262,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2901,Z6953,Z2901,Z2901⟩⟩,⟨⟨Z605,(R (R Z4752 u8 8) u72 72),Z7661,Z605⟩,⟨Z1228,Z5319,Z1228,Z1228⟩,⟨Z2230,(R Z6506 u108 108),Z2230,Z2230⟩,⟨(R u57 Z3112 57),(R Z7189 u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z725,(R (R Z4844 u8 8) u72 72),Z7810,Z725⟩,⟨(R u91 Z1422 91),Z5503,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2435,Z6722,Z2435,Z2435⟩,⟨Z3268,(R (R (R Z7303 u52 52) u80 80) u116 116),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3512,(R Z7466 u80 80),(R u65 Z62 65)⟩,⟨(R Z1014 u52 52),Z4962,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u91 Z1580 91),Z6012,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2788,Z6871,Z2788,Z2788⟩⟩,⟨⟨Z455,Z3756,(R (R Z7562 u52 52) u116 116),Z455⟩,⟨Z1131,Z5072,Z1131,Z1131⟩,⟨(R u38 (R u37 Z1909 37) 38),(R Z6326 u80 80),(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨(R u121 Z2936 121),Z6976,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z654,(R (R Z4773 u8 8) u72 72),Z7685,Z654⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5356,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2310 101),Z6596,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3175,Z7209,Z3175,Z3175⟩⟩,⟨⟨Z790,(R (R Z4874 u8 8) u72 72),(R (R (R Z7827 u52 52) u108 108) u116 116),Z790⟩,⟨Z1481,Z5649,Z1481,Z1481⟩,⟨Z2451,(R (R Z6760 u52 52) u116 116),Z2451,Z2451⟩,⟨Z3284,Z7340,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3569,(R Z7482 u80 80),(R u65 Z117 65)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4987,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1629,Z6060,Z1629,Z1629⟩,⟨Z2834,(R Z6910 u108 108),Z2834,Z2834⟩⟩,⟨⟨Z497,Z3860,Z7600,Z497⟩,⟨Z1147,Z5099,Z1147,Z1147⟩,⟨(R u121 Z2106 121),Z6379,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2955 57),(R Z7009 u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z677,(R (R Z4795 u8 8) u72 72),(R Z7769 u108 108),Z677⟩,⟨Z1351,Z5387,Z1351,Z1351⟩,⟨Z2365,(R (R (R Z6638 u52 52) u108 108) u116 116),Z2365,Z2365⟩,⟨Z3198,Z7257,Z3198,Z3198⟩⟩,⟨⟨Z878,(R (R Z4899 u8 8) u72 72),(R (R Z7849 u52 52) u116 116),Z878⟩,⟨Z1508,Z5749,Z1508,Z1508⟩,⟨(R u121 Z2519 121),(R Z6785 u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3313,(R (R Z7384 u52 52) u116 116),Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z182,Z3614,Z7503,Z182⟩,⟨(R Z1093 u69 69),Z5013,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6186,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2867,(R Z6935 u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4734 u8 8) u72 72),(R (R Z7619 u52 52) u116 116),(R u91 Z546 91)⟩,⟨Z1201,Z5174,Z1201,Z1201⟩,⟨Z2175,Z6450,Z2175,Z2175⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7026,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z703,(R (R Z4819 u8 8) u72 72),(R (R Z7791 u52 52) u116 116),Z703⟩,⟨(R u91 Z1388 91),Z5432,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z6692 u52 52) u116 116),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3234,(R Z7276 u108 108),Z3234,Z3234⟩⟩,⟨⟨Z916,Z4916,Z916,Z916⟩,⟨Z1529,Z5848,Z1529,Z1529⟩,⟨Z2594,Z6815,Z2594,Z2594⟩,⟨Z3357,(R Z7412 u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R Z7442 u80 80),(R u65 Z22 65)⟩,⟨(R u91 Z970 91),Z4946,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1549,Z5978,Z1549,Z1549⟩,⟨(R u101 Z2746 101),Z6858,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3725,Z7544,(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1113,Z5048,Z1113,Z1113⟩,⟨Z1825,Z6284,Z1825,Z1825⟩,⟨(R Z2908 u116 116),Z6958,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4757 u8 8) u72 72),(R Z7667 u108 108),(R Z615 u108 108)⟩,⟨Z1234,Z5325,Z1234,Z1234⟩,⟨Z2235,(R (R Z6518 u52 52) u116 116),Z2235,Z2235⟩,⟨(R u121 Z3137 121),(R Z7194 u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u71 Z764 71),(R (R Z4850 u8 8) u72 72),(R (R Z7814 u52 52) u116 116),(R u71 Z764 71)⟩,⟨(R u91 Z1426 91),Z5508,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2439,Z6726,Z2439,Z2439⟩,⟨Z3272,Z7311,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3522,(R (R (R (R Z7470 u52 52) u80 80) u108 108) u116 116),(R u65 Z66 65)⟩,⟨Z1026,Z4966,Z1026,Z1026⟩,⟨(R u91 Z1590 91),Z6022,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2797,(R (R Z6878 u52 52) u116 116),Z2797,Z2797⟩⟩,⟨⟨Z480,Z3787,Z7569,Z480⟩,⟨Z1135,Z5077,Z1135,Z1135⟩,⟨Z2011,(R (R (R Z6336 u52 52) u80 80) u116 116),Z2011,Z2011⟩,⟨(R u121 Z2940 121),Z6983,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z663,(R (R Z4782 u8 8) u72 72),(R (R Z7708 u52 52) u116 116),Z663⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5366,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2317 101),Z6606,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3180,Z7219,Z3180,Z3180⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4880 u8 8) u72 72),(R Z7831 u108 108),(R Z801 u8 8)⟩,⟨Z1495,Z5699,Z1495,Z1495⟩,⟨Z2455,Z6767,Z2455,Z2455⟩,⟨Z3299,(R (R Z7366 u52 52) u116 116),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3575,(R Z7486 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1069,Z4991,Z1069,Z1069⟩,⟨Z1645,Z6072,Z1645,Z1645⟩,⟨Z2841,Z6916,Z2841,Z2841⟩⟩,⟨⟨Z501,Z3866,(R Z7605 u108 108),Z501⟩,⟨(R Z1173 u7 7),Z5115,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2129,Z6402,Z2129,Z2129⟩,⟨(R u121 Z2975 121),Z7013,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z681,(R (R Z4800 u8 8) u72 72),Z7773,Z681⟩,⟨Z1357,Z5395,Z1357,Z1357⟩,⟨Z2374,Z6654,Z2374,Z2374⟩,⟨Z3202,Z7262,Z3202,Z3202⟩⟩,⟨⟨Z896,(R (R Z4903 u8 8) u72 72),Z896,Z896⟩,⟨Z1513,Z5761,Z1513,Z1513⟩,⟨(R u121 Z2532 121),(R Z6790 u80 80),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3317,Z7389,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3620,Z7513,(R Z189 u72 72)⟩,⟨Z1097,Z5022,Z1097,Z1097⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6204,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2874,(R Z6940 u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4738 u8 8) u72 72),(R (R Z7627 u52 52) u116 116),(R u91 Z555 91)⟩,⟨Z1206,Z5187,Z1206,Z1206⟩,⟨Z2211,(R Z6466 u108 108),Z2211,Z2211⟩,⟨Z3052,(R (R Z7031 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨Z707,(R (R Z4827 u8 8) u72 72),(R Z7797 u108 108),Z707⟩,⟨(R u91 Z1392 91),Z5452,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2411,Z6702,Z2411,Z2411⟩,⟨Z3246,Z7282,Z3246,Z3246⟩⟩,⟨⟨Z922,Z4920,Z922,Z922⟩,⟨Z1533,Z5852,Z1533,Z1533⟩,⟨Z2632,Z6823,Z2632,Z2632⟩,⟨Z3375,(R Z7417 u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3473,(R Z7458 u80 80),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z979 91),Z4951,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u27 Z1554 27),Z5986,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2766,(R Z6863 u108 108),Z2766,Z2766⟩⟩,⟨⟨(R u1 Z415 1),Z3742,(R Z7549 u108 108),(R u1 Z415 1)⟩,⟨Z1123,Z5054,Z1123,Z1123⟩,⟨(R u98 Z1848 98),(R Z6298 u80 80),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u57 Z2916 57),Z6963,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4762 u8 8) u72 72),(R Z7671 u108 108),(R Z639 u5 5)⟩,⟨Z1242,Z5341,Z1242,Z1242⟩,⟨Z2241,Z6570,Z2241,Z2241⟩,⟨(R u121 Z3144 121),(R (R (R Z7198 u52 52) u80 80) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4856 u8 8) u72 72),(R Z7818 u108 108),(R Z773 u80 80)⟩,⟨(R u91 Z1430 91),Z5594,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2443,Z6730,Z2443,Z2443⟩,⟨Z3276,Z7317,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3540,(R Z7474 u80 80),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1036,Z4971,Z1036,Z1036⟩,⟨(R u91 Z1597 91),Z6038,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2804 u102 102),Z6882,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z485,Z3825,(R (R Z7574 u52 52) u116 116),Z485⟩,⟨Z1139,Z5089,Z1139,Z1139⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R Z6348 u80 80),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2944 121),Z7001,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4786 u8 8) u72 72),(R (R Z7719 u52 52) u116 116),(R Z669 u69 69)⟩,⟨Z1324,Z5372,Z1324,Z1324⟩,⟨Z2329,(R (R Z6614 u52 52) u116 116),Z2329,Z2329⟩,⟨Z3187,Z7230,Z3187,Z3187⟩⟩,⟨⟨(R u1 Z836 1),(R (R Z4885 u8 8) u72 72),(R (R Z7838 u52 52) u116 116),(R u1 Z836 1)⟩,⟨Z1500,Z5725,Z1500,Z1500⟩,⟨Z2475,Z6773,Z2475,Z2475⟩,⟨Z3304,Z7372,Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z161,Z3593,Z7490,Z161⟩,⟨Z1077,Z5003,Z1077,Z1077⟩,⟨Z1654,Z6082,Z1654,Z1654⟩,⟨(R Z2855 u103 103),Z6924,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z508,Z3875,Z7609,Z508⟩,⟨Z1183,Z5131,Z1183,Z1183⟩,⟨Z2150,Z6418,Z2150,Z2150⟩,⟨(R u121 Z2979 121),(R Z7017 u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z685,(R (R Z4805 u8 8) u72 72),(R Z7779 u108 108),Z685⟩,⟨(R u91 Z1379 91),Z5402,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2380 u102 102),Z6664,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3206,Z7267,Z3206,Z3206⟩⟩,⟨⟨Z906,Z4907,Z906,Z906⟩,⟨Z1517,Z5789,Z1517,Z1517⟩,⟨(R u98 Z2573 98),Z6794,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3325,Z7396,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z3647,(R Z7532 u108 108),(R (R Z268 u5 5) u8 8)⟩,⟨Z1101,Z5028,Z1101,Z1101⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z6220 u52 52) u116 116),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2887,(R Z6944 u80 80),Z2887,Z2887⟩⟩,⟨⟨Z565,(R (R Z4742 u8 8) u72 72),Z7632,Z565⟩,⟨Z1214,Z5192,Z1214,Z1214⟩,⟨(R Z2220 u108 108),Z6476,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3091,Z7035,Z3091,Z3091⟩⟩,⟨⟨Z717,(R (R Z4832 u8 8) u72 72),(R Z7802 u108 108),Z717⟩,⟨(R u27 Z1396 27),Z5469,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2418,Z6708,Z2418,Z2418⟩,⟨Z3259,(R (R Z7288 u52 52) u116 116),Z3259,Z3259⟩⟩,⟨⟨Z929,Z4930,Z929,Z929⟩,⟨Z1537,Z5869,Z1537,Z1537⟩,⟨(R Z2641 u116 116),Z6827,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3413,(R Z7421 u80 80),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3433,(R Z7431 u80 80),(R u1 Z6 1)⟩,⟨Z934,Z4939,Z934,Z934⟩,⟨Z1542,Z5956,Z1542,Z1542⟩,⟨(R u101 Z2732 101),Z6836,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3691,Z7537,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1106,Z5035,Z1106,Z1106⟩,⟨(R (R Z1812 u97 97) u103 103),Z6246,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2895,Z6950,Z2895,Z2895⟩⟩,⟨⟨Z585,(R (R Z4748 u8 8) u72 72),(R (R Z7656 u52 52) u116 116),Z585⟩,⟨(R Z1225 u8 8),Z5316,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2227,Z6490,Z2227,Z2227⟩,⟨(R (R Z3103 u108 108) u116 116),Z7182,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z722,(R (R Z4837 u8 8) u72 72),Z7807,Z722⟩,⟨(R u27 Z1403 27),Z5485,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2430 u103 103),Z6718,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3265,(R Z7299 u80 80),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,(R Z7463 u80 80),(R u1 Z40 1)⟩,⟨Z1001,Z4958,Z1001,Z1001⟩,⟨(R u27 Z1566 27),(R Z6004 u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2783,(R Z6868 u108 108),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z441 65),Z3752,Z7558,(R u65 Z441 65)⟩,⟨Z1128,Z5062,Z1128,Z1128⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R Z6314 u80 80),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨(R u121 Z2933 121),Z6973,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z647,(R (R Z4767 u8 8) u72 72),(R (R Z7682 u52 52) u116 116),Z647⟩,⟨(R Z1252 u72 72),Z5352,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2249,Z6590,Z2249,Z2249⟩,⟨Z3172,Z7204,Z3172,Z3172⟩⟩,⟨⟨Z784,(R (R Z4868 u8 8) u72 72),(R (R (R Z7823 u52 52) u108 108) u116 116),Z784⟩,⟨Z1469,Z5636,Z1469,Z1469⟩,⟨Z2448,Z6755,Z2448,Z2448⟩,⟨Z3281,(R Z7336 u108 108),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3563,(R (R (R Z7479 u52 52) u80 80) u116 116),(R u1 Z92 1)⟩,⟨(R Z1041 u116 116),Z4982,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1622,Z6054,Z1622,Z1622⟩,⟨Z2815,Z6906,Z2815,Z2815⟩⟩,⟨⟨Z492,Z3854,Z7597,Z492⟩,⟨Z1144,Z5095,Z1144,Z1144⟩,⟨(R u121 Z2096 121),Z6372,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2950 57),Z7006,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z674,(R (R Z4791 u8 8) u72 72),(R (R Z7728 u52 52) u116 116),Z674⟩,⟨Z1347,Z5382,Z1347,Z1347⟩,⟨Z2359,Z6624,Z2359,Z2359⟩,⟨Z3195,(R Z7241 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z868 65),(R (R Z4895 u8 8) u72 72),(R (R Z7845 u52 52) u116 116),(R u65 Z868 65)⟩,⟨Z1505,Z5744,Z1505,Z1505⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6781 u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3310,(R Z7377 u108 108),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3603,(R (R Z7497 u52 52) u116 116),(R Z166 u8 8)⟩,⟨(R Z1089 u69 69),Z5009,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨(R u98 Z1752 98),Z6096,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2861,(R Z6932 u80 80),Z2861,Z2861⟩⟩,⟨⟨(R u27 Z522 27),Z3884,(R Z7615 u108 108),(R u27 Z522 27)⟩,⟨(R u71 Z1193 71),Z5146,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u98 Z2163 98),Z6438,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7022,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z690,(R (R Z4811 u8 8) u72 72),Z7786,Z690⟩,⟨(R u91 Z1384 91),Z5415,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2392,Z6678,Z2392,Z2392⟩,⟨Z3211,(R Z7272 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z911,Z4913,Z911,Z911⟩,⟨Z1524,Z5822,Z1524,Z1524⟩,⟨(R u98 Z2586 98),Z6810,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3352,(R (R (R Z7407 u52 52) u80 80) u116 116),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3446,(R Z7439 u80 80),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u27 Z954 27),Z4943,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1546,(R Z5970 u80 80),Z1546,Z1546⟩,⟨(R u101 Z2740 101),Z6854,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z3713,Z7541,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1110,Z5041,Z1110,Z1110⟩,⟨(R (R Z1817 u97 97) u103 103),Z6264,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2905,Z6954,Z2905,Z2905⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4753 u8 8) u72 72),Z7662,(R Z612 u80 80)⟩,⟨Z1229,Z5320,Z1229,Z1229⟩,⟨Z2231,Z6510,Z2231,Z2231⟩,⟨(R u57 Z3118 57),(R Z7190 u80 80),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z727,(R (R Z4845 u8 8) u72 72),Z7811,Z727⟩,⟨(R u91 Z1423 91),Z5504,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2436,Z6723,Z2436,Z2436⟩,⟨Z3269,(R Z7304 u80 80),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,(R Z7467 u80 80),(R u65 Z63 65)⟩,⟨Z1016,Z4963,Z1016,Z1016⟩,⟨(R u91 Z1584 91),(R (R Z6014 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2790,(R (R Z6874 u52 52) u116 116),Z2790,Z2790⟩⟩,⟨⟨Z459,Z3757,(R (R Z7563 u52 52) u116 116),Z459⟩,⟨Z1132,Z5073,Z1132,Z1132⟩,⟨(R u38 (R u37 Z1913 37) 38),(R Z6328 u80 80),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u121 Z2937 121),Z6977,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z656,(R (R Z4776 u8 8) u72 72),Z7686,Z656⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5361,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2311 101),Z6600,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3177,Z7210,Z3177,Z3177⟩⟩,⟨⟨Z796,(R (R Z4876 u8 8) u72 72),(R (R (R Z7828 u52 52) u108 108) u116 116),Z796⟩,⟨Z1482,Z5656,Z1482,Z1482⟩,⟨Z2452,Z6761,Z2452,Z2452⟩,⟨Z3293,Z7347,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3570,(R (R (R Z7483 u52 52) u80 80) u116 116),(R u65 Z118 65)⟩,⟨(R (R Z1066 u5 5) u53 53),Z4988,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1636,Z6066,Z1636,Z1636⟩,⟨Z2836,Z6911,Z2836,Z2836⟩⟩,⟨⟨Z498,Z3861,(R (R Z7601 u52 52) u116 116),Z498⟩,⟨Z1148,Z5100,Z1148,Z1148⟩,⟨(R u121 Z2109 121),(R (R Z6386 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2956 57),Z7010,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z678,(R (R Z4796 u8 8) u72 72),Z7770,Z678⟩,⟨Z1354,Z5390,Z1354,Z1354⟩,⟨Z2367,(R (R (R Z6640 u52 52) u108 108) u116 116),Z2367,Z2367⟩,⟨Z3199,(R Z7258 u108 108),Z3199,Z3199⟩⟩,⟨⟨Z883,(R (R Z4900 u8 8) u72 72),(R (R Z7850 u52 52) u116 116),Z883⟩,⟨Z1509,Z5750,Z1509,Z1509⟩,⟨(R u121 Z2523 121),(R Z6787 u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3314,Z7385,Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z183,Z3615,Z7504,Z183⟩,⟨(R Z1094 u69 69),Z5014,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6190,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2868,(R Z6937 u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4735 u8 8) u72 72),Z7620,(R u91 Z548 91)⟩,⟨Z1202,Z5176,Z1202,Z1202⟩,⟨Z2193,Z6458,Z2193,Z2193⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7027 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z704,(R (R Z4822 u8 8) u72 72),(R (R Z7792 u52 52) u116 116),Z704⟩,⟨(R u91 Z1389 91),Z5436,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z6694 u52 52) u116 116),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3236,(R Z7277 u108 108),Z3236,Z3236⟩⟩,⟨⟨Z918,Z4917,Z918,Z918⟩,⟨Z1530,Z5849,Z1530,Z1530⟩,⟨Z2606,Z6820,Z2606,Z2606⟩,⟨Z3359,(R Z7414 u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3470,(R Z7453 u80 80),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z4947,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1550,Z5980,Z1550,Z1550⟩,⟨Z2748,(R (R Z6859 u52 52) u116 116),Z2748,Z2748⟩⟩,⟨⟨Z406,Z3726,Z7545,Z406⟩,⟨Z1114,Z5051,Z1114,Z1114⟩,⟨Z1827,Z6286,Z1827,Z1827⟩,⟨(R Z2910 u116 116),Z6959,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4759 u8 8) u72 72),(R Z7668 u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1236,Z5333,Z1236,Z1236⟩,⟨Z2236,(R (R Z6520 u52 52) u116 116),Z2236,Z2236⟩,⟨(R u121 Z3138 121),(R (R Z7195 u80 80) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u71 Z765 71),(R (R Z4851 u8 8) u72 72),Z7815,(R u71 Z765 71)⟩,⟨(R u91 Z1427 91),Z5535,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2440,(R (R Z6727 u52 52) u116 116),Z2440,Z2440⟩,⟨Z3273,Z7312,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,(R (R Z7471 u80 80) u108 108),(R u65 Z67 65)⟩,⟨Z1027,Z4967,Z1027,Z1027⟩,⟨(R u91 Z1591 91),Z6024,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2800 u102 102),(R (R Z6879 u52 52) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z481,Z3810,Z7570,Z481⟩,⟨Z1136,Z5078,Z1136,Z1136⟩,⟨(R (R Z2036 u8 8) u39 39),(R Z6338 u80 80),(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R u121 Z2941 121),(R Z6985 u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4783 u8 8) u72 72),(R Z7712 u108 108),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5369,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2320 101),Z6608,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3181,Z7221,Z3181,Z3181⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4881 u8 8) u72 72),(R (R Z7833 u52 52) u116 116),(R Z802 u8 8)⟩,⟨Z1496,Z5706,Z1496,Z1496⟩,⟨Z2463,Z6768,Z2463,Z2463⟩,⟨Z3300,Z7367,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,(R Z7487 u80 80),(R u65 Z129 65)⟩,⟨Z1070,Z4995,Z1070,Z1070⟩,⟨Z1647,(R Z6074 u108 108),Z1647,Z1647⟩,⟨Z2845,(R Z6917 u80 80),Z2845,Z2845⟩⟩,⟨⟨Z504,Z3868,Z7606,Z504⟩,⟨(R u71 Z1177 71),Z5116,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨Z2130,Z6406,Z2130,Z2130⟩,⟨(R u121 Z2976 121),Z7014,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z682,(R (R Z4801 u8 8) u72 72),Z7775,Z682⟩,⟨Z1358,Z5399,Z1358,Z1358⟩,⟨(R Z2376 u102 102),(R (R Z6658 u52 52) u116 116),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3203,Z7263,Z3203,Z3203⟩⟩,⟨⟨Z898,Z4904,Z898,Z898⟩,⟨Z1514,Z5765,Z1514,Z1514⟩,⟨(R Z2537 u97 97),(R Z6791 u80 80),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3319,(R (R Z7392 u52 52) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3642,(R (R Z7518 u52 52) u116 116),(R Z190 u72 72)⟩,⟨Z1098,Z5024,Z1098,Z1098⟩,⟨Z1765,Z6210,Z1765,Z1765⟩,⟨Z2875,(R Z6941 u80 80),Z2875,Z2875⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4739 u8 8) u72 72),(R (R Z7629 u52 52) u116 116),(R u91 Z557 91)⟩,⟨Z1208,Z5188,Z1208,Z1208⟩,⟨Z2214,(R Z6468 u108 108),Z2214,Z2214⟩,⟨(R Z3074 u52 52),(R (R Z7032 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z714,(R (R Z4829 u8 8) u72 72),(R Z7798 u108 108),Z714⟩,⟨(R u91 Z1393 91),Z5461,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2412,Z6704,Z2412,Z2412⟩,⟨Z3251,(R (R Z7283 u52 52) u116 116),Z3251,Z3251⟩⟩,⟨⟨Z925,Z4922,Z925,Z925⟩,⟨Z1534,Z5854,Z1534,Z1534⟩,⟨Z2633,Z6824,Z2633,Z2633⟩,⟨Z3376,(R Z7418 u80 80),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3475,(R Z7459 u80 80),Z35⟩,⟨(R u91 Z980 91),Z4953,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1559 27),Z5994,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2768,(R Z6864 u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z417 1),Z3743,Z7552,(R u1 Z417 1)⟩,⟨Z1124,Z5055,Z1124,Z1124⟩,⟨Z1851,(R Z6300 u80 80),Z1851,Z1851⟩,⟨(R u57 Z2929 57),Z6965,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z4763 u8 8) u72 72),(R (R Z7674 u52 52) u116 116),(R (R Z640 u5 5) u45 45)⟩,⟨Z1245,Z5342,Z1245,Z1245⟩,⟨Z2242,Z6572,Z2242,Z2242⟩,⟨(R u121 Z3149 121),(R Z7199 u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z778,(R (R Z4857 u8 8) u72 72),(R (R (R Z7819 u52 52) u108 108) u116 116),Z778⟩,⟨Z1446,Z5596,Z1446,Z1446⟩,⟨Z2444,Z6748,Z2444,Z2444⟩,⟨Z3277,Z7324,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3545,(R (R (R Z7475 u52 52) u80 80) u116 116),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1037 u116 116),Z4972,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u91 Z1598 91),(R Z6042 u80 80),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2805 u102 102),Z6901,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z486,Z3828,Z7575,Z486⟩,⟨Z1140,Z5090,Z1140,Z1140⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6350,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2945 121),(R Z7002 u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4787 u8 8) u72 72),Z7720,(R Z670 u69 69)⟩,⟨Z1329,Z5374,Z1329,Z1329⟩,⟨Z2341,(R (R Z6616 u52 52) u116 116),Z2341,Z2341⟩,⟨Z3188,(R Z7231 u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u1 Z842 1),(R (R Z4886 u8 8) u72 72),(R (R Z7839 u52 52) u116 116),(R u1 Z842 1)⟩,⟨Z1501,Z5734,Z1501,Z1501⟩,⟨(R Z2482 u108 108),(R (R Z6775 u52 52) u116 116),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3305,(R (R Z7373 u52 52) u116 116),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3596,Z7492,(R Z162 u8 8)⟩,⟨Z1079,Z5004,Z1079,Z1079⟩,⟨(R Z1655 u80 80),(R (R Z6086 u52 52) u116 116),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2856 u103 103),(R Z6925 u108 108),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z509,Z3876,Z7610,Z509⟩,⟨(R u71 Z1184 71),Z5136,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u98 Z2152 98),Z6420,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2980 121),(R (R (R Z7018 u52 52) u108 108) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z686,(R (R Z4806 u8 8) u72 72),Z7782,Z686⟩,⟨(R u91 Z1380 91),Z5410,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2381 u102 102),Z6666,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3207,(R (R Z7268 u52 52) u116 116),Z3207,Z3207⟩⟩,⟨⟨Z907,Z4908,Z907,Z907⟩,⟨Z1518,Z5793,Z1518,Z1518⟩,⟨Z2574,Z6798,Z2574,Z2574⟩,⟨Z3326,(R Z7398 u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z290,Z3649,Z7533,Z290⟩,⟨Z1102,Z5029,Z1102,Z1102⟩,⟨Z1799,Z6222,Z1799,Z1799⟩,⟨Z2888,(R Z6945 u80 80),Z2888,Z2888⟩⟩,⟨⟨Z576,(R (R Z4743 u8 8) u72 72),(R (R Z7639 u52 52) u116 116),Z576⟩,⟨Z1216,Z5201,Z1216,Z1216⟩,⟨(R Z2221 u108 108),(R (R Z6478 u52 52) u116 116),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7173 u80 80),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4833 u8 8) u72 72),Z7803,(R Z718 u80 80)⟩,⟨(R u27 Z1397 27),Z5473,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2420,Z6714,Z2420,Z2420⟩,⟨Z3260,Z7290,Z3260,Z3260⟩⟩,⟨⟨Z930,Z4932,Z930,Z930⟩,⟨Z1538,Z5870,Z1538,Z1538⟩,⟨(R Z2642 u116 116),Z6830,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3415,(R Z7422 u80 80),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3441,(R Z7435 u80 80),(R u1 Z9 1)⟩,⟨Z935,Z4940,Z935,Z935⟩,⟨Z1543,Z5962,Z1543,Z1543⟩,⟨(R u101 Z2734 101),Z6848,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3694,Z7538,(R (R Z298 u69 69) u102 102)⟩,⟨Z1107,Z5038,Z1107,Z1107⟩,⟨(R (R Z1813 u97 97) u103 103),Z6258,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2899,Z6951,Z2899,Z2899⟩⟩,⟨⟨Z588,(R (R Z4749 u8 8) u72 72),Z7657,Z588⟩,⟨(R Z1226 u8 8),Z5317,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2228,Z6498,Z2228,Z2228⟩,⟨Z3105,(R (R Z7184 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R Z723 u80 80),(R (R Z4838 u8 8) u72 72),(R (R Z7808 u52 52) u116 116),(R Z723 u80 80)⟩,⟨(R u27 Z1404 27),Z5490,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2432 u103 103),Z6719,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3266,(R (R Z7300 u80 80) u108 108),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R (R (R Z7464 u52 52) u80 80) u116 116),(R u1 Z41 1)⟩,⟨Z1003,Z4959,Z1003,Z1003⟩,⟨(R u27 Z1571 27),Z6006,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2784,Z6869,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z447 65),Z3753,Z7560,(R u65 Z447 65)⟩,⟨Z1129,Z5065,Z1129,Z1129⟩,⟨(R u38 (R u37 Z1907 37) 38),(R Z6318 u80 80),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u121 Z2934 121),Z6974,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z648,(R (R Z4768 u8 8) u72 72),(R (R Z7683 u52 52) u116 116),Z648⟩,⟨(R Z1253 u72 72),Z5353,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2304 101),Z6592,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3173,Z7206,Z3173,Z3173⟩⟩,⟨⟨Z787,(R (R Z4872 u8 8) u72 72),(R Z7824 u108 108),Z787⟩,⟨Z1470,Z5639,Z1470,Z1470⟩,⟨Z2449,Z6756,Z2449,Z2449⟩,⟨Z3282,Z7337,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3564,(R Z7480 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1042,Z4984,Z1042,Z1042⟩,⟨Z1626,Z6056,Z1626,Z1626⟩,⟨Z2824,Z6908,Z2824,Z2824⟩⟩,⟨⟨Z495,Z3858,(R Z7598 u108 108),Z495⟩,⟨Z1145,Z5096,Z1145,Z1145⟩,⟨(R u121 Z2100 121),(R Z6374 u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2953 57),Z7007,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z675,(R (R Z4792 u8 8) u72 72),(R (R Z7729 u52 52) u116 116),Z675⟩,⟨Z1349,Z5383,Z1349,Z1349⟩,⟨Z2361,Z6628,Z2361,Z2361⟩,⟨Z3196,Z7242,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4896 u8 8) u72 72),Z7846,(R u65 Z872 65)⟩,⟨Z1506,Z5747,Z1506,Z1506⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6782 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3311,(R (R (R Z7379 u52 52) u108 108) u116 116),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3604,Z7498,(R Z167 u8 8)⟩,⟨(R Z1091 u69 69),Z5010,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨(R u98 Z1753 98),Z6100,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2862,(R Z6933 u80 80),Z2862,Z2862⟩⟩,⟨⟨(R u91 Z541 91),Z3886,(R Z7617 u108 108),(R u91 Z541 91)⟩,⟨(R u71 Z1194 71),Z5165,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R Z2166 u108 108),Z6440,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7023 u52 52) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z691,(R (R Z4812 u8 8) u72 72),(R (R Z7787 u52 52) u116 116),Z691⟩,⟨(R u91 Z1385 91),Z5417,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2401,Z6680,Z2401,Z2401⟩,⟨Z3219,(R (R (R Z7274 u52 52) u108 108) u116 116),Z3219,Z3219⟩⟩,⟨⟨Z913,Z4914,Z913,Z913⟩,⟨Z1526,Z5834,Z1526,Z1526⟩,⟨(R u98 Z2587 98),(R Z6811 u108 108),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3353,(R Z7408 u80 80),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3447,(R (R (R Z7440 u52 52) u80 80) u116 116),(R u65 Z19 65)⟩,⟨(R u91 Z964 91),Z4944,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1547,(R Z5972 u80 80),Z1547,Z1547⟩,⟨(R u101 Z2742 101),(R Z6856 u108 108),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z3721,(R (R Z7542 u52 52) u116 116),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1111,Z5044,Z1111,Z1111⟩,⟨Z1818,(R Z6268 u108 108),Z1818,Z1818⟩,⟨(R Z2906 u116 116),(R (R Z6955 u52 52) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4755 u8 8) u72 72),(R (R Z7663 u52 52) u116 116),(R (R Z613 u80 80) u108 108)⟩,⟨Z1231,Z5323,Z1231,Z1231⟩,⟨Z2232,Z6512,Z2232,Z2232⟩,⟨(R u121 Z3132 121),(R Z7191 u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z728,(R (R Z4847 u8 8) u72 72),(R (R Z7812 u52 52) u116 116),Z728⟩,⟨(R u91 Z1424 91),Z5506,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2437,(R Z6724 u108 108),Z2437,Z2437⟩,⟨Z3270,(R Z7306 u80 80),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,(R (R Z7468 u80 80) u108 108),(R u65 Z64 65)⟩,⟨Z1018,Z4964,Z1018,Z1018⟩,⟨(R u91 Z1585 91),(R (R Z6016 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2792,Z6875,Z2792,Z2792⟩⟩,⟨⟨Z471,Z3763,Z7565,Z471⟩,⟨Z1133,Z5074,Z1133,Z1133⟩,⟨(R u38 (R u37 Z1914 37) 38),(R Z6330 u80 80),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u121 Z2938 121),(R (R Z6978 u52 52) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z657,(R (R Z4777 u8 8) u72 72),(R (R Z7701 u52 52) u116 116),Z657⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5364,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2313 101),(R Z6602 u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3178,(R (R Z7211 u52 52) u116 116),Z3178,Z3178⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4878 u8 8) u72 72),(R (R (R Z7829 u52 52) u108 108) u116 116),(R Z798 u8 8)⟩,⟨Z1493,Z5661,Z1493,Z1493⟩,⟨Z2453,Z6763,Z2453,Z2453⟩,⟨Z3295,(R (R Z7349 u52 52) u116 116),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3572,(R (R (R Z7484 u52 52) u80 80) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1067 u5 5) u53 53),Z4989,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1641,Z6068,Z1641,Z1641⟩,⟨Z2837,(R (R Z6913 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨Z499,Z3862,Z7602,Z499⟩,⟨Z1152,Z5104,Z1152,Z1152⟩,⟨(R Z2112 u97 97),(R (R Z6388 u52 52) u116 116),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2973 121),Z7011,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z679,(R (R Z4797 u8 8) u72 72),Z7771,Z679⟩,⟨Z1355,Z5393,Z1355,Z1355⟩,⟨Z2368,(R Z6644 u108 108),Z2368,Z2368⟩,⟨Z3200,Z7259,Z3200,Z3200⟩⟩,⟨⟨Z888,(R (R Z4901 u8 8) u72 72),(R (R Z7851 u52 52) u116 116),Z888⟩,⟨Z1511,Z5751,Z1511,Z1511⟩,⟨(R u121 Z2525 121),(R Z6788 u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3315,Z7387,Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z187,Z3616,(R (R Z7508 u52 52) u116 116),Z187⟩,⟨Z1095,Z5018,Z1095,Z1095⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6198,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2869,(R Z6938 u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4736 u8 8) u72 72),(R (R Z7623 u52 52) u116 116),(R u91 Z550 91)⟩,⟨Z1203,Z5177,Z1203,Z1203⟩,⟨Z2207,Z6460,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7028,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z705,(R (R Z4824 u8 8) u72 72),(R (R Z7793 u52 52) u116 116),Z705⟩,⟨(R u91 Z1390 91),Z5441,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2407 u39 39),(R (R Z6698 u52 52) u116 116),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3239,(R (R Z7279 u52 52) u116 116),Z3239,Z3239⟩⟩,⟨⟨Z920,Z4918,Z920,Z920⟩,⟨Z1531,Z5850,Z1531,Z1531⟩,⟨Z2613,Z6821,Z2613,Z2613⟩,⟨Z3372,(R Z7415 u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3471,(R Z7455 u80 80),(R u65 Z26 65)⟩,⟨(R u91 Z973 91),Z4948,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1551,Z5982,Z1551,Z1551⟩,⟨Z2753,Z6860,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z408 1),Z3727,(R Z7546 u108 108),(R u1 Z408 1)⟩,⟨Z1115,Z5052,Z1115,Z1115⟩,⟨Z1836,Z6288,Z1836,Z1836⟩,⟨(R Z2911 u116 116),Z6960,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4760 u8 8) u72 72),(R (R (R Z7669 u52 52) u108 108) u116 116),(R (R Z617 u80 80) u108 108)⟩,⟨Z1238,Z5338,Z1238,Z1238⟩,⟨Z2239,Z6522,Z2239,Z2239⟩,⟨(R u121 Z3142 121),(R Z7196 u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u71 Z768 71),(R (R Z4852 u8 8) u72 72),Z7816,(R u71 Z768 71)⟩,⟨(R u91 Z1428 91),Z5587,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2441,Z6728,Z2441,Z2441⟩,⟨Z3274,Z7314,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3525,(R (R Z7472 u80 80) u108 108),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1029,Z4968,Z1029,Z1029⟩,⟨(R u91 Z1592 91),Z6028,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2802 u102 102),(R (R Z6880 u52 52) u116 116),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z482,Z3817,(R Z7571 u108 108),Z482⟩,⟨Z1137,Z5081,Z1137,Z1137⟩,⟨Z2054,(R Z6340 u80 80),Z2054,Z2054⟩,⟨(R u121 Z2942 121),Z6986,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4784 u8 8) u72 72),(R (R (R Z7714 u52 52) u108 108) u116 116),(R Z666 u69 69)⟩,⟨Z1307,Z5370,Z1307,Z1307⟩,⟨(R u101 Z2322 101),Z6610,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3182,(R (R Z7223 u52 52) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4882 u8 8) u72 72),Z7836,(R Z803 u8 8)⟩,⟨Z1498,Z5710,Z1498,Z1498⟩,⟨Z2464,Z6771,Z2464,Z2464⟩,⟨Z3301,(R Z7370 u108 108),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R Z7488 u80 80),(R u65 Z130 65)⟩,⟨Z1072,Z4998,Z1072,Z1072⟩,⟨Z1650,Z6078,Z1650,Z1650⟩,⟨Z2847,Z6921,Z2847,Z2847⟩⟩,⟨⟨Z506,Z3873,Z7607,Z506⟩,⟨(R u71 Z1180 71),Z5125,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R Z2141 u34 34),Z6414,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R u121 Z2977 121),Z7015,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z683,(R (R Z4802 u8 8) u72 72),(R Z7776 u108 108),Z683⟩,⟨(R u27 Z1377 27),Z5400,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2377 u102 102),(R (R Z6660 u52 52) u116 116),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3204,(R Z7265 u108 108),Z3204,Z3204⟩⟩,⟨⟨Z904,Z4905,Z904,Z904⟩,⟨Z1515,Z5767,Z1515,Z1515⟩,⟨Z2541,(R Z6792 u80 80),Z2541,Z2541⟩,⟨Z3321,(R (R Z7394 u52 52) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z191,Z3644,Z7519,Z191⟩,⟨Z1099,Z5026,Z1099,Z1099⟩,⟨(R (R Z1786 u33 33) u39 39),Z6212,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2879,(R (R (R Z6942 u52 52) u80 80) u116 116),Z2879,Z2879⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4740 u8 8) u72 72),Z7630,(R u91 Z558 91)⟩,⟨Z1210,Z5190,Z1210,Z1210⟩,⟨(R Z2217 u108 108),Z6470,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3075,(R (R Z7033 u52 52) u116 116),Z3075,Z3075⟩⟩,⟨⟨Z715,(R (R Z4830 u8 8) u72 72),(R (R (R Z7799 u52 52) u108 108) u116 116),Z715⟩,⟨Z1394,Z5462,Z1394,Z1394⟩,⟨Z2414,Z6706,Z2414,Z2414⟩,⟨Z3257,Z7284,Z3257,Z3257⟩⟩,⟨⟨Z926,Z4925,Z926,Z926⟩,⟨Z1535,Z5857,Z1535,Z1535⟩,⟨Z2636,(R (R Z6825 u52 52) u116 116),Z2636,Z2636⟩,⟨Z3378,(R (R (R Z7419 u52 52) u80 80) u116 116),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3488,(R Z7460 u80 80),(R u1 Z36 1)⟩,⟨(R u91 Z982 91),Z4955,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u27 Z1560 27),Z5998,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2775 u53 53),(R (R (R Z6865 u52 52) u108 108) u116 116),(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨(R u1 Z424 1),Z3745,(R (R Z7553 u52 52) u116 116),(R u1 Z424 1)⟩,⟨Z1125,Z5056,Z1125,Z1125⟩,⟨(R u98 Z1857 98),(R Z6302 u80 80),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u121 Z2930 121),(R (R Z6967 u52 52) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R Z4764 u8 8) u72 72),Z7675,(R (R Z642 u5 5) u45 45)⟩,⟨Z1249,Z5345,Z1249,Z1249⟩,⟨Z2243,Z6578,Z2243,Z2243⟩,⟨(R u121 Z3150 121),(R Z7200 u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z780,(R (R Z4858 u8 8) u72 72),(R Z7820 u108 108),Z780⟩,⟨Z1447,Z5601,Z1447,Z1447⟩,⟨Z2445,(R Z6749 u80 80),Z2445,Z2445⟩,⟨Z3278,(R (R Z7328 u52 52) u116 116),Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z88,Z3546,(R Z7476 u80 80),Z88⟩,⟨(R Z1038 u116 116),Z4976,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1606,(R Z6044 u80 80),Z1606,Z1606⟩,⟨Z2806,(R Z6902 u80 80),Z2806,Z2806⟩⟩,⟨⟨Z488,Z3829,Z7579,Z488⟩,⟨Z1141,Z5091,Z1141,Z1141⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z6354,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨(R u57 Z2947 57),Z7003,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z671,(R (R Z4788 u8 8) u72 72),Z7721,Z671⟩,⟨Z1330,Z5375,Z1330,Z1330⟩,⟨(R Z2352 u45 45),Z6618,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z3192,(R (R Z7234 u52 52) u116 116),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4887 u8 8) u72 72),Z7840,(R u65 Z859 65)⟩,⟨Z1502,Z5735,Z1502,Z1502⟩,⟨(R (R Z2483 u80 80) u108 108),Z6776,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3306,Z7374,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3598,Z7493,(R Z163 u8 8)⟩,⟨Z1081,Z5005,Z1081,Z1081⟩,⟨(R Z1656 u80 80),(R (R Z6088 u52 52) u116 116),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2857 u103 103),Z6926,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z510,Z3879,Z7611,Z510⟩,⟨(R u71 Z1186 71),Z5141,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨(R u98 Z2160 98),Z6426,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2981 121),(R Z7019 u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z687,(R (R Z4807 u8 8) u72 72),(R (R Z7783 u52 52) u116 116),Z687⟩,⟨(R u91 Z1381 91),Z5412,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,Z6672,Z2382,Z2382⟩,⟨Z3208,Z7269,Z3208,Z3208⟩⟩,⟨⟨Z908,Z4909,Z908,Z908⟩,⟨Z1519,Z5798,Z1519,Z1519⟩,⟨(R u98 Z2577 98),(R Z6799 u108 108),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3339,(R Z7400 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3651,Z7534,(R (R Z294 u69 69) u72 72)⟩,⟨Z1103,Z5032,Z1103,Z1103⟩,⟨Z1800,Z6224,Z1800,Z1800⟩,⟨Z2889,Z6946,Z2889,Z2889⟩⟩,⟨⟨Z578,(R (R Z4744 u8 8) u72 72),Z7640,Z578⟩,⟨Z1219,Z5207,Z1219,Z1219⟩,⟨Z2222,(R (R Z6480 u52 52) u116 116),Z2222,Z2222⟩,⟨(R Z3100 u116 116),Z7177,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4834 u8 8) u72 72),(R (R Z7804 u52 52) u116 116),(R Z719 u80 80)⟩,⟨(R u27 Z1398 27),Z5474,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2421,Z6715,Z2421,Z2421⟩,⟨Z3262,Z7291,Z3262,Z3262⟩⟩,⟨⟨Z931,Z4933,Z931,Z931⟩,⟨Z1539,Z5871,Z1539,Z1539⟩,⟨(R Z2644 u116 116),(R Z6832 u108 108),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3417,(R Z7426 u80 80),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37545 ok37545)
