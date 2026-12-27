import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s39226 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68727732019293) (lf 738671708655091732) (lf 155653)) (node (lf 125906229469349) (lf 3506553) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744801) (lf 900818886352863260) (lf 141300197744801) (lf 141300197744801)) (node (lf 59930430971941) (lf 9372063005305799114848) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 95668115988614) (lf 70926889525313) (lf 990879885126303776) (lf 95668115988614)) (node (lf 12819243183) (lf 1144021518340046878) (lf 12819243183) (lf 12819243183)) (node (lf 876621) (lf 9298275992726942973982) (lf 876621) (lf 876621)) (node (lf 128108608659657) (lf 16577232932) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 84628054252200188107210772) (lf 3490073) (lf 1044938474622844988) (lf 84628054252200188107210772)) (node (lf 9002857884217955877012) (lf 1116999922454822970) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134155184283796) (lf 900822184887795756) (lf 134155184283796) (lf 134155184283796)) (node (lf 69826572574767) (lf 81373255860236) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 122608365609119) (lf 3244363) (lf 1153042459476590680) (lf 122608365609119)) (node (lf 68723570860061) (lf 864774695634173976) (lf 68723570860061) (lf 68723570860061)) (node (lf 105181121517887267174711324) (lf 9150539925943575281722) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2056403) (lf 8559982882616152113166) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1335443) (lf 141304224719085) (lf 8117459186528457113620) (lf 1335443)) (node (lf 15503532199) (lf 3211649) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 1026930672914726940) (lf 565315) (lf 565315)) (node (lf 134706081079461) (lf 1112473779751305228) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1812111379) (lf 141304358772929) (lf 96768029491236) (lf 1812111379)) (node (lf 1450033) (lf 1116985074618228776) (lf 1450033) (lf 1450033)) (node (lf 1925315) (lf 9150395800859894513704) (lf 1925315) (lf 1925315)) (node (lf 132506789159081) (lf 1466436) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 102815008776339) (lf 3457321) (lf 1044943972181000260) (lf 102815008776339)) (node (lf 2023615) (lf 1026930679290298440) (lf 2023615) (lf 2023615)) (node (lf 48934106603545) (lf 1135017065582231596) (lf 48934106603545) (lf 48934106603545)) (node (lf 9372026984762366017742) (lf 8117288045344570212364) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 35736342749213) (lf 3342685) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557187765) (lf 9372026936926361485336) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658228184424664186958) (lf 8855446067257749012544) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 7852433461) (lf 8781442890692871716878) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 11074117765) (lf 2089087) (lf 90170288537626) (lf 11074117765)) (node (lf 101716705222821) (lf 1116999920173121560) (lf 101716705222821) (lf 101716705222821)) (node (lf 98530627489893313900199942) (lf 1080987063388209180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 1112518859728715788) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83418980840614172431630340) (lf 3162371) (lf 129753378816036) (lf 83418980840614172431630340)) (node (lf 106114751783081) (lf 138551552344108) (lf 106114751783081) (lf 106114751783081)) (node (lf 5302181903) (lf 7822320299542938452008) (lf 5302181903) (lf 5302181903)) (node (lf 16846282987) (lf 2023512) (lf 16846282987) (lf 16846282987))) (node (node (lf 51131384569883) (lf 3424567) (lf 120959567364166) (lf 51131384569883)) (node (lf 12416622761) (lf 1026938375871692886) (lf 12416622761) (lf 12416622761)) (node (lf 66526426767385) (lf 1117018059967332396) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926084153393) (lf 8117414146134136815628) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 123708011454617) (lf 3359079) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341791) (lf 864783491727163420) (lf 4228341791) (lf 4228341791)) (node (lf 9371950412022486253726) (lf 8412679177889687191624) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2089207) (lf 127552879132686) (lf 2089207) (lf 2089207)))) (node (node (node (lf 4899282969) (lf 9408965512754617893054) (lf 129752707727386) (lf 4899282969)) (node (lf 26941055082509) (lf 126456924258332) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528773) (lf 1144052852273938460) (lf 4899528773) (lf 4899528773)) (node (lf 57731273269289) (lf 16577151002) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10671562903) (lf 3260685) (lf 108863462883376) (lf 10671562903)) (node (lf 1482805) (lf 954870335466537012) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 8855464068462118993960) (lf 14698602707) (lf 14698602707)) (node (lf 110016824881924623227781164) (lf 1112511168515915868) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 18144022454287) (lf 3522881) (lf 122060555403356) (lf 18144022454287)) (node (lf 12685107355) (lf 1135032463510175844) (lf 12685107355) (lf 12685107355)) (node (lf 14967070931) (lf 7084387492795500675124) (lf 14967070931) (lf 14967070931)) (node (lf 1085498367919587504) (lf 990868890010189836) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 29139809902627) (lf 3244399) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738221944865) (lf 123151745122332) (lf 35738221944865) (lf 35738221944865)) (node (lf 141302345490593) (lf 9372062992111659581512) (lf 141302345490593) (lf 141302345490593)) (node (lf 2056315) (lf 5903651739295679725588) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 286731) (lf 70926889361469) (lf 792714902841458708) (lf 286731)) (node (lf 1026919682362613922) (lf 3375485) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 141300197728433) (lf 954865381221548060) (lf 141300197728433) (lf 141300197728433)) (node (lf 59930162274341) (lf 9150666049822886068324) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 927837191354310790) (lf 70926620958785) (lf 108862389141536) (lf 927837191354310790)) (node (lf 131403519221927) (lf 810740296400142376) (lf 131403519221927) (lf 131403519221927)) (node (lf 647179) (lf 900812289283031080) (lf 647179) (lf 647179)) (node (lf 132506789404841) (lf 16577331248) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 87971199107220) (lf 3277083) (lf 108864268189756) (lf 87971199107220)) (node (lf 319511) (lf 954870336271843392) (lf 319511) (lf 319511)) (node (lf 103367511405016791359471638) (lf 1116994970222805036) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826438291503) (lf 5903651734897633214476) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 122608365592731) (lf 3391829) (lf 8781713156148537688168) (lf 122608365592731)) (node (lf 35738221912093) (lf 1134990677302935576) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218701) (lf 8486529196882861523002) (lf 139103322218701) (lf 139103322218701)) (node (lf 1728691) (lf 8117288046444081840142) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1089541) (lf 141304224653501) (lf 127553281785876) (lf 1089541)) (node (lf 15503581351) (lf 107212584615960) (lf 15503581351) (lf 15503581351)) (node (lf 1630403) (lf 1135017065582231580) (lf 1630403) (lf 1630403)) (node (lf 1099008066820260004) (lf 1112492471449255948) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10403111059) (lf 141304224686305) (lf 846766894463025188) (lf 10403111059)) (node (lf 35737416622121) (lf 107214061027372) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241755205) (lf 7822257249148155150376) (lf 6241755205) (lf 6241755205)) (node (lf 8855486620552901755048) (lf 16576610372) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 119859250970779) (lf 3440943) (lf 15570108484) (lf 119859250970779)) (node (lf 9076653869361316282518) (lf 1135017070347386952) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 66526426882121) (lf 1080980466318344236) (lf 66526426882121) (lf 66526426882121)) (node (lf 9372026984762097385646) (lf 738667309266403340) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6509830175) (lf 3277151) (lf 6509830175) (lf 6509830175)) (node (lf 105565801365684) (lf 954849988058529820) (lf 105565801365684) (lf 105565801365684)) (node (lf 123710025195735) (lf 9150666030031676768320) (lf 123710025195735) (lf 123710025195735)) (node (lf 16712114357) (lf 8560136005003482988558) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 122887) (lf 115457138711704186634747966) (lf 846761396904886298) (lf 122887)) (node (lf 828759099802173604) (lf 107213658325020) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 127008023060679) (lf 1035953265466703900) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266164902) (lf 12013649934) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516071190661) (lf 3514795) (lf 1071946878650351652) (lf 99516071190661)) (node (lf 105564995961000) (lf 900827139535339566) (lf 105564995961000) (lf 105564995961000)) (node (lf 14966972615) (lf 8855337967672552390696) (lf 14966972615) (lf 14966972615)) (node (lf 1941613) (lf 16577708126) (lf 1941613) (lf 1941613))) (node (node (lf 33537319477261) (lf 3359035) (lf 130855172161606) (lf 33537319477261)) (node (lf 12953526425) (lf 1135024766928781398) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 1117024657037197356) (lf 1794139) (lf 1794139)) (node (lf 132507192107241) (lf 990868890010025996) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 123158188531870) (lf 3539303) (lf 123158188531870) (lf 123158188531870)) (node (lf 8523341855) (lf 1026913080728420380) (lf 8523341855) (lf 8523341855)) (node (lf 53332690051105) (lf 8855446071655795523656) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926621024345) (lf 990869989521817614) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 221195) (lf 70927023841377) (lf 999883785980543002) (lf 221195)) (node (lf 59926672416781) (lf 139651063988252) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745221) (lf 954849988058644510) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738633) (lf 1112492472791433248) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14429642899) (lf 3211535) (lf 127555160834096) (lf 14429642899)) (node (lf 93091568025198314593337364) (lf 1035935128759353396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133264076869) (lf 8855473075661373751336) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104127590605) (lf 1112518865902731368) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 52228882915343) (lf 3227973) (lf 140752253354076) (lf 52228882915343)) (node (lf 16845856923) (lf 1135033563021803622) (lf 16845856923) (lf 16845856923)) (node (lf 16846119067) (lf 7822320306140008218676) (lf 16846119067) (lf 16846119067)) (node (lf 1007733) (lf 8781695091172493295628) (lf 1007733) (lf 1007733))) (node (node (lf 55528894308389) (lf 3441009) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862469153) (lf 136347495268380) (lf 70922862469153) (lf 70922862469153)) (node (lf 140752589668512) (lf 9298185950421209350228) (lf 140752589668512) (lf 140752589668512)) (node (lf 8523833403) (lf 84672327663636) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 77978150488493595035746308) (lf 114852675792889672658288700) (lf 846758098370002964) (lf 77978150488493595035746308)) (node (lf 1026919682362613892) (lf 3506557) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 141300197695649) (lf 1080966172666970140) (lf 141300197695649) (lf 141300197695649)) (node (lf 107598678058756990325784612) (lf 9150666050922397696102) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 270351) (lf 141304359002361) (lf 127554087092256) (lf 270351)) (node (lf 11745419407) (lf 900827139132686376) (lf 11745419407) (lf 11745419407)) (node (lf 1695949) (lf 1080956277062205480) (lf 1695949) (lf 1695949)) (node (lf 136905372803301) (lf 135802303053884) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 101165808427156) (lf 3473695) (lf 127555966140476) (lf 101165808427156)) (node (lf 1515687) (lf 1035935129564659776) (lf 1515687) (lf 1515687)) (node (lf 1108007568553951430) (lf 1135012667535654956) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140203907735783) (lf 84671790792716) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8191075032088930599054) (lf 3490135) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570810925) (lf 8265042148516679974936) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135030266232520908) (lf 9298194943326812946490) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8121131109) (lf 90169483231246) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 565253) (lf 139104664395965) (lf 1153002877057957908) (lf 565253)) (node (lf 3288670245) (lf 900827138058944536) (lf 3288670245) (lf 3288670245)) (node (lf 97926681115943860034904130) (lf 1026937269984591900) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 61029942616135) (lf 9395658764) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1220629) (lf 141303956119745) (lf 990882084149559332) (lf 1220629)) (node (lf 3288703017) (lf 109964249595948) (lf 3288703017) (lf 3288703017)) (node (lf 6241755149) (lf 8855274917277769089064) (lf 6241755149) (lf 6241755149)) (node (lf 1925227) (lf 135805256138820) (lf 1925227) (lf 1925227))) (node (node (lf 18143888236557) (lf 3375413) (lf 127550328864836) (lf 18143888236557)) (node (lf 3825639449) (lf 1026937276360065108) (lf 3825639449) (lf 3825639449)) (node (lf 66526963769429) (lf 1144031961552699436) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926084202605) (lf 792710504794947596) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 6509830173) (lf 3440993) (lf 6509830173) (lf 6509830173)) (node (lf 138551150198964) (lf 1080950779503951900) (lf 138551150198964) (lf 138551150198964)) (node (lf 140202833862815) (lf 9372062987713613070400) (lf 140202833862815) (lf 140202833862815)) (node (lf 16443547861) (lf 1044913185855406094) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208351879) (lf 141304358887615) (lf 10335322138) (lf 11208351879)) (node (lf 1044936280432255142) (lf 107214866432028) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8486466157489772093634) (lf 1117019159478976540) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500755045) (lf 1112516660839645198) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 954862087250813074) (lf 3211529) (lf 8707709976285125509168) (lf 954862087250813074)) (node (lf 1080969475564880040) (lf 1026927929101942830) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14966972559) (lf 9150539916047970631720) (lf 14966972559) (lf 14966972559)) (node (lf 62129722662957) (lf 16577822828) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 51129237020685) (lf 3522875) (lf 1071965570348023878) (lf 51129237020685)) (node (lf 16711622809) (lf 1080987068958376032) (lf 16711622809) (lf 16711622809)) (node (lf 6241869851) (lf 8412616113201252728878) (lf 6241869851) (lf 6241869851)) (node (lf 132507192074417) (lf 8560181039900245147660) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6644080675) (lf 3342697) (lf 6644080675) (lf 6644080675)) (node (lf 17114341567) (lf 1134999473395925020) (lf 17114341567) (lf 17114341567)) (node (lf 70925010313305) (lf 8855464086054305038408) (lf 70925010313305) (lf 70925010313305)) (node (lf 113643491687329514818043960) (lf 8560280120191559106574) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1155204) (lf 70927023808577) (lf 90170691190816) (lf 1155204)) (node (lf 59927477723149) (lf 878307491057238046) (lf 59927477723149) (lf 59927477723149)) (node (lf 15570903238) (lf 1134993975837818910) (lf 15570903238) (lf 15570903238)) (node (lf 66528037642281) (lf 16577200160) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7895918115861830975622) (lf 3178773) (lf 990888681219489840) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 1144021519816441908) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 9372026945722454507560) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135039063399416012) (lf 78074720927756) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 88521357615255) (lf 3162439) (lf 140752387571806) (lf 88521357615255)) (node (lf 35738222026797) (lf 1135039060579942512) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555767837) (lf 9371954894725486215220) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056437) (lf 81373390077966) (lf 2056437) (lf 2056437))) (node (node (lf 88255274378863047984037892) (lf 3391859) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96718788228421268288176160) (lf 954858784151683100) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15772459235) (lf 9371954913417183887446) (lf 15772459235) (lf 15772459235)) (node (lf 16980598971) (lf 6936696429023057936404) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1597573) (lf 141304224768189) (lf 81369766592532) (lf 1597573)) (node (lf 6912598055) (lf 3408255) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595545760) (lf 1080969471201902620) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 130307497681061) (lf 9372081032898448162936) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 401421) (lf 141304358969585) (lf 999887084515426336) (lf 401421)) (node (lf 16040452239) (lf 1026927928699289640) (lf 16040452239) (lf 16040452239)) (node (lf 1695939) (lf 8412499016312405999656) (lf 1695939) (lf 1695939)) (node (lf 136904835899561) (lf 1112516663926652988) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 85232590831888008332066826) (lf 3326245) (lf 990895278289256508) (lf 85232590831888008332066826)) (node (lf 1466535) (lf 1144021520621748288) (lf 1466535) (lf 1466535)) (node (lf 9076798001593970114710) (lf 1026930672914726956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140203773485231) (lf 6936696424625011425292) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8191210140077751713934) (lf 3195229) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95509714830349899919687724) (lf 8265105198911463276568) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 69825498701911) (lf 8265042170506912530496) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389566549) (lf 96766553096206) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 2483200005) (lf 9445872513900345000124) (lf 87971265249306) (lf 2483200005)) (node (lf 89464347826477860678582308) (lf 1008913529116033048) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 97926681115943859833552900) (lf 1008923970718318620) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108608643271) (lf 135799081992204) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 46732801187861) (lf 9482770506747171569856) (lf 11006574628) (lf 46732801187861)) (node (lf 62126769446953) (lf 125357412614188) (lf 62126769446953) (lf 62126769446953)) (node (lf 15906480269) (lf 7822284270745919422504) (lf 15906480269) (lf 15906480269)) (node (lf 15906726115) (lf 13289021510) (lf 15906726115) (lf 15906726115))) (node (node (lf 33537051025429) (lf 3506485) (lf 1062977062656868420) (lf 33537051025429)) (node (lf 8120705081) (lf 1135023667417153620) (lf 8120705081) (lf 8120705081)) (node (lf 66526426865689) (lf 1135030259721961516) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926084202545) (lf 8707655913298387664908) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 6510092321) (lf 3391845) (lf 6510092321) (lf 6510092321)) (node (lf 4362592303) (lf 92361929850908) (lf 4362592303) (lf 4362592303)) (node (lf 8265145767599913156766) (lf 8855392028460266979400) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1040503) (lf 8560181040999756775438) (lf 1040503) (lf 1040503)))) (node (node (node (lf 891803995751956615) (lf 9445881521099734106334) (lf 10335485978) (lf 891803995751956615)) (node (lf 15704998062) (lf 116561319460892) (lf 15704998062) (lf 15704998062)) (node (lf 8486466157489704943750) (lf 1135039055815114780) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243913) (lf 12013699092) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1237015) (lf 3326217) (lf 990888681219326000) (lf 1237015)) (node (lf 1482931) (lf 1144021519413788718) (lf 1482931) (lf 1482931)) (node (lf 6107619411) (lf 9150593959243499175976) (lf 6107619411) (lf 6107619411)) (node (lf 110016824881924623630630956) (lf 17181892736) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 85837127663781805736280084) (lf 3350935) (lf 15570108504) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665754) (lf 1144037463741677664) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967087323) (lf 9298113871936450363438) (lf 14967087323) (lf 14967087323)) (node (lf 141303419347121) (lf 127552744914956) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1368227) (lf 3260781) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 102258474057756) (lf 12819226783) (lf 12819226783)) (node (lf 12987084341976450662432) (lf 9150620998433449492552) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9445854497302812360888) (lf 8707908115977032499214) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 13691363460) (lf 70926889590897) (lf 8117360113933724549152) (lf 13691363460)) (node (lf 11142328850567662002214) (lf 1026927928028200990) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 15570903238) (lf 9150485867354883948574) (lf 15570903238) (lf 15570903238)) (node (lf 108807751456828358694338600) (lf 98417297096740) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 48930482233365) (lf 3293461) (lf 8781695110963702595632) (lf 48930482233365)) (node (lf 6936804533563976614036) (lf 963877535123947578) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 120960574963860) (lf 864790088797028396) (lf 120960574963860) (lf 120960574963860)) (node (lf 62129856929895) (lf 6051198665889813790732) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 88521357582479) (lf 3293511) (lf 130857722298476) (lf 88521357582479)) (node (lf 33539064504349) (lf 1144052856904466556) (lf 33539064504349) (lf 33539064504349)) (node (lf 105181121531399715726983244) (lf 8265096210403906191418) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056439) (lf 693632412504244238) (lf 2056439) (lf 2056439))) (node (node (lf 99517145063587) (lf 3408249) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115691421857) (lf 1135002771930857500) (lf 106115691421857) (lf 106115691421857)) (node (lf 8634112179769926238370) (lf 9150666047623862812768) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 16846119099) (lf 8707583860102396117012) (lf 16846119099) (lf 16846119099)))))) (node (node (node (node (node (lf 286725) (lf 70926889558109) (lf 8117306064141126238228) (lf 286725)) (node (lf 125905424130181) (lf 3539321) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115557171377) (lf 1144013269854748700) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731139018789) (lf 9372081019704308629600) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 113260302033030) (lf 70926889394241) (lf 999887084515262496) (lf 113260302033030)) (node (lf 11879702671) (lf 107213658357800) (lf 11879702671) (lf 11879702671)) (node (lf 647235) (lf 810740295393443880) (lf 647235) (lf 647235)) (node (lf 128108608659625) (lf 98418102403120) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 88520954929301) (lf 3162395) (lf 1062952873400762428) (lf 88520954929301)) (node (lf 516153) (lf 1135014320964337722) (lf 516153) (lf 516153)) (node (lf 1761367) (lf 954865381221548076) (lf 1761367) (lf 1761367)) (node (lf 69826438324327) (lf 8117234002149041668108) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 87421577519247) (lf 3260747) (lf 1044957166320730200) (lf 87421577519247)) (node (lf 35738221977645) (lf 900803493190008856) (lf 35738221977645) (lf 35738221977645)) (node (lf 105181121531399715324264476) (lf 9298113878533520130106) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2056371) (lf 8781343811501069385742) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1597587) (lf 141304224719069) (lf 9932832788) (lf 1597587)) (node (lf 11745419427) (lf 3309953) (lf 11745419427) (lf 11745419427)) (node (lf 581699) (lf 1035937872303685660) (lf 581699) (lf 581699)) (node (lf 1099008067021611234) (lf 1112477078286237708) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 10134659219) (lf 141304224751857) (lf 792723700276658212) (lf 10134659219)) (node (lf 26941189365801) (lf 1116999921246863400) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925339) (lf 9297969753449839362088) (lf 1925339) (lf 1925339)) (node (lf 136904835670185) (lf 974916) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 120409073901723) (lf 3522857) (lf 720964) (lf 120409073901723)) (node (lf 1368215) (lf 1035937878545055816) (lf 1368215) (lf 1368215)) (node (lf 53332287348809) (lf 1144024264971190316) (lf 53332287348809) (lf 53332287348809)) (node (lf 9372026984762366017710) (lf 8781370831999322030092) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 35736342749209) (lf 3162463) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472891) (lf 756691601501437980) (lf 139101174472891) (lf 139101174472891)) (node (lf 105784551419033653416149022) (lf 9150593972437638709312) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980582645) (lf 846754799835119630) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 11074183301) (lf 70927023726687) (lf 792718201376342042) (lf 11074183301)) (node (lf 128104984289445) (lf 1135014318682636312) (lf 128104984289445) (lf 128104984289445)) (node (lf 98531217785703672605851654) (lf 1117015860944044060) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 1112519959240359948) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 83418980840616371454885892) (lf 3227907) (lf 130852890460196) (lf 83418980840616371454885892)) (node (lf 132503030849705) (lf 139651063988268) (lf 132503030849705) (lf 132503030849705)) (node (lf 7449862223) (lf 8265042157312772997160) (lf 7449862223) (lf 7449862223)) (node (lf 1958123) (lf 14765416540) (lf 1958123) (lf 1958123))) (node (node (lf 18143888187405) (lf 3473719) (lf 122059079008326) (lf 18143888187405)) (node (lf 12416622745) (lf 1035945575126450262) (lf 12416622745) (lf 12416622745)) (node (lf 103971162662587912732344344) (lf 1135032458745249836) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 111225898279995991999184944) (lf 891789696731480076) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 105563922088088) (lf 3408231) (lf 105563922088088) (lf 105563922088088)) (node (lf 8523341883) (lf 900812289282998300) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 9150548940839411433544) (lf 1843297) (lf 1843297)) (node (lf 2023655) (lf 129751902421006) (lf 2023655) (lf 2023655)))) (node (node (node (lf 9740205152083657146372) (lf 2105473) (lf 130852219371546) (lf 9740205152083657146372)) (node (lf 59926672416805) (lf 131954482479132) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745223) (lf 6862945487022662680606) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642341) (lf 1112510064575086618) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10268893319) (lf 3293453) (lf 11811881008) (lf 10268893319)) (node (lf 33538930286613) (lf 963877534721294388) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 9150611973642008690728) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091627) (lf 1112516666074136668) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 52229017165851) (lf 3547567) (lf 127558113624156) (lf 52229017165851)) (node (lf 16845873339) (lf 1144039662764933220) (lf 16845873339) (lf 16845873339)) (node (lf 16846151899) (lf 9297996781644673400884) (lf 16846151899) (lf 16846151899)) (node (lf 1153054011731837104) (lf 8191345237617185357836) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 29140078338083) (lf 3260783) (lf 29140078338083) (lf 29140078338083)) (node (lf 70922862567473) (lf 125351036813340) (lf 70922862567473) (lf 70922862567473)) (node (lf 141302345474209) (lf 8265105231896812109908) (lf 141302345474209) (lf 141302345474209)) (node (lf 8523849851) (lf 6936669407425293664276) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 286739) (lf 68727329366109) (lf 96766955749396) (lf 286739)) (node (lf 1026913085091496068) (lf 3391869) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 141300197728417) (lf 1008908577555300380) (lf 141300197728417) (lf 141300197728417)) (node (lf 107598678076773038304280644) (lf 9372026978707803340900) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 122893) (lf 70926084087873) (lf 10738139168) (lf 122893)) (node (lf 105015240155279) (lf 878300894658461736) (lf 105015240155279) (lf 105015240155279)) (node (lf 876611) (lf 1008898681950535720) (lf 876611) (lf 876611)) (node (lf 136904835915977) (lf 1112510066051481648) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 828750302635278484) (lf 3490077) (lf 12617187388) (lf 828750302635278484)) (node (lf 93696104730989123072213014) (lf 963877535526600768) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 103367511432038939215052822) (lf 1135009369000722476) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 110621361578709332567834702) (lf 6493947545257412608012) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 122606218043535) (lf 3359063) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311917) (lf 7379481339386699038744) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976811344076) (lf 9150611983537613340730) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9224480056518695862450) (lf 6493992582353198022670) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 106501) (lf 141304224522429) (lf 129752305074196) (lf 106501)) (node (lf 15503515783) (lf 878300893584719896) (lf 15503515783) (lf 15503515783)) (node (lf 1728707) (lf 1144024264971190300) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611172) (lf 98415686483980) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 14161207443) (lf 141304224686273) (lf 103365099356196) (lf 14161207443)) (node (lf 3288719401) (lf 107214463729708) (lf 3288719401) (lf 3288719401)) (node (lf 7315497029) (lf 8264979106917989695528) (lf 7315497029) (lf 7315497029)) (node (lf 9150634525732254580904) (lf 135804450734148) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 119859250946194) (lf 3457327) (lf 15838576708) (lf 119859250946194)) (node (lf 1515577) (lf 1144024269602144328) (lf 1515577) (lf 1515577)) (node (lf 48934106505241) (lf 1117009263874179116) (lf 48934106505241) (lf 48934106505241)) (node (lf 9372022478413690945710) (lf 90169349013516) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2214830105) (lf 3318163) (lf 2214830105) (lf 2214830105)) (node (lf 1135012671898730676) (lf 963857187447488540) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 140202833862871) (lf 9298239982621621616704) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980549861) (lf 8781496933888400261134) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 581639) (lf 115457138711704186634616894) (lf 103364428267546) (lf 581639)) (node (lf 8560118009301034123428) (lf 13086588956) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 118210990497927) (lf 1117018059967332380) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870067985174806694) (lf 16577052686) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136316053) (lf 3547567) (lf 8707854084876131860516) (lf 117110136316053)) (node (lf 1080969475564880040) (lf 954870335063883822) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16040714439) (lf 9150485872852442087464) (lf 16040714439) (lf 16040714439)) (node (lf 68727060930667) (lf 15570722920) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 51129505521677) (lf 3391803) (lf 140750776959046) (lf 51129505521677)) (node (lf 16711688377) (lf 1144031966183538774) (lf 16711688377) (lf 16711688377)) (node (lf 6376104027) (lf 1144046255204073516) (lf 6376104027) (lf 6376104027)) (node (lf 141303419363565) (lf 1044912086343778316) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1008911880453079192) (lf 3178857) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575611) (lf 1035920280117379100) (lf 12953575611) (lf 12953575611)) (node (lf 70925010329689) (lf 9150593976835685220424) (lf 70925010329689) (lf 70925010329689)) (node (lf 113643749955258445950943320) (lf 999877188910776334) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 1155085) (lf 70927023841345) (lf 8191345245313766752282) (lf 1155085)) (node (lf 33538124849165) (lf 878294296917508126) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973286981) (lf 963857187447603230) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738601) (lf 10737836064) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10671546503) (lf 3244303) (lf 129754184122416) (lf 10671546503)) (node (lf 93091568007182266614972436) (lf 1080971125033140276) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 51133264076821) (lf 9150620980841263448104) (lf 51133264076821) (lf 51133264076821)) (node (lf 9298240007368016167116) (lf 1112519965414375528) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 86441664369572614550798358) (lf 3260741) (lf 127558247841886) (lf 86441664369572614550798358)) (node (lf 9224227824150620029082) (lf 1144040762276560998) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 7896107282434980642868) (lf 1810525) (lf 1810525)) (node (lf 958563) (lf 5682263785514463297550) (lf 958563) (lf 958563))) (node (node (lf 55528894341157) (lf 3457393) (lf 55528894341157) (lf 55528894341157)) (node (lf 96716463925156082222497824) (lf 138546786959388) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 140752589652128) (lf 8486511197877514797142) (lf 140752589652128) (lf 140752589652128)) (node (lf 17114833147) (lf 8117261028144852451348) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1106053) (lf 114852565098911132447113276) (lf 103364025614356) (lf 1106053)) (node (lf 1368103) (lf 3539325) (lf 1368103) (lf 1368103)) (node (lf 141300197630113) (lf 1116994970222805020) (lf 141300197630113) (lf 141300197630113)) (node (lf 107598678076773038304034852) (lf 9298276037806919712880) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 401423) (lf 141304359002353) (lf 129753110380576) (lf 401423)) (node (lf 16040452263) (lf 954870334661230632) (lf 16040452263) (lf 16040452263)) (node (lf 1679555) (lf 1116985074618040360) (lf 1679555) (lf 1679555)) (node (lf 132506789388489) (lf 12617932860) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1269787) (lf 3490079) (lf 129754989428796) (lf 1269787)) (node (lf 1515671) (lf 1080971125838446656) (lf 1515671) (lf 1515671)) (node (lf 1108007568553951382) (lf 954873077803057196) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507192058031) (lf 8117261023746805940236) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8191210140627843104918) (lf 3211609) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570810909) (lf 8486403077401597247512) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135028616763703500) (lf 9150666026733141884986) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 8121131093) (lf 8117306060842591354894) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1409392645) (lf 139104127525053) (lf 8560280123490093989908) (lf 1409392645)) (node (lf 57727649128485) (lf 954846689523949592) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926090784102505085681668) (lf 1080980466318344220) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 12013633548) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 29139004497941) (lf 141303419248833) (lf 1062939679261229092) (lf 29139004497941)) (node (lf 4362477613) (lf 116561319460908) (lf 4362477613) (lf 4362477613)) (node (lf 7315496973) (lf 9150422822457658785832) (lf 7315496973) (lf 7315496973)) (node (lf 7449976939) (lf 129754385449028) (lf 7449976939) (lf 7449976939))) (node (node (lf 33537319477275) (lf 3391797) (lf 140746079010884) (lf 33537319477275)) (node (lf 8120639541) (lf 1035944475614822484) (lf 8120639541) (lf 8120639541)) (node (lf 53332287332377) (lf 1026943867054456876) (lf 53332287332377) (lf 53332287332377)) (node (lf 62129856946225) (lf 96766418878476) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 4362346521) (lf 3490145) (lf 4362346521) (lf 4362346521)) (node (lf 138551351550132) (lf 1116979577059786780) (lf 138551351550132) (lf 138551351550132)) (node (lf 122610245099679) (lf 9372081002112122585152) (lf 122610245099679) (lf 122610245099679)) (node (lf 16443547829) (lf 1062927584633323534) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13355835527) (lf 141304358756543) (lf 990876586591420442) (lf 13355835527)) (node (lf 1044936280432255140) (lf 107215269134364) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7896134315035445444742) (lf 1135033558256893980) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498697) (lf 1112519959374577678) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7822230218758660702340) (lf 3227913) (lf 891809487940780080) (lf 7822230218758660702340)) (node (lf 131954281685160) (lf 1080971124630487086) (lf 131954281685160) (lf 131954281685160)) (node (lf 16040714383) (lf 9298113868637915480104) (lf 16040714383) (lf 16040714383)) (node (lf 68727060930605) (lf 15973376110) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 51131384569877) (lf 3178813) (lf 8560280150977884684358) (lf 51131384569877)) (node (lf 1531963) (lf 1117015865977405536) (lf 1531963) (lf 1531963)) (node (lf 6376087635) (lf 8855337970971087274030) (lf 6376087635) (lf 6376087635)) (node (lf 141303419363505) (lf 9395961868) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11208532131) (lf 3178861) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 1144006672784883740) (lf 12819325103) (lf 12819325103)) (node (lf 53332555800609) (lf 9150611991234194735176) (lf 53332555800609) (lf 53332555800609)) (node (lf 113643749955258445145505848) (lf 8707854072781503954958) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 13691363460) (lf 70927023743073) (lf 8117306070738196004896) (lf 13691363460)) (node (lf 1433647) (lf 900827138461597726) (lf 1433647) (lf 1433647)) (node (lf 1646790) (lf 1144001175226777630) (lf 1646790) (lf 1646790)) (node (lf 62129453998121) (lf 135800424169504) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1253401) (lf 3195157) (lf 999895880608448560) (lf 1253401)) (node (lf 103915996881045) (lf 878307492936286266) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785941) (lf 9372062974519473537064) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135037413930598604) (lf 8117206980551277395980) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 88521357615247) (lf 3211591) (lf 129757942218856) (lf 88521357615247)) (node (lf 35738222026781) (lf 1144046259834699888) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 9372026952319524274228) (lf 68725987057693) (lf 68725987057693)) (node (lf 2007267) (lf 8117234003248553295886) (lf 2007267) (lf 2007267))) (node (node (lf 88255274414891845003001860) (lf 3539315) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 96718788228421268019740704) (lf 1008901980485435420) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15369789603) (lf 9298185957018279116896) (lf 15369789603) (lf 15369789603)) (node (lf 17114816747) (lf 720657308803399700) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1204359) (lf 139105067180253) (lf 990873288056537108) (lf 1204359)) (node (lf 11342766243) (lf 3441023) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595480224) (lf 1135012667535654940) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 134706081112293) (lf 806222408020246540) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 3288604685) (lf 141304358969537) (lf 8191345248612301635616) (lf 3288604685)) (node (lf 131403384938639) (lf 1035935127954047016) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794255) (lf 6862999535715749363752) (lf 1794255) (lf 1794255)) (node (lf 128108474212521) (lf 1112519962461585468) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 85232590957989897477251082) (lf 3375401) (lf 8707854098070271393852) (lf 85232590957989897477251082)) (node (lf 1466519) (lf 954873085252239432) (lf 1466519) (lf 1466519)) (node (lf 53332287348821) (lf 1035937872303685676) (lf 53332287348821) (lf 53332287348821)) (node (lf 140203773452495) (lf 720652910756888588) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1318945) (lf 3244381) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899919622172) (lf 9150548914451132366872) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690001951) (lf 8412616123096857378880) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389566517) (lf 792711605648752654) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 4630683653) (lf 9445872513899808129212) (lf 720660608680460314) (lf 4630683653)) (node (lf 97318121824421) (lf 1026927927625547800) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 1117010363385823260) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 1112510063635562508) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 83417800140907063963435012) (lf 9482770506746634698944) (lf 120957285662756) (lf 83417800140907063963435012)) (node (lf 7583703081) (lf 126456924258348) (lf 7583703081) (lf 7583703081)) (node (lf 1695823) (lf 8265006128515753967656) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 16577511494) (lf 16846266603) (lf 16846266603))) (node (node (lf 51129237069845) (lf 3522869) (lf 1153049056546455620) (lf 51129237069845)) (node (lf 8120639529) (lf 1144030866671910996) (lf 8120639529) (lf 8120639529)) (node (lf 66526963769417) (lf 1144037459110920236) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926084186217) (lf 846753700323491852) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 106113677910169) (lf 3424613) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592287) (lf 783718697226534940) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194654) (lf 9150539933640156676168) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 974951) (lf 9530179598) (lf 974951) (lf 974951)))) (node (node (node (lf 335897) (lf 9445881521099734106302) (lf 120956614574106) (lf 335897)) (node (lf 15704998050) (lf 117660831105052) (lf 15704998050) (lf 15704998050)) (node (lf 1646665) (lf 1144046255204073500) (lf 1646665) (lf 1646665)) (node (lf 62129454243881) (lf 1112492472388780058) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2080579607) (lf 3178765) (lf 1044931877553078320) (lf 2080579607)) (node (lf 1532083) (lf 878304193998700596) (lf 1532083) (lf 1532083)) (node (lf 14430150867) (lf 9298167911833444024360) (lf 14430150867) (lf 14430150867)) (node (lf 110016382146554406048989228) (lf 135804584968280) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 85837127663781805736280076) (lf 3375425) (lf 15838576728) (lf 85837127663781805736280076)) (node (lf 11585104751532957909018) (lf 1035953271707844708) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853203) (lf 9298167915131978907694) (lf 14832853203) (lf 14832853203)) (node (lf 141303419314353) (lf 129751768203276) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1859747) (lf 3309933) (lf 1859747) (lf 1859747)) (node (lf 17114325167) (lf 105557411594268) (lf 17114325167) (lf 17114325167)) (node (lf 12987084341976316444704) (lf 9150666034429723279432) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 1153058410315284664) (lf 8781695092272004923406) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1171471) (lf 70926889590881) (lf 103364830920736) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 1080971123556745246) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1900745) (lf 9150539910550412492830) (lf 1900745) (lf 1900745)) (node (lf 108807751488355205353373736) (lf 135800692441124) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5972893717) (lf 3326229) (lf 891816085010546748) (lf 5972893717)) (node (lf 9002857885867424759972) (lf 1008913531397734458) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 1026919677798285356) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856929839) (lf 6493920523659648335884) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 122606352326807) (lf 3342663) (lf 140753327095916) (lf 122606352326807)) (node (lf 68723570860085) (lf 810731499300290584) (lf 68723570860085) (lf 68723570860085)) (node (lf 105180088500219139439820828) (lf 8412670162993851039802) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2023635) (lf 84671925010446) (lf 2023635) (lf 2023635))) (node (node (lf 125905424130211) (lf 3424633) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197744829) (lf 1144009971319816220) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876069) (lf 9298240000213807661152) (lf 1876069) (lf 1876069)) (node (lf 9372081034554964132026) (lf 6493992585651732906004) (lf 9372081034554964132026) (lf 9372081034554964132026)))))) (node (node (node (node (node (lf 155655) (lf 70926889492573) (lf 8707601874500905631764) (lf 155655)) (node (lf 125906229436549) (lf 3187075) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557171361) (lf 864793387331960860) (lf 106115557171361) (lf 106115557171361)) (node (lf 64328745918533) (lf 8855473108646722584676) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 113261375774854) (lf 70926621089889) (lf 1044923081460056096) (lf 113261375774854)) (node (lf 16040468655) (lf 878297596123529256) (lf 16040468655) (lf 16040468655)) (node (lf 745551) (lf 837761893560320040) (lf 745551) (lf 745551)) (node (lf 136905372803303) (lf 135801497747504) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 101715631349909) (lf 3195163) (lf 1071960072789721148) (lf 101715631349909)) (node (lf 466967) (lf 1144021520219095098) (lf 466967) (lf 466967)) (node (lf 52232775721031) (lf 1008908577555300396) (lf 52232775721031) (lf 52232775721031)) (node (lf 61030076833839) (lf 8559955859918876213260) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 105014032031887) (lf 3293515) (lf 1153043558988234840) (lf 105014032031887)) (node (lf 35738221977629) (lf 954846689523761176) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218715) (lf 9371900854828492554298) (lf 139103322218715) (lf 139103322218715)) (node (lf 1859795) (lf 87970459942926) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597603) (lf 141304224719037) (lf 120956211920916) (lf 1597603)) (node (lf 15503515811) (lf 107212584484888) (lf 15503515811) (lf 15503515811)) (node (lf 680003) (lf 1080973869248479260) (lf 680003) (lf 680003)) (node (lf 1062977070778040484) (lf 1112479277309526028) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 10403094675) (lf 141304224751841) (lf 8117360116132747804708) (lf 10403094675)) (node (lf 35737416622125) (lf 1135014319756378152) (lf 35737416622125) (lf 35737416622125)) (node (lf 1053962173398220994) (lf 9371756729744811786280) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9150666052579048063176) (lf 2023492) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 102265185853586) (lf 3359023) (lf 14764703812) (lf 102265185853586)) (node (lf 2023591) (lf 1080973874818842696) (lf 2023591) (lf 2023591)) (node (lf 66526963769431) (lf 1008922871206674476) (lf 66526963769431) (lf 66526963769431)) (node (lf 8855513644349823500462) (lf 6493992581253686394892) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 53328528793625) (lf 3211615) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021045) (lf 86864371630108) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424664121374) (lf 9298167925027583557696) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16712114405) (lf 103363622961166) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 90169886736517) (lf 70927023726655) (lf 96767358402586) (lf 90169886736517)) (node (lf 128105521160357) (lf 1144021517937393688) (lf 128105521160357) (lf 128105521160357)) (node (lf 118211393167559) (lf 1135030259721961500) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266394278) (lf 1153057303689166860) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 83418980840616371656237060) (lf 3318163) (lf 140748495257636) (lf 83418980840616371656237060)) (node (lf 132504104607919) (lf 878300895061114926) (lf 132504104607919) (lf 132504104607919)) (node (lf 6375989263) (lf 8412616109902717845544) (lf 6375989263) (lf 6375989263)) (node (lf 1925347) (lf 16577691740) (lf 1925347) (lf 1925347))) (node (node (lf 33537319477269) (lf 3506487) (lf 127556637229126) (lf 33537319477269)) (node (lf 16711622837) (lf 1080981571400237142) (lf 16711622837) (lf 16711622837)) (node (lf 103972048106303450790821912) (lf 1080990361923141676) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13577380161132323209264) (lf 9395798028) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 123156108132504) (lf 3424615) (lf 123156108132504) (lf 123156108132504)) (node (lf 4228243487) (lf 954855485616750620) (lf 4228243487) (lf 4228243487)) (node (lf 53332690051161) (lf 9371909869724328706120) (lf 53332690051161) (lf 53332690051161)) (node (lf 2023639) (lf 130851414065166) (lf 2023639) (lf 2023639)))) (node (node (node (lf 106507) (lf 70927023841401) (lf 140747824168986) (lf 106507)) (node (lf 33538393350157) (lf 136352529055772) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286983) (lf 7822176178857304195102) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227529) (lf 1112516661644951578) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14429659287) (lf 3326221) (lf 120958090969136) (lf 14429659287)) (node (lf 33538661720085) (lf 1008913530995081268) (lf 33538661720085) (lf 33538661720085)) (node (lf 8043744303020015894674) (lf 9298185926231953539112) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104127639781) (lf 1112518865097424988) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 52229017165839) (lf 3178821) (lf 129757136912476) (lf 52229017165839)) (node (lf 138001394393243) (lf 1080990367493259366) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070875) (lf 8855301945472603127860) (lf 14967070875) (lf 14967070875)) (node (lf 1153054011731804336) (lf 8707854071681992327180) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 29140078370853) (lf 3285391) (lf 29140078370853) (lf 29140078370853)) (node (lf 70922862567457) (lf 126450682658844) (lf 70922862567457) (lf 70922862567457)) (node (lf 140752589668572) (lf 8412724220483030745172) (lf 140752589668572) (lf 140752589668572)) (node (lf 8389615707) (lf 693635711039127572) (lf 8389615707) (lf 8389615707))))) (node (node (node (node (lf 548883) (lf 68726792364093) (lf 792714904183635988) (lf 548883)) (node (lf 8412526037914533249156) (lf 3416479) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115288670369) (lf 1026922976333217820) (lf 106115288670369) (lf 106115288670369)) (node (lf 107598678076773038304280612) (lf 9298276031209849946212) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 2214715405) (lf 116061638510497148659695712) (lf 120957017227296) (lf 2214715405)) (node (lf 131404458762415) (lf 878304193193394216) (lf 131404458762415) (lf 131404458762415)) (node (lf 876635) (lf 1026913080728453160) (lf 876635) (lf 876635)) (node (lf 136904835915945) (lf 1112511165563125808) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 101165338640532) (lf 3359007) (lf 120958896275516) (lf 101165338640532)) (node (lf 1515699) (lf 1008913531800387648) (lf 1515699) (lf 1515699)) (node (lf 122609976631495) (lf 900825483422728236) (lf 122609976631495) (lf 122609976631495)) (node (lf 110620845065368920025317422) (lf 6936669403027247153164) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 122608365592719) (lf 3408215) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311901) (lf 7822320290746845429784) (lf 68723839311901) (lf 68723839311901)) (node (lf 1008927827197329612) (lf 8855473085556978401338) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 2007157) (lf 6936714440123032567822) (lf 2007157) (lf 2007157)))) (node (node (node (lf 172037) (lf 139104664527069) (lf 130851816718356) (lf 172037)) (node (lf 8486285992611741450374) (lf 878304192119652376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1859779) (lf 963886874261880860) (lf 1859779) (lf 1859779)) (node (lf 1892455) (lf 135799081828364) (lf 1892455) (lf 1892455))) (node (node (lf 14161240211) (lf 141304224555201) (lf 8707709969688055742500) (lf 14161240211)) (node (lf 4362477615) (lf 107214866432044) (lf 4362477615) (lf 4362477615)) (node (lf 5167947789) (lf 8412553059507934543912) (lf 5167947789) (lf 5167947789)) (node (lf 9150666052579047833768) (lf 135804584968260) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 981886983952621714) (lf 3506479) (lf 15972810820) (lf 981886983952621714)) (node (lf 4362543157) (lf 963886881576763476) (lf 4362543157) (lf 4362543157)) (node (lf 66526426882073) (lf 1135023662652096556) (lf 66526426882073) (lf 66526426882073)) (node (lf 1974385) (lf 8117306059743079727116) (lf 1974385) (lf 1974385))) (node (node (lf 35736342732825) (lf 3342687) (lf 35736342732825) (lf 35736342732825)) (node (lf 1135012671898730676) (lf 1008893184392282140) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 123710025162911) (lf 9372026958916594040896) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980549845) (lf 9530015758) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4764852231) (lf 141304358985951) (lf 8117414153830718210074) (lf 4764852231)) (node (lf 1044931881915957412) (lf 107214061027356) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 127007083520135) (lf 1135032458745249820) (lf 127007083520135) (lf 127007083520135)) (node (lf 1908841) (lf 1112511163281424398) (lf 1908841) (lf 1908841))) (node (node (lf 810731505810817156) (lf 3383707) (lf 846773491532791856) (lf 810731505810817156)) (node (lf 131953275027624) (lf 963877534318641198) (lf 131953275027624) (lf 131953275027624)) (node (lf 13893165199) (lf 7896161319033439420456) (lf 13893165199) (lf 13893165199)) (node (lf 68726792478765) (lf 16577790056) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 51131384602653) (lf 3440955) (lf 990900775847395398) (lf 51131384602653)) (node (lf 12416524441) (lf 1026943873429831776) (lf 12416524441) (lf 12416524441)) (node (lf 6241869907) (lf 1135043453861691436) (lf 6241869907) (lf 6241869907)) (node (lf 132507192107185) (lf 1062926485121695756) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 123158188531864) (lf 3211625) (lf 123158188531864) (lf 123158188531864)) (node (lf 12953575599) (lf 1080956277062172700) (lf 12953575599) (lf 12953575599)) (node (lf 53332690018337) (lf 9371954905720602493000) (lf 53332690018337) (lf 53332690018337)) (node (lf 113643749955258445950943288) (lf 1044913185855569934) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 3020136461) (lf 70927023808625) (lf 8707854079378573721626) (lf 3020136461)) (node (lf 59927477723173) (lf 878300893987373086) (lf 59927477723173) (lf 59927477723173)) (node (lf 7047028805) (lf 1008893184392396830) (lf 7047028805) (lf 7047028805)) (node (lf 57731139051561) (lf 12013797408) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14429708439) (lf 3293455) (lf 130853695766576) (lf 14429708439)) (node (lf 103916265447589) (lf 1116999922052169780) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 9298194933431208296488) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135039063399416036) (lf 5682236762817187397644) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86441664369572614550798350) (lf 3293509) (lf 129757271130206) (lf 86441664369572614550798350)) (node (lf 1548349) (lf 1117024657037197379) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 9371846808334429126708) (lf 68725718605853) (lf 68725718605853)) (node (lf 111830139851395718072385586) (lf 6936642382528994508814) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88253503491431971867082756) (lf 3482023) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 96718788228421268288241712) (lf 139646432804892) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6913040483) (lf 9150593984532266614870) (lf 6913040483) (lf 6913040483)) (node (lf 16980599019) (lf 8559982885914686996500) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1204357) (lf 141304224768237) (lf 8117414150532183326740) (lf 1204357)) (node (lf 3154452519) (lf 3359103) (lf 3154452519) (lf 3154452519)) (node (lf 7121298999747529801888) (lf 1135009369000722460) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130307766132963) (lf 9372063014101892137072) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 3288604687) (lf 141304359002337) (lf 130852622024736) (lf 3288604687)) (node (lf 12819226767) (lf 963877533915988008) (lf 12819226767) (lf 12819226767)) (node (lf 1794253) (lf 1134999473395957800) (lf 1794253) (lf 1794253)) (node (lf 132506789388457) (lf 16577429564) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 32437673631771) (lf 3227941) (lf 130854501072956) (lf 32437673631771)) (node (lf 2023609) (lf 1116999922857476160) (lf 2023609) (lf 2023609)) (node (lf 1108003719927611542) (lf 963880277192015916) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140203907735727) (lf 8191048000041778364428) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8191210140627843104910) (lf 3227993) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570745373) (lf 9150485864056349065240) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135030266232471756) (lf 9298276008120105762874) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 8121131061) (lf 8560027918612425900046) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 2483134469) (lf 9445872513900345131228) (lf 8707854076080038838292) (lf 2483134469)) (node (lf 7046766629) (lf 954870333587488792) (lf 7046766629) (lf 7046766629)) (node (lf 97926681079912863791333380) (lf 1117009263874179100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214755541699262988326) (lf 9396215820) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 46731190542357) (lf 9482770506747171700960) (lf 108862657576996) (lf 46731190542357)) (node (lf 7583703085) (lf 117660831105068) (lf 7583703085) (lf 7583703085)) (node (lf 15906611405) (lf 9297996775047603634216) (lf 15906611405) (lf 15906611405)) (node (lf 8255299691) (lf 135805524607044) (lf 8255299691) (lf 8255299691))) (node (node (lf 51129505521691) (lf 3424565) (lf 1044956066809086020) (lf 51129505521691)) (node (lf 4362543145) (lf 1080980471888609364) (lf 4362543145) (lf 4362543145)) (node (lf 66526426865737) (lf 1080987063388209196) (lf 66526426865737) (lf 66526426865737)) (node (lf 70926084202601) (lf 792710506137124876) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 6509830169) (lf 3514795) (lf 6509830169) (lf 6509830169)) (node (lf 1564735) (lf 1134993975837704220) (lf 1564735) (lf 1564735)) (node (lf 140202699579551) (lf 8412670170690432434248) (lf 140202699579551) (lf 140202699579551)) (node (lf 16443416757) (lf 108861181181966) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13355901063) (lf 140204578824415) (lf 1044919782925172762) (lf 13355901063)) (node (lf 12483674274) (lf 109964249595932) (lf 12483674274) (lf 12483674274)) (node (lf 8486430125394151096454) (lf 1144040757645852700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498665) (lf 98416223354900) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 954862087049461892) (lf 3260681) (lf 11811717168) (lf 954862087049461892)) (node (lf 434227) (lf 1116999921649516590) (lf 434227) (lf 434227)) (node (lf 1071978770998018190) (lf 8265105207707556298792) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68726792429613) (lf 16577839214) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 51131384569869) (lf 3277117) (lf 14764703832) (lf 51131384569869)) (node (lf 34638710399003) (lf 1135030264486920288) (lf 34638710399003) (lf 34638710399003)) (node (lf 8255168603) (lf 9150485876150976970798) (lf 8255168603) (lf 8255168603)) (node (lf 141303419347177) (lf 120955675049996) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1351843) (lf 3195245) (lf 1351843) (lf 1351843)) (node (lf 12819325087) (lf 95660598984732) (lf 12819325087) (lf 12819325087)) (node (lf 70925010313249) (lf 9371972920119112007752) (lf 70925010313249) (lf 70925010313249)) (node (lf 141303956185273) (lf 9445723835731228196878) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 13691363460) (lf 70927023743041) (lf 792721499911225376) (lf 13691363460)) (node (lf 26941189316623) (lf 954870333990141982) (lf 26941189316623) (lf 26941189316623)) (node (lf 15570903238) (lf 7822257243650597011486) (lf 15570903238) (lf 15570903238)) (node (lf 66527500509225) (lf 1112510064977739808) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5972893719) (lf 3227925) (lf 1062946276331159600) (lf 5972893719)) (node (lf 134702859460757) (lf 900827140340645946) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206549) (lf 900815587817930796) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135039063399366860) (lf 5682263784414951669772) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 105014166282395) (lf 3227975) (lf 130857453863016) (lf 105014166282395)) (node (lf 68723839311931) (lf 1135043458626453624) (lf 68723839311931) (lf 68723839311931)) (node (lf 51132995575837) (lf 8855301948771138011194) (lf 51132995575837) (lf 51132995575837)) (node (lf 2007251) (lf 8559955861018387841038) (lf 2007251) (lf 2007251))) (node (node (lf 88255274414894044026257412) (lf 3252619) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228420168508112928) (lf 1026916379263352860) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15772475619) (lf 9298194964217533874272) (lf 15772475619) (lf 15772475619)) (node (lf 17114816731) (lf 87970862596116) (lf 17114816731) (lf 17114816731))))) (node (node (node (node (lf 1335431) (lf 139105067180221) (lf 1044916484390289428) (lf 1335431)) (node (lf 11745435815) (lf 3473791) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933327044768) (lf 954873077803057180) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 130307766132901) (lf 1112470481216372748) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 401441) (lf 141304358904033) (lf 8707854082677108604960) (lf 401441)) (node (lf 131404458745999) (lf 1080971124227833896) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925327) (lf 7084360464600666636328) (lf 1925327) (lf 1925327)) (node (lf 136905372803273) (lf 135802974158916) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 85232590957988797898440714) (lf 3408169) (lf 13288128580) (lf 85232590957988797898440714)) (node (lf 1564839) (lf 963880284506996808) (lf 1564839) (lf 1564839)) (node (lf 48934106603593) (lf 1080973869248479276) (lf 48934106603593) (lf 48934106603593)) (node (lf 140203773452463) (lf 7305631306099873546252) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18144022470681) (lf 3277149) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714816837451367415836) (lf 9150593950447406153752) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 69825498701855) (lf 8855337980866691924032) (lf 69825498701855) (lf 69825498701855)) (node (lf 7852564565) (lf 8117360104038119899150) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 4630814725) (lf 9335178535360133824700) (lf 8117288053041151606810) (lf 4630814725)) (node (lf 128104447402149) (lf 1035935126880305176) (lf 128104447402149) (lf 128104447402149)) (node (lf 56630687899719) (lf 1144031961552699420) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777063) (lf 1112511163147206668) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 83418980732527781374738436) (lf 9482770504547611443392) (lf 122056797306916) (lf 83418980732527781374738436)) (node (lf 7583834161) (lf 131954482479148) (lf 7583834161) (lf 7583834161)) (node (lf 6375989319) (lf 9150449844055423057960) (lf 6375989319) (lf 6375989319)) (node (lf 1941739) (lf 1112519963132674118) (lf 1941739) (lf 1941739))) (node (node (lf 33537051025421) (lf 3359031) (lf 1153051255569743940) (lf 33537051025421)) (node (lf 8120639513) (lf 1008923970718318603) (lf 8120639513) (lf 8120639513)) (node (lf 53332287234073) (lf 1035953265466703916) (lf 53332287234073) (lf 53332287234073)) (node (lf 62129722695729) (lf 103363488743436) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 123705863954585) (lf 3457381) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523358271) (lf 810740295393411100) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161129118) (lf 9298113886230101524552) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 974935) (lf 120955809267726) (lf 974935) (lf 974935)))) (node (node (node (lf 598041) (lf 9445881521099733975230) (lf 122056126218266) (lf 598041)) (node (lf 128655344124066) (lf 123158389325852) (lf 128655344124066) (lf 128655344124066)) (node (lf 48933166964805) (lf 1135043453861691420) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 98416626008090) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5838675991) (lf 3195149) (lf 1062946276330995760) (lf 5838675991)) (node (lf 1466531) (lf 878307492533633076) (lf 1466531) (lf 1466531)) (node (lf 14698586323) (lf 9371954888128416448552) (lf 14698586323) (lf 14698586323)) (node (lf 110016824881924623630434348) (lf 135805256138840) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 85837127663781805736230924) (lf 3408193) (lf 15972810840) (lf 85837127663781805736230924)) (node (lf 12819341499) (lf 1080989267981631588) (lf 12819341499) (lf 12819341499)) (node (lf 16846135515) (lf 9371954891426951331886) (lf 16846135515) (lf 16846135515)) (node (lf 1153054011731837160) (lf 130851279847436) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1351717) (lf 3342701) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 109955994976284) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490653) (lf 9298239987019668127816) (lf 141302345490653) (lf 141302345490653)) (node (lf 1121531563521933496) (lf 9445777878926756741134) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 3154370575) (lf 70926889590849) (lf 8117414157129253093408) (lf 3154370575)) (node (lf 11142328850567594819598) (lf 1116999920575774750) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 647245) (lf 9298167906335885885470) (lf 647245) (lf 647245)) (node (lf 132506789404901) (lf 891802890870874148) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5972959257) (lf 3375385) (lf 12617023548) (lf 5972959257)) (node (lf 9002857885867424759956) (lf 1026927929907249210) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134154714497172) (lf 1135006070465789996) (lf 134154714497172) (lf 134154714497172)) (node (lf 69826572574823) (lf 6936642381429482881036) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 105014166282383) (lf 3162443) (lf 140753461313646) (lf 105014166282383)) (node (lf 33539064438813) (lf 954846689523630104) (lf 33539064438813) (lf 33539064438813)) (node (lf 105181121531399715726983196) (lf 8486457139288823463994) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2023603) (lf 693632413846421518) (lf 2023603) (lf 2023603))) (node (node (lf 125906229436579) (lf 3449251) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691323553) (lf 837768490630152220) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930162520101) (lf 9372026976508780085344) (lf 59930162520101) (lf 59930162520101)) (node (lf 2072701) (lf 738671707312914452) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 286727) (lf 70926889492541) (lf 8781388850795878055956) (lf 286727)) (node (lf 810740302977712260) (lf 3219847) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 106115557105825) (lf 900822184887795740) (lf 106115557105825) (lf 106115557105825)) (node (lf 64328745918501) (lf 9150621013826612281444) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 113261375897743) (lf 70926621089857) (lf 1062937480237973536) (lf 113261375897743)) (node (lf 97318524477583) (lf 810740295393411083) (lf 97318524477583) (lf 97318524477583)) (node (lf 876623) (lf 864783491727196200) (lf 876623) (lf 876623)) (node (lf 132506789404873) (lf 12013928496) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 828750302635278484) (lf 3244315) (lf 1153024867290349628) (lf 828750302635278484)) (node (lf 516119) (lf 900827140743299136) (lf 516119) (lf 516119)) (node (lf 103367511432038939215151126) (lf 1026922976333217836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438324271) (lf 8707529812508821061644) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 122606218076303) (lf 3342667) (lf 9445732885811436437596) (lf 122606218076303)) (node (lf 68723839311925) (lf 1116976278525018136) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218709) (lf 9298167921729048674362) (lf 139103322218709) (lf 139103322218709)) (node (lf 1859763) (lf 720654011610693646) (lf 1859763) (lf 1859763)))) (node (node (node (lf 873787397950718084) (lf 141304224653533) (lf 122055723565076) (lf 873787397950718084)) (node (lf 11745419399) (lf 878294296514854936) (lf 11745419399) (lf 11745419399)) (node (lf 811075) (lf 1117002666804314140) (lf 811075) (lf 811075)) (node (lf 1099005867797004452) (lf 1112485874379390988) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 14161191059) (lf 141304224751809) (lf 8707655926492527198244) (lf 14161191059)) (node (lf 3288719405) (lf 1144021519011135528) (lf 3288719405) (lf 3288719405)) (node (lf 1679437) (lf 7084387486198430908456) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 12013207620) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 119857371898002) (lf 3408175) (lf 14898937924) (lf 119857371898002)) (node (lf 2023575) (lf 1117002671837872200) (lf 2023575) (lf 2023575)) (node (lf 53332287348761) (lf 1026937269984591916) (lf 53332287348761) (lf 53332287348761)) (node (lf 9372026984762365821102) (lf 6936714439023520940044) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 4362346527) (lf 3244383) (lf 4362346527) (lf 4362346527)) (node (lf 139101174472885) (lf 837756396002066460) (lf 139101174472885) (lf 139101174472885)) (node (lf 105785658228184424395685918) (lf 9371954901322555981888) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16712114389) (lf 8117414147233648443406) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1105927) (lf 69827243663455) (lf 8117360110635189665818) (lf 1105927)) (node (lf 128105521225897) (lf 107212987154460) (lf 128105521225897) (lf 128105521225897)) (node (lf 113812943986823) (lf 1144037459110920220) (lf 113812943986823) (lf 113812943986823)) (node (lf 9076843046387410583718) (lf 1112479277443743758) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 99516071190675) (lf 3326211) (lf 1062939679261392932) (lf 99516071190675)) (node (lf 132504104607913) (lf 878307492130979886) (lf 132504104607913) (lf 132504104607913)) (node (lf 7449731087) (lf 8486403086197690269736) (lf 7449731087) (lf 7449731087)) (node (lf 2056427) (lf 14899634270) (lf 2056427) (lf 2056427))) (node (node (lf 51129505521685) (lf 3522871) (lf 129755660517446) (lf 51129505521685)) (node (lf 12953526441) (lf 1117010368419266646) (lf 12953526441) (lf 12953526441)) (node (lf 103972048137830297449857048) (lf 1117019159478976556) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 13577380161132188991536) (lf 76971720081420) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1008911880453079192) (lf 3457383) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341871) (lf 1008898681950502940) (lf 8523341871) (lf 8523341871)) (node (lf 70925010329693) (lf 8412724213885960978504) (lf 70925010329693) (lf 70925010329693)) (node (lf 2039929) (lf 140747018862606) (lf 2039929) (lf 2039929)))) (node (node (node (lf 122891) (lf 70927023841393) (lf 990876586591584282) (lf 122891)) (node (lf 59927477755949) (lf 138551552344092) (lf 59927477755949) (lf 59927477755949)) (node (lf 7047028807) (lf 900806791724892190) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227497) (lf 1112479278651703328) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10671546515) (lf 3162383) (lf 122057602613296) (lf 10671546515)) (node (lf 93091568025198314593337380) (lf 1026927929504596020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 9371972902526925963304) (lf 1744981) (lf 1744981)) (node (lf 139104396091621) (lf 1112519964609069148) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 52228882915351) (lf 3195205) (lf 130856648556636) (lf 52228882915351)) (node (lf 12819325083) (lf 1117019164512288870) (lf 12819325083) (lf 12819325083)) (node (lf 14698569883) (lf 9298023803242437673012) (lf 14698569883) (lf 14698569883)) (node (lf 1153054011597586608) (lf 9445723834631716569100) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 55528357437477) (lf 3309935) (lf 55528357437477) (lf 55528357437477)) (node (lf 35737953509409) (lf 131948911886364) (lf 35737953509409) (lf 35737953509409)) (node (lf 1153045214564941984) (lf 9298167936022699835476) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8389615675) (lf 7305604288900155785236) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 548899) (lf 114852675792889672658419772) (lf 8117360107336654782484) (lf 548899)) (node (lf 1026919682161262724) (lf 3441021) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197695665) (lf 1035930175722176540) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598382910851810972958756) (lf 9372063007504822370404) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 3288457229) (lf 116061638510497148122693696) (lf 122056528871456) (lf 3288457229)) (node (lf 131403519221903) (lf 878307491728326696) (lf 131403519221903) (lf 131403519221903)) (node (lf 99740291233317385855844362) (lf 1035920280117411880) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 128108608430249) (lf 1112519961656279088) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 101165808427158) (lf 3440927) (lf 122058407919676) (lf 101165808427158)) (node (lf 1564857) (lf 1026927930309902400) (lf 1564857) (lf 1564857)) (node (lf 118211661586583) (lf 1026926274868150316) (lf 118211661586583) (lf 118211661586583)) (node (lf 110621361578709332567638062) (lf 693631312992616460) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7010483411371519295630) (lf 3424599) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33538661785629) (lf 7896107267041817853976) (lf 33538661785629) (lf 33538661785629)) (node (lf 1135030266232520916) (lf 9150620990736868098106) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8389599349) (lf 738668408778031118) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 303109) (lf 139104664527037) (lf 990873288056700948) (lf 303109)) (node (lf 1384489) (lf 878307490654584856) (lf 1384489) (lf 1384489)) (node (lf 55531042054213) (lf 1008922871206674460) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616163) (lf 1112497969007476748) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 7748434236364146507923) (lf 141303956250817) (lf 11006410788) (lf 7748434236364146507923)) (node (lf 7583703087) (lf 107215269134380) (lf 7583703087) (lf 7583703087)) (node (lf 7315628109) (lf 8486340035802906968104) (lf 7315628109) (lf 7315628109)) (node (lf 9150666052578913616040) (lf 127555362160708) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 18143888236565) (lf 3211569) (lf 17180917828) (lf 18143888236565)) (node (lf 3825639465) (lf 1008922877850550356) (lf 3825639465) (lf 3825639465)) (node (lf 53332287332425) (lf 1008923970718318636) (lf 53332287332425) (lf 53332287332425)) (node (lf 62129856946281) (lf 8707601870102859120652) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 4362346525) (lf 3375457) (lf 4362346525) (lf 4362346525)) (node (lf 138551351550138) (lf 1026907583170199580) (lf 138551351550138) (lf 138551351550138)) (node (lf 123710025097375) (lf 9298276011418640646208) (lf 123710025097375) (lf 123710025097375)) (node (lf 16980549813) (lf 990869989521653774) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 10134610055) (lf 141304358887647) (lf 8707709964190497603610) (lf 10134610055)) (node (lf 1044936279962468516) (lf 107214463729692) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127008023109831) (lf 1080990361923141660) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243941) (lf 1044933529370951694) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 954846693886673028) (lf 3178761) (lf 103365904662576) (lf 954846693886673028)) (node (lf 131954281685166) (lf 1008913530592428078) (lf 131954281685166) (lf 131954281685166)) (node (lf 16040845519) (lf 8265096200508301541416) (lf 16040845519) (lf 16040845519)) (node (lf 68727060930661) (lf 15839158380) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 33537050976269) (lf 3506491) (lf 1044943972181147718) (lf 33537050976269)) (node (lf 16711622825) (lf 1035951072684589152) (lf 16711622825) (lf 16711622825)) (node (lf 8255152219) (lf 1144050653250650156) (lf 8255152219) (lf 8255152219)) (node (lf 141303419363561) (lf 108861046964236) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1335331) (lf 3309929) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 1116985074618007580) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329633) (lf 8486529204579442917448) (lf 70925010329633) (lf 70925010329633)) (node (lf 113643749955258445950812216) (lf 1152999578523074574) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 81000834017453136196747268) (lf 70927023808609) (lf 6493992592248802672672) (lf 81000834017453136196747268)) (node (lf 59926403915789) (lf 878304192522305566) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047159881) (lf 1116979577059901470) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642313) (lf 10738393120) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14429642887) (lf 3326223) (lf 140749300564016) (lf 14429642887)) (node (lf 103916265447573) (lf 1135014320561684532) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995510293) (lf 9150666016837537234984) (lf 51132995510293) (lf 51132995510293)) (node (lf 1080994218402152652) (lf 639588117464072204) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 86441664369572614550765582) (lf 3342661) (lf 130856782774366) (lf 86441664369572614550765582)) (node (lf 35738222026805) (lf 1117024662070427760) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057749) (lf 9371900851529957670964) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023669) (lf 666610814739972110) (lf 2023669) (lf 2023669))) (node (node (lf 88255274414894044227608610) (lf 3359091) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 96718788228421268288241696) (lf 837765192095219740) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15504023779) (lf 9298167937122211463254) (lf 15504023779) (lf 15504023779)) (node (lf 16980599003) (lf 6051252713483388846100) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 1335429) (lf 141304224768221) (lf 9932668948) (lf 1335429)) (node (lf 6912548903) (lf 3383707) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595545776) (lf 1144016568389681180) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108474425509) (lf 9372081028500401651824) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 270349) (lf 141304359002305) (lf 140748226822176) (lf 270349)) (node (lf 16040583343) (lf 1008913530189774888) (lf 16040583343) (lf 16040583343)) (node (lf 1925325) (lf 1144006672784916520) (lf 1925325) (lf 1925325)) (node (lf 136904835899593) (lf 1112510066856788028) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 50029859676187) (lf 3309861) (lf 140750105870396) (lf 50029859676187)) (node (lf 1564851) (lf 1135014321366990912) (lf 1564851) (lf 1564851)) (node (lf 1108007568553853078) (lf 1008916274136809516) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 131407411994799) (lf 6493974566855176880140) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 8191210140627843072142) (lf 3178845) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95507501207548606221221916) (lf 8265096191712208519192) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1826911) (lf 7822320312737077985344) (lf 1826911) (lf 1826911)) (node (lf 8389566565) (lf 8707601871202370748430) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 4630618117) (lf 9445872513900345131196) (lf 6936696432321592819738) (lf 4630618117)) (node (lf 7046832169) (lf 963877532842246168) (lf 7046832169) (lf 7046832169)) (node (lf 97926681115941660810297348) (lf 1135023662652096540) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777123) (lf 16577036300) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 46732801155093) (lf 9482770506747171700928) (lf 8781541981979301953572) (lf 46732801155093)) (node (lf 4362477609) (lf 123158389325868) (lf 4362477609) (lf 4362477609)) (node (lf 14832738445) (lf 9371783751342576058408) (lf 14832738445) (lf 14832738445)) (node (lf 16040960235) (lf 135805658841156) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944730714125) (lf 3473717) (lf 1062970465587003460) (lf 15944730714125)) (node (lf 4362543129) (lf 1117009268907638868) (lf 4362543129) (lf 4362543129)) (node (lf 48933972287513) (lf 1117015860944044076) (lf 48933972287513) (lf 48933972287513)) (node (lf 62129856913457) (lf 8117360102938608271372) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 53330676293657) (lf 3375461) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592315) (lf 1144001175226662940) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194702) (lf 8486457146985404858440) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 991351) (lf 8117459183229922230286) (lf 991351) (lf 991351)))) (node (node (node (lf 13356032135) (lf 140203773386943) (lf 108861986488346) (lf 13356032135)) (node (lf 15704899746) (lf 116553870237724) (lf 15704899746) (lf 15704899746)) (node (lf 8486466154191170060422) (lf 1117024657037197340) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 135799618699284) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 954862087250813060) (lf 3293449) (lf 96762929381424) (lf 954862087250813060)) (node (lf 483379) (lf 1135014320159031342) (lf 483379) (lf 483379)) (node (lf 5839167571) (lf 9150548923247225389096) (lf 5839167571) (lf 5839167571)) (node (lf 110016824881924623630630988) (lf 17181335680) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 85835946946058649289785356) (lf 3309885) (lf 14898937944) (lf 85835946946058649289785356)) (node (lf 11585104751533025091634) (lf 1144037459110920203) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6376087579) (lf 8265096203806836424750) (lf 6376087579) (lf 6376087579)) (node (lf 132507057856689) (lf 122055186694156) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15235063971) (lf 3244397) (lf 15235063971) (lf 15235063971)) (node (lf 17114325179) (lf 98959536521244) (lf 17114325179) (lf 17114325179)) (node (lf 106390194929471084095537184) (lf 8855473093253559795784) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153058410315284712) (lf 8560289127390813863950) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1671309) (lf 70927023611969) (lf 96767761055776) (lf 1671309)) (node (lf 11142112670088899641358) (lf 1008913529518686238) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 15570903238) (lf 8412616104405159706654) (lf 15570903238) (lf 15570903238)) (node (lf 108807456308923179341512744) (lf 1112511164489383968) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2214797333) (lf 3277077) (lf 8707854091473201627184) (lf 2214797333)) (node (lf 134702322458773) (lf 954870335869190202) (lf 134702322458773) (lf 134702322458773)) (node (lf 134155184283858) (lf 837768490630152236) (lf 134155184283858) (lf 134155184283858)) (node (lf 1957999) (lf 5903624713299868942348) (lf 1957999) (lf 1957999))) (node (node (lf 122606352326811) (lf 3260743) (lf 140753058660456) (lf 122606352326811)) (node (lf 33539064504365) (lf 1144050657881211000) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718556701) (lf 9298023806540972556346) (lf 68725718556701) (lf 68725718556701)) (node (lf 2007219) (lf 8781316789903305113614) (lf 2007219) (lf 2007219))) (node (node (lf 88255274414894044227608580) (lf 3375481) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115691421873) (lf 1116988373152940060) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007331) (lf 9371981940512506298464) (lf 15504007331) (lf 15504007331)) (node (lf 17114816699) (lf 8117288049742616723476) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1597575) (lf 139105067049149) (lf 108861583835156) (lf 1597575)) (node (lf 11342766215) (lf 3539327) (lf 11342766215) (lf 11342766215)) (node (lf 9445602263833815416992) (lf 1008916274136809500) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 134705812644005) (lf 806229005090111500) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1204243) (lf 141304358904001) (lf 792723698934480932) (lf 1204243)) (node (lf 8781505959783715618958) (lf 1116985074618007563) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794243) (lf 8264952085320225423400) (lf 1794243) (lf 1794243)) (node (lf 136905372803241) (lf 557107) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 85232590957989897410068490) (lf 3424553) (lf 108857557303364) (lf 85232590957989897410068490)) (node (lf 1564823) (lf 1008916280780783688) (lf 1564823) (lf 1564823)) (node (lf 66526426882133) (lf 1117002666804314156) (lf 66526426882133) (lf 66526426882133)) (node (lf 140203773255855) (lf 87970325725196) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 2214846493) (lf 3293533) (lf 2214846493) (lf 2214846493)) (node (lf 95509714830349899516968988) (lf 9298239960631389061144) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825364418591) (lf 9371846814931498893376) (lf 69825364418591) (lf 69825364418591)) (node (lf 7852564533) (lf 8191147080333092323342) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 10000375941) (lf 9445872510601273245884) (lf 7305649328194964455450) (lf 10000375941)) (node (lf 128104984289447) (lf 1080971123154092056) (lf 128104984289447) (lf 128104984289447)) (node (lf 98531217821735768226848834) (lf 1026943867054456860) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 128108608413863) (lf 1112516660705427468) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 83418980840616371656237074) (lf 9482761497348356702400) (lf 127554355527716) (lf 83418980840616371656237074)) (node (lf 91882494649641645491191848) (lf 136352529055788) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 7449731143) (lf 9371810772940340330536) (lf 7449731143) (lf 7449731143)) (node (lf 16040943843) (lf 1466456) (lf 16040943843) (lf 16040943843))) (node (node (lf 51129237069837) (lf 3408183) (lf 13288276038) (lf 51129237069837)) (node (lf 12953526453) (lf 1008923977362178134) (lf 12953526453) (lf 12953526453)) (node (lf 66526963769369) (lf 1080989262411497516) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926084186161) (lf 846753701665669132) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 123708011454623) (lf 3539301) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228341807) (lf 837761893560287260) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918370892693662) (lf 8265105225299742343240) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2040055) (lf 122055320911886) (lf 2040055) (lf 2040055)))) (node (node (node (lf 598057) (lf 9445881518900173848766) (lf 127553684439066) (lf 598057)) (node (lf 33538393350181) (lf 125357412614172) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259987013) (lf 1144050653250650140) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500754985) (lf 12013748250) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5838725143) (lf 3244301) (lf 1153018270220582960) (lf 5838725143)) (node (lf 1466515) (lf 900827139937992756) (lf 1466515) (lf 1466515)) (node (lf 14295916691) (lf 8486529186987256873000) (lf 14295916691) (lf 14295916691)) (node (lf 110016824868412175078228012) (lf 135805658841176) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1302559) (lf 3440961) (lf 17180917848) (lf 1302559)) (node (lf 105016045559963) (lf 1117018065000661092) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853147) (lf 9150611976940543574062) (lf 14832853147) (lf 14832853147)) (node (lf 9445818464107210014896) (lf 140746884644876) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 24741763391523) (lf 3211631) (lf 24741763391523) (lf 24741763391523)) (node (lf 1581121) (lf 116553870049308) (lf 1581121) (lf 1581121)) (node (lf 123710025212065) (lf 9372026963314640552008) (lf 123710025212065) (lf 123710025212065)) (node (lf 1153058410315186360) (lf 9445804900524521013262) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 81605370723245044522893318) (lf 70926889525345) (lf 10737975328) (lf 81605370723245044522893318)) (node (lf 11879702695) (lf 1135014319085289502) (lf 11879702695) (lf 11879702695)) (node (lf 745549) (lf 9371954882630858309662) (lf 745549) (lf 745549)) (node (lf 136904835916005) (lf 12013830180) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5973155865) (lf 3408153) (lf 990895278289092668) (lf 5973155865)) (node (lf 9002839869819446395028) (lf 1080971125435793466) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364884) (lf 864793387331960876) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856897071) (lf 666609715228344332) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 122606352326799) (lf 3195211) (lf 1044956066809086040) (lf 122606352326799)) (node (lf 68723570860077) (lf 1008889885857382424) (lf 68723570860077) (lf 68723570860077)) (node (lf 105181121531399715726917660) (lf 8855392020763685584954) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2056419) (lf 8117261024846317568014) (lf 2056419) (lf 2056419))) (node (node (lf 99517145063557) (lf 3473785) (lf 99517145063557) (lf 99517145063557)) (node (lf 141300197744817) (lf 864790088797028380) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930430971973) (lf 9298276029010826690656) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926889607277) (lf 90169885884436) (lf 70926889607277) (lf 70926889607277)))))))
set_option maxRecDepth 524288 in
private def p39226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c1e983811aa623004c981530fa16a0104986c1d5040d4c2e1339146a61327944aa48e592b22392983c353260b0a64361825d003a0212981c29901094c064278559096e17742c693010b6d26665038998a60313cc28a52ff8d86097401284a4a5fb4b9c97dc01301054be62ac85bca5ef156442785dd0b794bd614c86c324514bce2ef84b70ab216f42c6859110aa4bc63d68836a5df029441f52ed8d860972975c0a525d3159409352e7896e01ca972c7c50f821702971c7c50f8216da970c3190f0e191296fc9cf08694b7614780849213279448452db8ea61c9a96cc1d504b94b5e42785bc90332064412878aa5ab075410552d38802104419452d185be0b7401352cfa36a1b720f6c23103d94b360bf85b8a5974b2c8b485c522e14b2e2e585d122c14b2625c8078a3ab12d48ea52c782f205f419452c5842e462a961c9ab13b516fe1a6810e8b7716fc24d85baa58303a4289524b8f820f5c925485d8f82217295fc34f04a141e63f187b910ce1c044244f179e2e04fc83c52bd8bbe16424c3c987091d4aee1e884168fb71efc3ed51f38f7e47ca469c9f511a549be3df869d23f51f7e3df87de942b49bc50a52b9940e27528e4c7bf23914ade1a891c8a1e7166487952b58d3e4aaa959c3d1113e10721acc2d7022a0d62958c2d706b14abe4ad92ad942e2852955c7bf069e1f62954c31f08394a9e0508118a54b23a44b3ca0712cd4a8e08c91b911b547ce35191f2a54303b494fc4db0a294a76472895912dd25864b08963142524d64fe8934a53702dc1744949942e252294cc13f1fc94a5e34492958442191a949c31f020d0bee3d5834705b20e9c10082faa5233fcc77f81311fc94a3e30a878aa51b065417452498f7e0d3c92449ef93de0ba2945c7bf0d321f62944c73f0e7245e2943c7bf24914a163d586e7106949763db833324b94a0e3df834f0f461a7c3ec528187b61c92930c7ab24c149fe34a820ea4fb0d1c1e882c7082d49ee065858c93171edc3c991ad0fa249bc4c5527987720faa93bc7af05fd24ee0a98f129197232c49d42e985aa0ba293ac7c10fd62162939ca0d131149c616c83a7067e1ebc17e526f942e27da490c9ed124149b64af89fb93fa27ea935c38324bd49a63d58838a3ef01f48fb526791922802180c2d90601499649089ed13fd498e16c833f05f949863738836a4bf0cec3db82d50f2a079492ec7d105ce065649989f88323064418f8194a4b704ec7844fe39fc604fc80a52598f5e20e292bc8cb12c149562f78622938f27b44e352538f7e1e9492683110fb149463df87a9068a1f624f7d24f020123fe50688fe919b23344f7876ca49f24cc47f524d8bde191a499ca0d1265492e3fb885c927b233449e830a923f27f448f49c1942e2702924c7a30fb127ae4f689ea9fc3052c7f052478f060ca2922ce3301163922921c7eb0f1549063d982fea47f0a241944901827e04c47fb48c99192240291ec2db0f821fdc3c5523b85b20bea17fc2d905fd48e63f3835785ae0d5a906d20d246f022c91ac0931e6548ce7c8923181163caa917ca17131548b63f5885aa4571af4914c1d504ad489e91180bca44b074c116522392d623de4f288f6a443136c27e483f8abe049a17cc2d905f120ee41f877110752f065e08c9d06f2329a8f6c7bf0f4a47b290fc7ad107948767c2921b812e3bc28ddc3b907e60c2c8dd895a99a31efc668462b8f8608942fb8644883f107c7e346258c4a1dcc315411189d213b47b9410982220c4c084441f8ba23ef220dc41f061e106a709cda71bfa221c7004da99b52384c4358e14a433029409352178f62188a90ac8a107a22172909c34d04a148468fe810ca41f043c0c08328881f0d240dd810e87ff103c1ff8328939f25b433b88c5918a273a906cf9901323bc2905c4b92413010403a520793ae48164fa8968a4070d1c1289201863a105a285c7bd0a1547fe25b91fd807e01ca8fdc34b0fbd47e64b38a07132547de13d830b125227f44a04455885211528fac7bf23e70d3c3ef51efa3de0c7c42f4501868e0d340e544f989f21dd428051f18ee21e0427b492b93da24aa8f7c7c10a261e0442c425384421922126c24d0622094a8f6c34f0fb9335e06584fc99ab0d443ef4cd186a21f72666cccd19ae336428d8cd0999b333466a851f199d33362928531199947ae11485ef0c8947a63d287d6a3cf0a1439251e5884212ac2ff80310869478e25585ff0db5478619f8418a3bf15fc8eec8e123b727944ce51d9884212ac304803d0869475e3d5878aa3ab1af425251d3807a108421a81f523a325b448bc9ab122d473e2b0878aa39b0d7c0ba8124a3970f6419451c98f461f6a8e3c283010947161a6824aa38728344f851c1940a25c28dfc7330db546f618589312377285c49e51a987ba1fac8d448e7940a239a8dcca05120546de4828a0711d146d64ed89ab11c546ce46f91b193ea24528d7c56f0f3220424d9c9b5136546b626b8506a35715c40d885d6a3531f042d8889510b9469e3e18221065146961eb87f706d5468e3ce86d1232946862698088a33f1f0438e919d8452192a8cdd19b1c22199c675519b8c9e195467751998c9e194c6ed5197844219128cac64f0bda18328c9c32d05aa07ac1c182e6a3230394289518f848e08fc194518d865a0dbc1f6518b8bda18ca3e5c7b70f95) (ReplayFast.packedGroup 6 0x12f47df84bf1f8a3ef4989841f1f754c4e96b849523fa4c467b884ef1f594bce0ea825a973f4bdc97942bf87324c2c25f84bd09764cd415f8b9f02fe05cc8b7905d262205048b04b9f89764c2c99a92fd097e0afc041801300364c5448991670282418a15fc399266a4c2c25f84bd09761224243848508fa0afc0af817f02e645bc8b6905d26224ccc8b0880d0dba4c4c4e942bf87324cd498584bf0976021c14c82be93ab020c02785e1109e4cc42dd8561138b1f1428a492f93fa271215fc4bb0106021c139804f00a24bf41508487090a11f48bc8ed31daa459c133880d0dba27544ec8a0713ca24bc4ce857f0b860a5419481c907be10441a482bf10761d8c02d8b9ea66b0e6498584bd266a05fc9a4c0991ead4d1e0e481c50692105a99ad30b132646d2999c267266946d625f80991eb90e661cc809d20f527c64f8876c87334c2c25e8487090a11f41cc91b522c245b4847880d029a099c36e89d913ca26742bf85d322ad46d68da809d21254c9e3618726a36b02748da5307803a082a8dac26707324c2c25f84c109761224243848508fa42347c29095101a1b744e98a05120646d40af81872072050498352ff8036020a8dad30b097613047c284bf122642524c9c4bb12270a640434483936a244a1ccc48326660e642f44955a3fe3dc21ccd30b090646d499982a1083602742ac84b70b8612fc26084bb0912121c242847d2126425c7c2909504ce201c1f186dd13a627544ec8a05140e2794481899314422554447884125fe0e6c1cc82e1268e057c0c39039023e04e404f8ff5007e03543618587264d4d1e84585590b82140c23291ff1fea02e40598542a5ff156497f5333a616120c25e85dd26a5254e0998f1089074c2c26084bd0542120c20d91b5096e254c7df8f850ab20f849998133028a16442c68f7b1ee21eb405288370fe204aa999c4bd09823efc2ac84bf1f8a12dc25d86c314a612924a9c4bd12a64d4a97fc353096e4bfa4a9d1b50542106c25f933322f2424c1f08953266b097c97a90c092a712fc8bc8559096e12ec2448485266a057c0c3906102664d1c3fe93510736046c8dc8952a68f12dc2c853358b7a021c38a871916261292999c09d04ce46d425f84bb090e11f484b9095100e1b744e98a0512064ccc0af8187207247fc9a353338ab212dc2de808701061c649a451b5813a026478f4483a61612fc26084bd0976120c767916d1f8645e4849855925ee06340c3809b1eb612dc99a881706d64bfa241d30b097e130425e84bb090e11f413384830dba274c4ec8a0513ca240c4aa91b5096e4d347258e491f7e3f147c28559109e4bdc1f085b702be03b49808f71028a4a9c1cd8f7b06a604ac2c88023015a208c999534da69a4d5299dc4f326761e2a9aac4bd26a54d3623e848704ce1b744e98a05120602749a6535186a64bfe14c92fea69b12fc25d8e71212a4bdc0af8187031640e498093479fea04e495351b5a61613048da934d268d46d625e91b4a69b4c2c133847d090e120c36e934d09764bdc0af8187013a3c7c81c813d13b54d3625f934ca66f026c7ae4483a61612fc26084bd09761ff424184b7266e120c3fe930b097a4d449a9c09d211d4d4625b84bf09764cd49a7c09d21294cde7258fbf1f8a156499b448389064c2a9a6d34d1eb9120e2608483268f3bc404d8f8489071ff425e8483236b3d5c04d908e8907099c25f82a1097612242438485090611f48da8f1f1eba3d1497b934702be061c3a78f111eb204cc22f85ff23c6274c4eb8a0513ea240c4b48119000210d28dac267097e0a8425d934d25ee4d1c0c3874f013641fc81c9091027a46d29a6c09b21294d1e4279346a697174c2bd5349803e1292985d30b22114d1e45d88b5069610540c6829d0b7a128c3935335a5ee062c99a534591a223ce50388f2a68703cc0e5440f81c2103a8dac489090e11f401b91e3236a01ba950c7c525414d063e280ed0a2923d64fa88f4936327ec4d8533f920628144b2498f93fa263a99ec1d504194cee21686c509494cbe362878aa6174c2c3fe84bb263e451c9978807267626248a184c526223ed299dd14b096e4ce62ac85dd0b214c4698892e6a57b156495e5337a5ee213c2c592a10b6d4cce99984a4a66b15642ee884f0b1616dc94fc7c5253d4cce36086bf0f154cc60bf92d6a65f451c4069140a65b4b4c19487d5117d26268a484c3228523fe47f8988a5d305dc974530ba616024c7da532b8ba215e2994c02309494c862b28128a5af178496b531d90ae16f298dc8bb0b7a22f43f793198f4620f298bc42d0f154c3e36184a4a617442498f84bb26164c6c8448145029a4c72985d31f26164c8c98793210976020c00d801326314c5698b8072a61f4c8c9858113261e057c0bf9314a61f4c8c98f84bb010e09cc041804f00a24bf49858487090a11f475d91471d72450436e89d513b2281c4f2892f133a15fc2e18295065214040e483df067e0afc118930ea64f2c5c25253258b8e15fa991c09d21114c860af817f02e64c524edc489090a11f44e989db140a26ac48188e302320004037531f81323d3a98dd31b02e6415c0a08139263b45048ff901ea6374bf404191410036004c0a0931980e6415c98bc495024d4a9e2448485254d4c5625d8489090e121423e91472286415c36e84c313a64524989ca051206)) (q (ReplayFast.packedGroup 6 0x464ac80109233256448c48fb92b223ea477c95911dd25f6503897c932326d44c8490b936a242a4dcc9ed137926ae50689f0934728345054995941a26e24a5ca0d1295249650b8924921b285c48649859356288a4abc9ab12ad230e4fa88c2930727d44ca497593ea25d24a1ca051285230650288c0930328144d1476d93e61db2247c983091d25fe4c0848e92fb25fc2474945930a123a4a1c97d091d0c2e4a2830a9283250c185493f92820c2a463c93f0615004646380109187230c00848c191820042970c42108da17fc01892a789564a9a95bc7bf256d49be457926ea0f30f1c83c52958f864a5294bc7c3252d4b0627192c0a45b1f04916528b869e4a2a929c67f24a549363e1924ca4fb227c93e52158f8248528f4c7bf23d147ee3df91faa3d71f0c8f542538f86094a8f2c46d23c91166214845888a310a422848598f822162430c7c110c1216e3e0885a89cb10ac27247dd8f7e1f723ecc7bf0fb11f5e3df87d690bf1f0442f40af85be02ba17ec2d905f9191e3e18646a33b1f0c8ce464b8f86192a321c7c30c85464e3cf9192a32f1f0c8cb46458f861912324c7c30c91115e214845688a710a422945f9885a17e28c8c7c5232114463e285108a331f1428c45138f8a144a28bc7c50a2d0a6e269829a8efb1df4970528391464a0a8f6c69923d94d561418173010e1274914496992d24c4a4f2c46b221525a64b49109219e4d3c4f1c053099a471a387c70f0b4a278c4d4c9e513514a8e032813701424a8c037534f81163e928e1c329020a0bc406649e1899612922adc55d0ab525c61b4878a92d3433c9828f3d01163e9488993051e7a12cc211804b005643f4230896913c2404c885890326a642ac1378609086a4a9c4b286b3140a44544b884d3051e1104043850502fe443a8dac491093616324f0c4b31d2a3a4c09b904b26b2178c88b910b269e13b48e189de92d343f423093051e7a012c032843b236a44444b491170eb611cc612496980964c1479e802b21fa11842598423087627844fa896912ea10cc22084732216141428d910f0bbe307a4f0c4b300ca237c4f0806f269e09bc9aa535982e620fc0e4801b01520ff4206808126af0a1c19449e79356279a9aad0ab26a70a0c0ea825524521274363836b010d4d46232910aa69f05cc41f801b0106020426984d104e6445488786b3269b210c387533b8a06141488792cd89a215642ef92cca66b134c96e53338bbe443a998c04304154c8e1fe828d05a14c6e359870ea633007412a51b5806e12ac21185ff086a25a44b289f5140a237c4b8806f236a110a989cf3d260b12dc03b52a7886a4a2690386daa387259c21951b584de18c48559115206f075476348d992b22362763c6c313ab0a1412b4993901a15fa426c30b0eda470c49f41ed83da21344c4872d097640dc76384bd1d72264c0b989d4932721344c989889d8f264c0b9872d1d8d084612283288413084400b82088537014414d80849d8f3b1c25d89d593aa4c128d2c33f06920332883c183065140de42693552645156e2ad878a93ab46949804989931212f425f916e909b07b425d92a702fe021c4269107097e0a64944484d89764a9c0bf8083009e014404381ed236a27542f081ed0e5a12ec81b84bf1da645e476a92d30e7a45d498d85e125a6072c429884d06524cb42808351107a1dcc3d5919d0d4d46d625d817f25ee4bf48da9036a54f07b4989809d254d254e98c814912a54c6678f813d20714c4e25d9313109e07b43969300a6274c6498949478616258c4a35319897e4d3a989c1ed0e5a12ec81b884f26014c2e45d9319117924165038904a6030a6499352eb8d5e1ab42f7864aa5134a248be52a7a1261cfc84b5107a28e1cfc8a55037a28e1ccc8a449558aca061c4aa4f159e2a3c6478681351e813c5678a81310296413278ad07d027e40da46eca0711b93c2621584a499ab43fc4029106973f0b6c8d249db961a2c644378b14933b26744f2896a92ab4bfc0934915922a3d8c0a08f14922b04f40aa906a920705cc97748558fea217228ac80d0db9122614a8328890f16442c687f10f5a4cea1b5c2db07aa0daa099c487029204cc0a68f12890f121c0aa81411e11121e790813d207912163df8cd488fb0b6c1b5441f85320e663618256857f240c05e8a0511e107b698581ed09760e642608fa5097a443c0bf84bf122644520f6c399261612fc26084bd09760afc7258fbf1f8a3f0c20f817702f63dec0f6813d027205047788f711f7a4c0425b85df0ab216342c887ad09e620dc28a88550b6d07b626084bd1f7e05dc7bd815f04ce12fc7e28489090e121423e89db12aa3ef440686dd13a6275c4ec8a0513ea27944818915133a4a9c08d81190b023dc41a9809f00160004273803f01aa1b0c17092f303da3e424aac4c1097a3efc25f8fc513b605dc7bd815f04ce121c23e84b7257a1ff436e89d3140a240c953895493b705dc7bd817b02be099c72584bb090e11f477889db0dba1ff4403880d1f8e3ef42f0884f0ab216dc28a84db0b1d107e98584bf09820afc7e284bd1f7e0e6425d841f26263bc45cf8fbd0282054c7bd92eb1ee14c4e09e814f02aa3dec7b892ef1f79107e98584c1057e3f0c13384bf1f8a12f47df83990976121c242847d01323bc45cf8fbd101a1b744ec89e5133a15fc2c084c10976) (q (ReplayFast.packedGroup 6 0x110a9c0c4bf27014f562b4836902554d7e35b84cb0e924d7a9e9c3450fb54f4605384e4a79f11bc88553318042082a06bd33105f9034606b801501a14f362ae855f08f94f2e35e8256a79311cc79e934f13c6462a9e3c5670f154f1698e828f053605f40bc92c7231e4f0e20682d0a7830a6491553bf9386265430653bd896a1bac784c82d1036156c784878aa77705cc90c5117a22e12c403291b91286445c358828304b2095c1a9801d0102057c0b9904b027e046a9d8c4a927614ee62668084a76f13bc05e53b589da10ca9d9c4d326054ec62778432a69f4d3c79e53af917e22f49d6c7eb10c14eae1eb87f710c14a3e30d928ea75317bc32253a78922127437753a58106013c19453a389b6144a9d0c6b70e9a1bba0f1c7570c4d00460168461002210cc0f1896b11ee030a9cfc5fb0ddd0046210804b08c200444b78432a73b1adc3a486eea73707b49ccc28324554e5e2a5857aa707152c9c1539388824e3421953818c06117c9c0535ba6b610d29c6d1c112c94e26301846d08694e0621a863126b725948e08442a6270f4c23e45a38b4626a44bb52a583b61e2a506c55909924752484d1c1119d07b648484bb141a07b266bd38d26f9283648484c7222a28349c08f3c83db3e949ad890919ae46640f690cea227213c2db4909941a3cf488992a51f4a242435991151227134c14c8085002601c2484d313221a444c5068f3d254a3e9487e84ab0842244c0bf910f02e6412c2ab806902be123c484937d272a404a9bec0a1027604623fcc7f906d503ae07380eb004d4a96489937d02be283479e911321fa00c402484af00ee01c424b8017007e010412b9013215609cc304807f254a4db24b4c4610885244e4b4938909224e4c4898fa4a72b00fc0385393941a3cf44b49381a7024e46763801700e14e3699f936ca71325a49c48969271a005c7639380a71f18ec228538d941a01d479e538b92ca15444a153899f4a134c48953838b8a15ea8dbd1b700fd230e12b8259039e0d4c461890702394df68869313941a4c4a97dc04100e1445e2a8854b209625548874969941a3cf44b48fa500ee01c424892fa92d344545068f3d12d24df49c191130e66433c3989117082625a425780670d66072487e85c30bc21084887910b0a9613a44a189970af54df688a937d2703024c867537da2261acc4b48a0d1e7a4e04257806721fa108497091112712274c9be8942a713444c25786dd0db62014304911721564e1e20993858eb646329c0ca0d1e7a4e0c87e8067009200c49c0538380ee01c424a8015007e049c809813b20954e065068f3d21fa108488984af270223ec03b8071092a005401f8041024e404c855904b09de028406181e300214e0687e8421130e4df62a4855120964b7e093801500e125a688680932226433c4b48731222e178c96f537b886613a488552c58f022712506c08b1f4a283425d935b258a2836889808b1f4a4dec506910d09664df40af817f02e6443c825854b027e4e0446d802b00dd4dee134937b219d4e06506910d027e444c259806523724d9c08d86b306a6445414c91eea6fb444c506910d01163e948c584b300ca4c7488a937b26fa4dc4809802b00de04fc825921909364dfe1418086a6fb1acc47282830102021c02984d12212443c211854b130d4dee13790ab26a74d549a9537989d210ca9bbc1d3004d4dd62a8811aa6e7104c3a982d0a6e30544019806ea6df005c12b4a078aca281a9b6c4ef0871470e02191c2a6d7279c3865367a37215449b38118a6d346e42a8811d26cf00344a153658aa2028408e53638c62110a9b0c70d25ef279c4bc4a0d941a12ec97b808b1f4a4d6e0bf910f098612f488a910900a64c0a97bca0d258b022c7d28cd7231528368898e931d2a4b1439692f7141a178c0df91170e761cc439f9111222a433c0458fa502fa05e4147918f05a128368c592f7258a444c2598e931d2a022c7d2817d02e6412c9b0911526b60a6c50692c7202610349ac81cca6c305e40be872d1d263a54398872f222e4444209918f05a54d7e31d8724a6bb09fc194535b84de40dc85553598206041419452f7a58a444c97b85e3222e1cc439f911526b2433a97bc099258a444c86792f726b3022c7d2931d851e4c062698086a5ef433c88a8731222e4b7e20981c8a5af127412b52c5813225a2951c4cd00a6022292ec0a5019d483e31e822ca3df1b0c12c51ad8c7611528ccc4cd00a6020a8c6c24305a5462e04c90ce941b057c0bf8a0d0aae443a66bc4bb010e020c1478053222a12fc884448785b6121a511c42125bd285e070920e941b00cc9514a0b8f2a49724c5c51f1315281e26792d6940b133c98e49fd8f764b12480c137120127d63da8cd693e71f048f749f18f76462a31ac7bb0c6918ce3dd8632886710842194437884210da21cc421087110c62108430886b108421a435b85ae0d6a283c7bd0a0d27b63de91ac8f9f1edc3e747d38f6e1f4a3e6c7b70f991f463db87d08a131ef4284484b8f72212a424c7b91091047e034811e823b01a408e411b80d2046a21fc423087d110e2118442937b19448cc411980d20462173c2d505cd0bae16a82ea80ff019c03f4441884611024ddc3b7231901be032806e936b134c980495589a225524b1c4cf25ed25464b189509247258c491493f93fa24fa4acc9fd1375) (ReplayFast.packedGroup 6 0x2e763da82fe97373d6c875808f1f852e665cc90d104d6429a5ccc26504c242b25cad0d501263eb25c8cf59095a44a2291c52317322e6c5c8852517292e6e29685271b952e662918dbf171e14fc6e145238a462e745cc853b17352e762a0853d1bd9148e29185290a562e724d7d2ad135d53163008cc4a953023c7d654a7a952529a867c795219d530e4fd89e8a983197c62754bf92922822a5ec6710cb63762a5dc6590cde19cc67554b98946126ca5bc7c30f821c82a5ac46308be448aa59c05508a952c602180cca95f028c06654ad88ce11bc89f54ab8086034406782d926d552a6a5494ab0ce6199467154aba95233bc3368e08a95319bc33a866919c1529ea5394a91ba219ac6ed54a98cce19c46e954a79992332c3318cc4a5b7213c96d54a584b6095c1e982930651528e492891a8b2b0134221458f8b1e12542ca54a1a3b6160aa4fc8430b4952761a6824ea59f12cc967806ea9370a0ca4cc407059d525e282804d088152561618256a6cb4d94061837b0b01524e4068580a6fb15449be54918d7a096aa47c4eb270552364ce8580a917041420681cca91310cc4ce857aa90f0c44086548585de0332a41c497092a52061b0812b28ff008412d547d80961102a3dc03108d64ed2a3cc0a528ef0d840955475840e082ca39c69124a151c63b887da8deb1e443e546ed8dda125c37a546f84521912a36c3230c8d51ae3f585ab24294b4601392d104460ca28e5c7830ef208a48e554698fda1fbc2525467878e2122a32c65113e1518e14e817d010d518625b858ca8bf1fac44a8834a8bb1e543e8447d879611f29dcc0532771516e3f18848a8b3224c1ed87152459499e3c985390202499c3e754578f5e1fc423e830f07a648ac91d545590d6514e1de83eea8a31dc43ba85ab0a260c7c42e544f8e22217aa26c51f13d91dee3b7877b09f9512e29887cea89302dc0804dcf9b9e332c66386511989373ea24866b0cbe373aa24cdd90caa374aa23c87d06721f3c93683eea88b1adc37854438fd62172992c54b264951062ac943f899e1292a1ec6310cef19dc4628978a8771fc412d543983aa128c2af855d2452096c140847ca86f0f74430543589ca1aeaa19c04125cd50c64a189d30db950be4908936a7ff4ffc90c5429847250a430653c58ea24f12886c559221950b625186eea857157c2c65429932a2472a13c4a30b19509602783fea847177488954218abe04aa889c4cf2225123e24791db0af1507e0bb9218a83b1efc353518b8dea1bbc3f6918aa83713440bf8082a833209c2f1859109461baa9fdc0fb0179277620982d2923324644ee52a7904e162a886c4d10b7141ee2a8897ca02705fc98e4fa58992115279ec4210bfe1cf495349e58aca065a0f6c9e503da41ec79e9419096e44340a39013007e124404893fb1f49506603b8f3ca5bb1b0c96e536b81460ca24a2d36b1289505e3fe86f2a7fb098ca0b49e5a7fa124479e91fd13c94ff679e89e503da41ec9fe803f27f7502c9fd54178d66501c9fc5415a3a207c2a09c03f25914d2e01884a909d211ac9a59411933a10caa07d38d086950369ab818b8316020aa05c28300ea021424b9409803a095a2b1c5630d8e1292a03d2c312894e5e01e86090871443e4ba897ea1fb12a427793b1133a4e5a867c3330f99279679e89e5260a4432825c4ab0865279687e9013209627949d8504b83da41ec04e90cf21fa404c27784a927fa03dc01d896b11ee476c05e93970142443c825937f89a2061c9bf54058b2216343d687ed0f154fa605093e8a8071fdca00c3d710b54ffe1ea812aa76300ec9d853fd83da41ec0488fa48a5f14bc28d8440a7f70274867534b89d24d2a9fcc609237d18de31b93bca3f303b428b51bf8d6646fa2a1c43323f2150a9fbc4c312854d5e041935701094fd61a182fca7c713b49f1922308654cce999806e934323ec4d053f389e61aea244c29109114fc60c5818d06514d5e1ec9356a72f17249cb53ef814a04aa79ecf3d03da025c83d53ed83fa009a9f5c9510ed94fa60b1855702314d8e3158458a4e7013c0288328a20f12fc9b1498d830a441a283c4d70a0e13c4939898ca7a710a49e953e389da4f8a9f3c05706514f9605080bca7c703e405e53e18d661bfc36d53df896a20b427a8592a7bb076c2fc53dba7a21e2a9ecc343021d4f5e12b825b043a0f4c14f51ad899646b2749c5c70af107b60f693cf1d254f4e35b89e0a79f12e403b490791ea241a9bdc7a927a54d4606687b5019d4d3e3f8836aa677178c2c85333a53a10d235dc6bb23171ae43c55117819a033c3da923aa22b076c313510b8eb2209c37851098042027c10382e1018142ae4ba899a9d2b14142204e939e7a4d3c855918b1d26278c8844e93a21644342588e951d2607b43ab93c5222a00ac21184bf222e259487e846126f5442e4f181ed096a3a547498757278a445401580652212108c02584bf26a243f4256910b267611044b9897512ce10d421985fb09ce13b4809890320964f2435884a312fe16342ab9332a79312d4377539b8cd22f3a96ec29904b944464be89a4a1573cf49e4934f231642ac26680532332021422a845325ba05fc0bc82870c8a1e1428950aba2224f3c01581ed2212012c87e84ad273642ac9c4896523824e0488a86b709a64c74147874d02fe1c94887862d097a)))) (q (q (ReplayFast.packedGroup 6 0x52ec663518d8eae4632a25c79328954e260179388a7f312ac9fc536d80764db2505c2d51415563e1e7958ea9eb146ca7a5579866655e22cac4c10b2955961e19564aa3b1e54a8e4cff895a33faa66c5e329994e5e2559396a8af0e94a2b545d86665172a31c4d328c54dc62589370940f05dc50349fd8caa27f2944c4ab251210d2af1c4d1031a0f6c0445577874e55daaf0c6bd25e5577e45292b6a7bb1b149ee4b9d86862e72aeec0e5253d4b063e292c0a5171e9494555db893a1bc2aacc4b52ab1576620382d281af035c10455d788be441a506c429141957562af8590aba70f3414f55d1906656f2ae7c6bd0de105c60b881c2ab9b0d9c19447078e0e1692ae5c36128fe0492ae0c0a5239a101ca3c83610946515412d83a904b205c400e801705de4b42a9ac0432b81143e072850f2a6957263d98622ab8f0a149b75281a5021c82ae2c5ef0d06465aae1c5df0b1954960219524ab830bcc9bb9359296156fe07980c0a7f3098c9fc55bd8abe164a87ec14721f956ee1ae828104a956e635e835d04b156de0af95b584e601faad9c4ed272d56c630e820aab5f0d443ed55ad8c62288aad5c1270936020a4a2c4c3128956a62749382ab4f12d42c655a5818e009aad1c58509494f2635e93c8ab4323345048810ab3f129498bc42b262d4fa609793e8a7cb04bc9f2559d8f4e1f5aacdc6c30ea2479aaccc4230a9612f44a155978e4a1c8c1ee86c1283f16c442e47f98aca507a091c1230ff15056a0a8434ab2b136c28853f78a964fdaac9c467220d5646359872f0db5563e0dd94e68e53132426786428e471ca424e8722ab1b55e40ca90cea8ab029409253778852015c9bb4e95897a3a5238fc85f24960f441d747198e321c7c25249618fc62584a2a558b8fce204278ac79f05d1203e3cb880e826704cc78a54f58b3653d2ac4c7b501964fd2ac3c33b0f9956161c881eb05cd203e36a87e706fe203aac1c6f7109155861e19560ab030374080557f842a08e2abec79b05d125864b0880eaaf71a7c8fa55798f2a0b9aabbc33f2aeb1ebc91d5573914e0d2c8e453e78f2a4f9aab8c70110ea1fa4a33556f8fce4ac2ab6c3db10bd55ae3f1884aaad3256c9568848a367268c4fc41f5a36607d2a23c78f288d559e2ef81c6aacb1fa4425506982ca41a2ab1c3410f66080417f55618fd2167442547dd8f521f72aafc3cf0831557605080c2aab70d1417e47dd868a1f72984c3450f5248ea470d30911c142663ac88290de13f2e3c0885a9f0f42647c381631f9542660b481612131556641986f0aaaf12cc0375555a40a25faaa9c4290856539295dc34b11364aeaaa8c173262a01cc00d8491010526b63d38cd090a7214c0c085bc91df23bc4d6554f87c620244475103a20609947a654e3a9c61f32aa6c8310f15552e5cf85baaa93014c0135547a90601daaa2c4a10e55121e243812aaa870d34124554186860be2a9fc04d220d54f624b825aaa7712840135539851e4ee2a9bc26b00dd54d69a884f7019d4c1e0099306aa6700743158454aa6312fca875361897e4d84a87552f8bde190a7d9c08d1f654d160319345017524264848062aa5b0954010812a839703cc2e181caaa5704b40108254aa53101c0e65527815205c4093552585e6081aa91c0532359548635e9512aa3f188430c878a8e1f020c042815f04e61c3aa16c4952859547619982eaaa37203435992ceaa330b5c1e08946a8170d0c065810ca6f3074c8e146358bda18d29b7c36104b14ca62b4836526514b5e23593788b470a0c2d180750026005c96b80848b470a0c248849726de502a220c465009614142d18440aa2f05342e4854b095e264aa8ac4ad006e10caa89c1d506c2096aa88c4b509461b8c2c9550f8096110aa86c1d504a9542e219899d0af1542604181cb009e0144969550782964d2aa82c0ed0a25540e30e86ecaa0305cc8cc54ff8aca143405684e4a9fb05fc8cc4431a40a10c2a7dc403059553e641486eca54f15642ee92a6a9ef15648ea544986625122a7ac0df13d94f9e19987ce80ab01549f354f38f9211a46dd54f18472499693287d0a9df075410744f189ae13c2a76c3cf03260c4c20c54eba2b611ac89549e1885227825bdc2e516f521362f6884ca9d3014c2668452a71f132c9c754e786921062a72c0e51389538e4ca89f8a6534ca409554e186924a4e9498418a9bf065417554dd8086034c010820c9fb31a841264fb18b0e1eb441a4f978b623e561ee885e9f1f3ec47c78f950bfe3e5a7d8cfb10c0618247ec4fb19f6618047d84fa5938a3e9428954db8f6e0cf406d893ea97b1a8423c4cf787120e3c1be8d6097b7022c7bd4bd799ee33e45eb836f17b533e667b837306f233e2663d4bd1996195c6634cff89563d6a67bcbd919ee0e1467f54cb85b60b64a654b9997323ce267ed4db1a2233f41b78d0aa9b7536c67f837b19f1536e1ba838719ed536623584652239535e89f94d588c2448a283c59b0a0d534e06f898aa243102c1d94b9d81962e72370c46b08ca448236cc43d229d120636c84810dc1534671b808f1c95533e72480931d0d0a5e018802f1cf10a4e149829706515336415858ea997102c41583aca99308cc67054c7854248328e8d29d00dd43463f383c113ee25241ab50ad886a47440fb50a78c2a156a6f6c0e9004d370e16e81db0ab5) (q (ReplayFast.packedGroup 6 0x10840218f0128f6028499f89651eaa46e48e081192d4604e47a781ed099a4cf4b478f5d0d665b1e2619620a67b3d5c7a985030a26150c26d85cb299a3d7a4bacf531e663d6c67f8069017610849818f5d0e6625d48cc8f4f2d8e3d5c99e8f552d9f5a5c2a896cead8f3d4c03484210aae14144be89732c454cf68cc8f4f09a2177caff82732d8d25d67ad8f3326063d7435987332cd63cac7a98e371c6633fc03480bb084205f40bf81791eae155c261962112fe25944ba93b51e0200c48f284351eb217ec10896a31e9e014c99e82f12a2d4ed601d93b4ada303ec09d80bca6073d4c7ad80bb25ea3cac8ec896523820a6498193b91e9e57fc74a8f56ad9f5a644b25677a176459cb3b90e4ad6312ac21090e7214243b426196b0ad9b12ac8138fff205a4ff626193fcad97544c1b096c9894604a2b63c4bf259a156428185bd2c4621044bc89e726355b1639986b32762481c28a56c38e2a1c7435356b180d2155c35996b08a8703ec2a156c1a7622674b5e55ab802600540b995aaad7f020c00d80cd067e070ab5ec55109de04ec2bd56bb80264ecab5cc2992bfd5ade3e287c10b755ad614d946309a60b6419f93a4ad67099c4068480ad6355548ec56af901a05042bf56ad93721832b3dc503259959e644b922cacaf05cc41f564fab120bf43d7858eaa2f10a426693b9233205f496392d104524b0422c424b843a092a4dac3cd082d02eeb2b964f2cf243ac83b84ab25f642848ec860912da25ac96191db01764394b3d826d2a2e053440690e70dbe120424686b30e5a15fc87685d5136a213c877567b83da5abcaa39044817743ac85091d912d623dc30484ab2cf6439cb5890452a8e07b413696ad006203dc17281450176474ab58d1d912ca46e49f496acacf712dcb3d9045030e20fc00a8078acf743ac255967b2d595abe2a881352696438ab56d1ff20155aae25584352d53481c36f5679813a424c25592fb2cf241c41318231282a073c20f56a78532095ab52c0cd1fe95a8e0258e94ad431acc9fb569f87c6425a05dc00b01755a760038062ad3703f407b9022823b0d4c08e56998d6612fc4a1497d8d6612fc4be569789524b5a9f2c4ed27c94ede9d89223276d5a56459841aad2714142888b1cad230f4442f530389a6011c98150a3a14a13a485156718a0a59c2a50d4a112d55a3e22984590c7611eab46c47b08a917e60eb85f8ad17139ca6e56898c761162b43c6b30db95a1601080d4a77f17b49df8632ad07271c4ff5681893a02124d5c9ab138627f2b3fc8cd13ed59f626987c10f860a64361872aacf74da48715679a12a41c4b3bc6b32ceb1cccb355673a3b225b496193f927663d72b38c0f90a854da6050812f26d159be4b692c3090150563049414acdb0e1ca6c566b807a182413192888a8700ec27685428147028ca58566981c20ca2b33c1d52a49599601380a3091104860428499093a1344013825d0102039e0738120acc71acc9445631899a58c29dbc135006203dc05093b68a2b099c28a5661a582009aa18c6b30e6650c2b2fc461228d4ff621093fcacbb0754b2e4211847a0842b2ec36104a9595eb2d809d2cad596e23590e2acb34b0c36f565788d6422a8d8c46b22b900268d8800903e159562359156918f4ac44a588c6aca7210c6d656518abe04a2b27cf1f013a3ccab10c0692c4157ce2b295f2ac9b0d841d7564b8c3e1e2ab24c299277104861ea81210325591e2368461228959167ac845f1e9d40f62af93ee9fc305240a78ff4920324047f0814302a240f27f0c9011fc23faa9f6c20527d9590e104927105a54cc600a9330ac8309041788208ac7f05240aa908cac7b4774037418b809e062ab1dc0971cd958e61799637880e0ecab1ac49509461bc29abc05126ad58ce029919902f24d5ab18c7c30f8a014c22c507d82e604a27f8d07d02aa05447f8507da0fa053c7fb562f829e13b494ec06f253a10ca99fd3b1267e4df2b16c40703d958ae206824705a558a641986ecac4f4ec494e9370ac4b1af437755db8922576ab11c4bf28f958862ab8942ac3f11ac2369158ac3b1d5ca81561b8096575a176c24105d958662bf96178aa2152c82e56158aae058c08d56138d7a0a0c12c536f8d7a0a0c9b7561185b20b6c1d8560f85be0b6c095560d8106060c9ab560b9236249413d48e189a2061c041439780de23841cb52ff82e64bfc41f560983aa4c4a9e3c569278d4c4e12d931304ad572e35e95caac0f0084092560580860bcca77560389461bca0bac17526ee470ab00d3f30b2557fe268817f010d57f600c8025040d57ee2f281c8abf327142e055f789a20222afac833075d0bb61768208abe7029409655f18922127437955ef8f6648eaaf6c7710efe189a9d2d2c7274957ae3e280ed065150763e1941cabd34d640e155e78306463aaf2c2cd059e0d1c12751158d7a096caf09114ab670e8c12d55a9896a20cc95e534d89864d32a8dc7ab0c4d143e179820881d303a42875415807a50524b0c86b12c14f8e138951a99af00ec66b536980764f8a9b3c06926d133e603493668e3f49d438f4441897a110267bccf719f1506625a9418a4cf0cf49335381807a4e02ac6c4ab2b65561625495a8a9b30cccac654d78f2e5612429c5e110a5525e2609496a5af00c496b54d5a9b2535aa5dc46529a91b8623786e0998f) (ReplayFast.packedGroup 6 0x544cb1cd62f1ee1544e0038fc7100e00dc2568043206e3f1439886b30dba4b3c4eb813d240a3dec82584e724b94cb63df87c111794c860bb8361264148feb7681cc800f022c00351e3a64648fa003d32d0d9200dc25696e72a263e3c21a896d2586001c39687531f823e447e2826f0d66478aa6ec26f1f21001e21084ad006e4cb4a8986c91f1e5b9c21a896512da001c7e088c525860194a6e555d850a0b3aa6ec4131f2208d416782852de1001e99696e7006e12b436495131f1e10d44b788d908263f0401b84ad1f223ef413782350bc6505400394dd0399544e99696e7082600dc25680650842544c13896e90bfe10d44b6896512d64b0c47b90372dde1cb47e281ed0d661b5c3fe96391ee255747de93f709de05447df83b305c2030cb79c09f01424ba47bd555d882653341d784e72c6e0d841708f7b026e5572b77d6ef206e4cb4b738037095a5ba42ff843512da231496189650826019421082d3045e5bc67e286b30e5e4fdc36b867b1f7e1ff43e385e1117d5bbe99696e72a2609c420982d3059e090411d8fbd0bc6392472581ed050254a419496ed81c20722a89d0372dd2544c3598fc4aa2700dc25685ff086a25b496191e30e5e3f127c1c6b10d663eaca898f82add71acc39792e0add34cb47e056e788da3f02b72d63903d95b8eb338faaadb713a4277902280af1d6c265863b00ae52ccb6d918ead430b6c97640578eb6015a9e3d3c702594f8e7dd845d1f694dce0aa93e2a65b022cb4e808b0eb6104c9b99387265a1d6c2098037095a01ac032842124663ef48ec962712ca25bc7b888e500de04fc5ed87f91f7e0b3c14296a11f895b7e8b384e922b946b630f87af0411015e265863b235a1ab4a5980570faa0ca4b6dc28d10a21c8ab69c5fb0c121abc1218f90a9574d64a55532d8eb6104c0459373265a5a762358fbaa6e701ac13782d3048648ca996c08b0bc6104c01b84ad265a5b4c7c891d912de23640e680f3050a4dcc117969d28295b4e81b932d81163f143598e4b1c92178c3ad8413006e4e1c7c886092d561ff445d81c9039a0f74070932d2d63463c13f82d0ad17132c31d959aaa2f18b4acd54dd81e6018a97fc22725a115b601b84ad12de2394037896500ca108435996990ada5aaa97ac05308a547463dc87bb0e152e765ce83b281775b6c87596db0176438a884c015221123762568037086a54542fd968a81775b6c05d84ad006e01942108e871d1211ac46e90a104de476404b896512de41dc8e088e523a201bc97f900b25ea013c02990e12d46439c0bf87f92bfe411409f90e50bbe122408281c4a5eb4ecca0d90ed21ce1accb6948dd88d65b6c05d84ad006e237480584ed28f6025c07d896512d625bc83b91c111ee23948e892ff04e201b40f680bd267a5ac28e8c4cd09a24384b5190e691bb11acb6d8e891d0e02ec256803700ca108446e827103da581497a85fb21da10d43598965012e41dcb6990e709a2506c0c595ff0036014414a91c291bb5b6c7448e87017612b401b809720ee537400d804f00a2014c87088dd21ce05fc3fc95ff208a545c8729697027e4742a8bc5df23860f340e454dd808611ac7448e87095a00dca0d90e711ba43848cc815f02fa05e40b99517208a0c4417881050aae53744b2896f23722394037813f027a470c06890e503da027c202811f039a0d4c2c383aca9bb3a2474384ad006e479421a951521d217ec273821129b9237623584ad006e5a8c4b988dd12ce01bcb4b843521ca17ec48196df20895b8634d847aadbf04f4b0281ecadbb177c2c756db813202eab6cd0930c1241c2b6bc5df25f15b561b0903cada74fdcb6390e51206411297fc06f26e24bfab66c6b30e5e478a97fc13721ca4bfc82256bb8bfe12b401b872f08be56b2b58c0a12089524e277854b29255a3e2af907cacef025c848498d931a4a8ab3ac7330e7a45d2b35c42d03ae009a35ac6090bfe42fa2aac6b50aaa250ab2dc2290c9156ae3d58628935f212c4d785d691ff1b1c12b44f1820223fc278533d82e65b2a79ec33f065125d64b391d88177108405d897508b63cf474a933d29d653548d884ab00a61334a7e845527721acc31682732caa55444a287332cb555462359058a7fb438c22e90e0a67b25d4981c45b29aa014c8d6961e99af154466b494580d2155c4a24f3d92ea11ac7a94975817625d49818f3d1d2a418482290630d661cccb3592fb20813cf69818975017633fc7ad8f331ea63c447ae81730d661cccb358f2b2d9607b479e8f550a2a275c90292d69e7b59ac79581732d9607b41338e371c66595c481855f01523c0483e803b06ce3cf49448f590bf60844998530392ea02ec9818e9520c2416497a904123b225948e082992bfe4ee482e96a320ad3a56ad5955092eb02ec0348975267a004c0148041007e506c74a84ab2d1e5ac49fe96752d9a028427693b512d623dcb6893052ced59d62468557217a59d48b753fd80d24ff42ab9156ad1f5aec99e4e95817625d499e8013283600fc020802921d6456c860902b22da08c407d968f02be46648a3804b12123a52b47d33f260a4592b39c4e92ce54ff625590b922ae4ff48ae5673a91a5a5a99ec07112eb02ec67f8f5b1e663d4c4ba80132ce63cac021933d1e0251ec4b291c1283646647ab96a31e9d4cf60bf8f570aae05e40af80131ea6))) (q (ReplayFast.packedGroup 6 0x16348aa428b8a86090c003828b0e5a3ea2145c5431f56001c01b828b25123f76358828324510a2e2a18243000e0a2c7d4d5d926a50a2e00385430bf63ea41218fab1fba11cc145917fa6a6454e20382c88517218c14582c50412217c686937b1a4621c468f4fa984864c1ca0d4e81851e57fca3194b71d021c9a2a1c0070a864cd400e828f2cfa5a849e24e81a78a1e0c42e497d9d0239fc9e245439f56001c8a98863000e00dc2568b810c123f747d490bd217642e485a85cb12fa141448185431ffd454e7ee90c323b225948e08fdf22de45268a496a322b93f7e14195fe9fbb278c0034fa99f5242ea7edc31d0c953eae0038fab04863f5e7e593529f53177c7d44fab800e3eac7e6d335003a3b1a7e5c4071f730a0c1644fab84de430c85d800713c611cc7d585df04de42e413790bd108625f40b99651275601b4615497da17a12b40328421216a5a8c82089730aae25f27d5c00713c611cc4318fa904de42e4138826f10c607b485e871f1086172c6e64fa9a8364b340bf855909a257fc02789c50b7a0a2c7e54f839f0611a422f914c9f0745fc22e91529f0313144a146178986185a7bac8051705343e0458fb48c7b1aa4357941d0c7a1f6c3bb8328983325ac47b80c48daf1cbc39891768c7354d4120823b26d5001e04580068c2f201435984ad00ca10842e3854b27ee123c4e9842f2da5001eb4e80068a1f1e0441a44818c2e0bb631c93dc8147090cb334007806e12b468780a30dae0bb400385ff086a25b44b792c311ca5b3403790372cdd001e17686d70146343c2878007006e40dc814848122ee1cc48ba448183da45dc912917485db022c17686d7006e12b42ff843512da4b0cb6693231a1d0bb60458d0f206e1b5c051850f000e1b2401b8fdd1eea3f6c3598b810e6217ec176848118324b3a36bc08b0dad3dde9c593b08daf09c40f680071f8e3e0439d8037095a17fc21a8965237225b496182710146343c28780070d921b5c60cc7fd206e101cb1b83af24a20d843ae8f8f183221f462b46d7a06e075436b8e53091a1ac47c18f7704b604dc050811c9f03143c7e04e518476393e13f82c889030754add8e511c9e054409b8fd11f0259742af952726b9028e04580a282eb14e43e840a3ad0e343c0038037095a028c0ba85ff086a25b496196cd206e3eac2408fde82eb143cb4380071fba028c7d48d0f02ea40dc7ed4175900e39447278037095a1acc5c1873126e65b9c4e98fd11f0247042af87f92a4e3f5c0ba8fcd2d463ee2051d6871a1e143c01b836d080e0bccb1b83a90ffa5a142ff96ab0d66028ab43c08b2d0d5b4e35987310dad5a1e13881ed006e12b42878d0f04e25a142ff843512da4b0c20382f32c6e0ea43fe8e53014740dc0514e538d661cbc36b40a385b60bccb718e53048208ec1ae80a2ad0b393c7288fa903aa599c17995bb048208ec051d35901460ca2240c73b100e1202b37c1ed029e40b2ae0c1ed029e40a2687c08b1a1d53763e087229f1b51e424f95c09a1f343c7c64f8f9ef604dc7b84f8d806e12b4364850f1f1e10d44b692c3000e3e34a6e8fc70e763f02a6ec4811f8e201c0f64d0f8d92143c7c7862529ba101c01b84ad086a25b4961850f000e343c39682cf050a59bc7ee872f1fbd59be39d8b811fb5343e2038d0f09021ff4b1b92511a8221f47e34f8d84de09c47c6566385b20b6c1d451c3814a470ab17c037095a58ba912c6b3244958e6304966f23b14896403814f259d2e0e39896868a1f022c5c194dd0a1d2e0e04582430a1e09c40038037095a3eec7e396e503da101caec90372cce0b243968fc51ee209cc07d93b509da25b44b589e711ee4d347df806d2de602f2287c08b244a143c0038037095a3eec7e38f711f224ed4304896f170223947e2806f0ea20a140a78b82aa2718245c052258116489292ec62d099e566a912c50f000e00dc2568fbb1f8e3e4430491d912ca25bc8e088e500de2e047e28751050a5a2c7da96a31f7e1fe47bd813d170752640f64b818e62598a287c08b0a1e090c0038037095a2e045c1872d1f763f1cb728f712512589c9da85fb24b92e0e01b84ad2bb207b4b1c8fba9703143c5c08fbb1ee203ec5c148dd829e01ba287c08b1702090c0038037095a3eec7e396e511ba544c396875125123f142fd92250a1e3ed40f688072dce1b747bd89d30ff24704b518fbeaa27237408296e5000e3f1c0218243006e57640f688072d5617ecb69937b0fb608343d3968491bb5b9412188dd0e5a544ab72c6b3264740dc7e24b8181162e025c3c55f2a4e05d25c0c4730486001c01b84ad1f763f1c5c08b870e5a1a4c3a88fc50d6648947b89627276a49767de896d12de4b0c47286dd00de201c09b81ed1ef60bb42af9527021948963598e4b1c92040c28781ed26e65b9c7de8f7b02eb010c0ba4b87800e3f1c1218037095a57640f69639048657640f688071c9639240218103170e3f1439886b326e64b3c7de813d1ef605d62af9219014a05d25c3c103020a090c991863b23c64d6402a92249703001c7e38fbb048612b4a89872d0ea21a747e286b311ba3dc407d93b512da4b0c36e880703da101c5c0887d170d23760038fc7095a23744b692c30dba1ff440396e491bb010c01b904b11ba139c179925d03da3decb73c807027a4b3aa89cfbb048600dc25695d903da) (q (ReplayFast.packedGroup 6 0x157c1b083af0256207c4188021015a4cbc12d53278d7a4c9a9b9d43b26254dae8ce86a6a64b4adcab981cca5af1e8c41c4171811605c28f3c4b527be164c40d93da82e305c47e051d18ab2570a0b8c1711f754736256803702aa58f44b8c809264905c68bf875723a212b401b806b243a25c47258e491f7a4b5c4b788e500de055409f81ed17b6101c05282d3239a05c24b8ce4b23ce07b47248757095a00dc9b585fb0c2a186c21a855b12de2394037813d17b640f4977952707aa463c9b984f312e14dce25a858d037e0b4a9b5c4b50eae58929aec4a30b254cae0ec825ca3a3022c7e091d104d645fc0458f910086090c30e92d4a2ff022c8bf532786c21bc44179114a64717ecb124171847e463c9ac8170a4370a04adc51d1a3a20234035921aa60f50b42b3928ea3a307b48e8808b1f814b8641984b50de547468e8808b006e12b421a896b23b625948dc806b22fe01b490e8757080e0b4c11f82cf2cc60a049678e4b1f7a3e349ac8bdb038607342a8815f0b864dd42bf83530ffa0eba967c757244b1af4aac51e78eae101cb318fab2ab220cc25a861b094658028e8c08b00da45fc2fd87570dda3eaca168f850eae101c169823f059e598c3fe84ad006e51e41408e4b1f7a4d648c781c31fba07340bd84e70b865044b0c517f808e3f0a8a4c757274d3f7635e80d128ae096c0108fdc9fc3131c2ab8169293d3f7600b80ce9f571d5cb144f3d90861682502cf712c4e3ef20c4c18914093a069bd87db0f4a083273ec3d10e4d39be7f081ec851b0a241464e6b8eee1f6a6eac7c30f7e1ab26e8c40905a534fe16c82dd040d1f9636191e6851b0a3419446d7a3921f6c3d385928c0b0b6479e41d1850a4bb2023c007006e12b40e885ff23ca25b44b7891711ca236404b808b1f0a1814317806f212a4cd400d8013008e1b5c81b90708daf08d40fb806305c202cc07996a48c0b47944b291c1000e09bc838903713c64254b0d908883a3074400396768adb0a1499341d1812e074226cd1c111b5074630280070d9200dc2568e6b1cde1b5c117824320e25b6413791d9282a25b40e781d1122e07dc4f1908909b23b1c84a44d9806e12b44b788e500de25948e0806508421acc5c0856d2d32588cb5587e509b21e6c1c995a08daf1b5c81b80070c0a34fc84a86b3006e0a0c6e885fb25121cb41664dd18dae374430246d78c0a001c69f8e6d1ce200dc256907123b225bc472806f0dae425414784d30ea24cd414d82d1010e006c009804f079e0ca42018349067e07b40668fe08daf00dc30280071a7e1b24b6c8b810dae0a0c1664d3f800e09bc13890711a7e07b26e8c28324524c1cb404d3f850648a40ea849d04aa021416480130742081a67ac8a526f5288e3ad897d88120b3a302c007051701ac045921c800f001c4be93b929aa0a2a2a9c2c908261d72145c0071f9a154c003828b12fa4ee4aff917522de47944b291c122910a2e4be828b0aa645f42aac4130eb60b3a2a9ca23000e25f49dc80370aa618bc359828b03360a842aa8475082634fc1b69153059e343467a82530e5a0ee41f88d1b2512257c384860513f6348c44c8d1f06721f3269fc00727724d4c23a80370c5e1acc36484ad0c4a1ad46a88435251225948a286ff1a3b4704a984a23800e25f4511824322fd288e4be828b0aa61b5c00393b92bfe288c20982ce9707055409e905a94470a2c86291d912ca45c48a591c12d46457a36bc6b3006e1cb43ad92890c124312317c6b30bfe1cbc94445558d6600dc36b92890bfe45da2a9c26f0aa625f4861800726a648a47eb81d5093a08ec12095bb04aa0b6c76a93a48aa7154c003897d27720a2c1378271170611d4aff86c9006e12b40ea935324523f5cadd8255080e1274362822f0476090416d93ab059e4e94396876f0c463b342ff8a231aa21c246ea4553800e25f49dc95ff13120a2c1378271170611d435986c9006e12b403284210c4a42fc2ff872f086a42f46e8896d12ca1d7496189e7118a4fdc2aa89430826394c8e88553059208bc51196bb0cf618bc73e878f2b412e0eb1682cf05921d6c12190c492fb0a0c003428b92fa0a2cb0f497d851625f45c18007051e4ee481b84750d92189435a8d18970725f41458007170634748ba873b1fba4b8268ec28b12fa218c364875d000e1cc44f184751a392e0e43186c90eba00dc31286b5170245d439d8d3e92fb001c7e6827103da101c1458863000e1b243ae8283059d251611782c88d83201c5c1463d867653c230bc3df05910a2e31e828b000e1b0430b94d508b6548c8d846c1a9aa53f4b2a463d8c7a090c7eb80068c7b0a2c4028863000e00dc31e86c1128a134c3a88e8112fa1ac47d4c6092d552516402856b006e12b4861860923b25aac4b5848d23b65b7c995915c8d83201401b84ad00ca10843598b810e622e0c30492cf13a604fc9fb90bd12aa410231ec28b04de42e44028037095a1744274904b00da52822a1c46b08c24532145c28b08b6001c2a1952329a9150e145845b000e12b421085432caa53548d884cd23324ee402984550d661cc40b982730c5a2514aa84543a9fa5352145c863000e150c121828b051e134c98e93350ea2518c74093b92bfe0b440bc81bb0036004c24b84a30d8210340df851710ba1c8c23987c30c7a4f14b5a861f0cfe1e2406684fd0a46) (ReplayFast.packedGroup 6 0x4dae8b485c922e14da60a38f48a14f076c4f180971e9d3066141938a972712acb0c41db8b46076a4aad40f28f9076e0088f1f20fe118402390932732004473881db20e11b1630d90a68b9b094ca97862b041500462d18010814f4f744bc4011812e00447a2406f8936164a008c5a300de17340089399012e3d6cb42966704863d62037c0112732173402181ed0062118425f8cff012e38dc7198f5b00de1accb42828303aa095491489551eb20d4c25086c70d8a0534121820b040e17ec30f82f1086a1e2c4b280a726ce009c7888051009e5732037ccff008600c42308e371c663d6cb42828303aa48a4a1c8f590d8e1b14121820b0bf6187c21a878b12ca13cc053806e8023025c71b80111e552e2e256949e92ab3d5402391648b9b168c2e64433983210ca2e6d3750b9a3d642338f011e3e03dc318843b0dee042423c8f531726190c3c287731e8a13f40b845cda6ea2e2c21d86f712aa4dac7a28cff1e8a11847808f1f1ea64da42e653b78686593a4aad3751e023c7c7aa8f4508c225529bad3b726ea59dcb0d897312ce025c2568ff528f6422a9b5c2430c3a1d5cb0e84b51f56082437787af24e20bf435c82cb068a4daa9dbd3751716118402393db039d4dd604b907e9b871344a0649a98eb226a25c5cb8b03b639c404b8e36971741c404b8f2a9353209c37649778096564a48cc16327d2155caa64705897e1414b51884312ee26a42d041db8b46004648c803d171600440ed84610096370c7ad8f1f293e3d549c08f590eae1c1414196132ac64dbc1a98021003a005c788813527c225948dc93752c2a057cafb8f568e0b012ca4f93811eb21d5c7aa8f1f08c200f425f81ed029a0a0cb09956306a6008400b93b702262e7c9f0896523824d9ca8787030e0a2fea9f0c435086617ec27386ed28ae03529dbd563003a0a0c02593811eb21d5c71993f11e21370e02584ad27024b3c9db809721221d5c14196132ac600746e18084a76f012c256938108c200f40f6963f006a237c90284350bf6025c84882832ac600748a48084a59f025c8494dc3859e0e8caed41db802224645c581da8cef11843018631046a19dcb0d41db809600f40e78dc31cda3c7c256938103b642426e1c03d012e4f847ac890901fa3d4a0edc757096a1184ab186bd2c4a00840ed86f10bf6186c40d84351b861e2c4b284f300df13948e085032c45004648c8b8b00de11840e792cf276e3fd478f908d00ca12b427781512c4e00449b780a120714ede23080971e023d544aad4f1276e2552967c46103da4b3c7fa8f1f211a09acb1352cf83da118401e80971e023d5407b814505ca13bc60c93b080df24645c5804b039e01bca918f1f095a4e049679676aa4700f404b8f0101ee1af448495590eae3d62037c4b5009600f40f695231fea3c7c256938100de59daa91c03d012e3c0407b890927c23d620e7d093012e3d6a037c75704d6558cb1281cf0bf601ba9f8c2cf059a02041e795e6a7c31d5c25a82832c261af416783cb059a1bc41239522971724645c58461008e168c7954b8b9232598c21d94d508e6011cb2e85a3087653548ec896f11b225948e08047007a12fc719804b2d0a03f4b51950f1eb2018c7ab822f09a2062c5c5826d03da0a0c7dc8087010a100c02893f0971718b48ec896d2586011c304803d09561acc9448b8127c21cb47af86ad0faa0a0c0878b8a9233246483f56a18846152c88796a2ad0f0b4402883fe9eeb12bc7ba4919812e2462b31c461008e598ab42d1e5271a586ab40c8052da554c6318872f08ce08d430086772a612426233804b046a2424883567d84da3ceab38c33b047159be4068582acc7168c78f565d8b463d4a9c5c55f2715173621d85cd12ab255478856558f5e0c0248cc5a31e891b6e48c86daac871344a7b563d82a24dc48ee948eaa6f04f401ac0352a6d57d620395f4ac5b0b946b8561989663d12885c49d0922442ab00caab03d22ae2ae1c0e50a2d27ce6e689f31b7d56b62f48dfc83eb09c413790a880df053c17281f500dd568685f845f216938868b9845f228d062e268818a9c3f388470f8328aac70a0c9e55551885a124c25086f12a361bbaaa6c905134a1692a9ac6032b5954b624685a4aa4755644138418a9e33c7c7808f5721fa3d52a4fc4a91ea9173678f8f011e9e3d5c7a985cd2ce134f669e8c8d0cbe3502a16c1372099505620985e303993f8e7f1813d02aa3faa21fc505087d5046af795750dd94f764f3870a92fb1d644be53a7a8ae033240fc81f2a99491e1d1812aa23717548b0506d8ef2491a6ebc4f3014e033a664ccc71bb6375c32f8cc8a09f413c09e815520d9413e827813f223527964f2812a8477090411d832883974ec44b591db11ee13bc99f80a12d7a057c0e580bc8157022c0558fc097b7210c6e64a05811a3fd2472d2d1044e0ca20b8c0fb09da2e32055d17f02e202ac04584ad006e3dc45028bdb0bf610d44b788e500de053c96781ec97b728147b887572c5207b4b178fba815745fc0b893a701161d5c256806b00da4f6c7258e491f22487413581ed259e101c7de82d3059e4ec4277828112d6463c8ed93dd0c2a186cab183b30ffa20742c0878b0aa2152c0558bdb25d23efa9eec7570dda53e43fe8fc70b0617447dd53db8eae090c30e96432c394e9e04581711ee14e2e1b0952ca65f))))) (q (q (q (ReplayFast.packedGroup 6 0x126424f80832432022c7bf4babae7606ec1e587c52e6a18122cdcbab0b3630e42cf8c468b3716742cd8c3c97572eb45d58599176d5d263f8922b10790a1e028828701015d1e977858f2e8b1fc423e56efadde3dcaba1d0d5295352a47a257418e6644b2b9fc05101015cf625784b31e91112622489c4a207440c13382691e755cee1a1810cae7320340a984ef186d5cde5f08beb0ade2f7ab9ac0c9018e4ddc28c878109c2486423e43998686041a149c3cb067e0b643e093ab0c0a07641498398ae4f4fb4af7567786860b641949113043e086cad2c0c92b49252e10f9726924f2524b3b4279877e0a9c13c83571296249ab68c02d09d65b42b99c6f92a1d5cc62568434ae5f1af4af081d50dde1bc4310861926e61fc498b878b0ace12920e5c4a903955cb63eb91e90f461baab95c0171d8d5ca69258722a3df0a148f755818a5a5602b93c21b004d5c963c886630f995c8e979849700e91fce3f98858ae43087414f542788da011a0e5c13b039541a62f188270b1d40ee24b94269f0f4664041804f0a2d3df67c3903b20d23df20fbc34b0dad07be35e8258800707dc00181eea92f525c9c691d8ae3f10a423b571d8b5a47e27d4c03d1f515c6e25e96a08eff1dc43bf8628ae330384b8ac5b10325381632d8ce299c35c547028ce10ca233a2702c66b0cbe3812b8bc663297f52fc3e657158ce2195c3318cdeae27193cb8757118d1a4a52b87c6fd14395c3650e91318dee4672370d6470dc244c2b85c701143b21243a289e993d62872497c6ff0e8a27a449789fb0c661dac3e657098cda59ce0f490beab3f12a4b3946e390361b8c416959eac135a8c855948ea987028409c80bca343028401d8137244e545226fc6bd2c110a7614e91a089bb137c26e812aa97f530c3a25487a97e4ac29d6c3412ae943c610e90f0a7530b641a08328a51b0f6c9d643f58d024ea21f8c89124e90c0e1fa830307e135861c8837f1ac135ae23285051ad544ce3ca928d219d34c61f68d2fa4da433a639c5972596521a635cc6b1a5e31b42cf8d3a98d734c4635859918e534c62cd859d1a61358e1b8838b0706358a6d4cdaf1b5244cc6d641238972048ab83c231046e42fab82c14b028640526d7c8411b5d4cee25a933aa8af0deca2b5681895e5a02008c19b002158f6258963cad7b12a4b5e56c189525b02b19d6312c65335e2548cd6a8c3177ca3056bb86965aea9ffc0a527fd396e3d08e5aacef0f0cb3b54f98eb253e2b81c01325cd571e36195c6a6db12a49b6537181da4dc2387c4c30e1d230e03488c2a68b00b49a2540589465012b80c8c511ad5a8e23296a2aa87444caa149f38a0a27caa31c97312ce5a5a484c02f121151862ac94608537134c14d946327495a8623296a0ad33108cb4c52db899e4b6ab7fc759104e58d499d52ed89a64bb2a12d33505365092091c6bd00ea129400b812304b55bf69b986f2a80f1acca0391bea5db4ecc3618299003a007c252808702464bb2b7dc1d526e55be60e281c9069204329b8c5ad2745477e40681ec839700ec0e5513d80da307289dc15123be4dc286fd0df227244f43a090dca1bf44ec86d873b21bd44ee39f873d22755bde0478f6eadeb4dec06656f382aa00d2b78c71507b6216ab77c08f201d432e130826921955bb6b72912aadd313b42748f02abd744cc6d48e19a26638626d7cdaf1b5244ccaf54daf90da21d44338dae9c33220470c5133910e21c489955eb90da21946d5513390fa385a878c3d92bd540c68c0913309de40c2806d0d721e213bc806431b86361e2428956e785820d1c4da56e584de09a484f56bfa2563cc41318f2884970b0c12547178106021c009822726b25afc9d245f58e2e08a42fa43658ad20d9299dc82726755b8eaf786eaadbf57b437545158d6612bc3998514adb305dc41f52a7896a4a9a2fbc2250bee191ab32c1d52cc95b361748159121624e2b5dc8af0d221f62b55c34b0f4a5a9645887daacdb21f4b364e5b866202dc17549ab8f7617b44d54cf799ee099413090a899ef4334135909e980b576c3934bff827e396a5fecc5b18ae21bc6204bd797ae33dc6028bfd06e22ffa602c38306ee3012b42d6852d4a368c43a8e00ad4b21cc4458db0ad0b221c442886d1b4d038e07080e301053c367a08efd02763c32a43d15f0b8e4552950d2cb22ad444e191948692c7156488992a112c559f604283d9010559de3f48356ac671334b19566f8f4e1f6ab33c3d107961feab31c2dd05b60952b30c2db2bc1593e24c8084ac4f014c2668454ac3700fc8ff961885bf0b6c16f8173024958663bb878905b20b7c27b80d4ac2b090c30e8208abef0b7416c8041040d552616e82df08525522af3c6b7096a5102ae6c2db05b2101c1d452dd85ba0b6c96e559390c222d2aa6c2db05b20af4575836f15fd548e1c28c9aa9e31e1c3bb82dd05b2010469f8623041d34fe0208d3e83a30b7416d81d09a7f090c69f4cfb8d921e1c3bb82d903ba0b9413686090c5233eaa48c2dd05b65242a4fc8332c2151f614784d30d6e1d3439254578f36562aa07c55f2c1d5036067834301a94fc625884ad22494fa625a918b105a1bb297ac053099a10a497a53e1acfa3ca297ad2f52a6659821b2c0a506ca04aa9eec14d2cdd4e2e14192a2a6eb11ac02346c1896609c436042bf857e4df22fac5f50c89) (ReplayFast.packedGroup 6 0x18fc42d88ff29ca16ec48a8c7318d60df457d4c23a8aa04ac0dd8c23031d301e1cb87af0f663644b9d82f703f2099cac480c9058a0b1c0388d8903eb301c6af8c8f03de07d26c9d0ff1e7605448084d91ab121ebc1cb82c504ce09646c7c49726b9357e606842f1b1507d689581f527c1323e02f8bb8872f56241a183970f5e357c6474d8b97be30241bf8c369abf338c2c7495392a607b2647c3970f66562464795410f521ebc3b781f904ce0b6467793d907fa06eca2a8d8b1b12357c6c6d61f2251362e8c786ae9b1307b48b1814120bd357e614916299df07049ec4c8f991e0e5a4f2c2272a190e5e1a1923b04ce57841a1923b27b20bf4209937b19de099c0dd945525f60ff406380c903f2357c41d89e5058236243028ee31cca38fc09f83969b13074c113820b2cd6188a4f2c34313ca48ea6afc34324764f6413381c12b1240ec9794cef84861ab4674cd4d059933263df87c11169313e0f68809100e44da614cc1d185215bc60f41f98c9a1f740fc4c2389364d5a32cc659184a2f0c52a865b11fe308a32cc65914c62f3447f8661189d19663398659149223fc5e54c079852301c1bf8bdc998f33bc6648cc70cba19d46744d458c821adc2658c910e4d31466288d451796195c5e64d458ce25302628cbcf18ae196c62842798de258d4a1a418f879e063a0fcc27904ce07e4a864ceb99d6197433a8bca99d72f0c32f8c2299c3164c2f54ccd89ca1fec3c54caf8dce188a648c7c107a21812647c34305ee043259ec0c72cd6569421486468c93113402c93010c9107e666681f904f2099c1a183cd058a353459e87b305fa031c97d8ceb044e181464786710cbe36346a28ce1189d323e64886571796323c6708cae99232f346588ce1192133ae6758d5f0cae2a749f64d5f95365c9a675c6710cbe2d94b934ccd83f233ac1628d4d199a2cf26a6c3cd0f8608a43024ccd84f24bec67582c5079a07e432682672b120d0c16c87b305fa031c6a68d5f044e18146718ccd1a8e324c32d8d48999b1f146668d890cb631446708d8e9b13315c6708d92999b2f3c6598ccd06fa01b479f4d5f9abe362432d8aa327d936265b793ec9abf2d9c9f64d4d8f860a348f54cef9992331c708866119dd33ae13c89e584ce54320c7c9e5031d339e1e783fd28aa04ca672cc27179e19846284ce38382043a0fcc27904ce07e2670c06d06fa38a20fcc2c103f2095266fc5fb1bc63382656cfb3210d24ee656893b1dea0504781493b827224ea656c14f1fc5326664c8bbf17a20dfc5dc4c998b762454635839506fa32d24decbc30cd6309a3b9ccdf1b9d02be17e8775015d15d6326847a84f30d0c91d87730ede55dc98495ef0c9a099c4de860507a20f342ba8e051a9a33ac13c8d8918920df40f6427999c6197c6568bc91932339467387e706fa0864384827899c7362c7078ce31896357c70687e706fa1c2410b827899d736440f64cdf99be194c336866919d5337e66f865d0cc2338a66fccdf0cea381a702c3430c9a093a6f8c6650cd238422bac3430c9a093c1a1923b0ee655dc98495ef0c9a15d46a6d1ef0c8915d669e857503d926f61a19541018e032498495ef04ce26f44a588ff167a0b1498c9541068657bc9848267137a0764ad245759a9a194433585749a9b35345f483811a1137ae6288655179d36466c8837f072a2efc3358c129b2336441be8bd10cd631726c8cd910caa32d24f2c9e5024930366268c0d06fe2f8a47fc22511fd26f601284a11bd60b0412e44778852193423b94ad164226f45914deb804a007c6f5822d058a2cf26f5c2290942009412e4de38cd6198c54e4ce195462dbc3338b5e967b33848cd8e091c0a381a133c3cb04ce55041a1923b0ede18143b881d908fa031c0648b3d082a06ec98a9219093e5694028920c99db0d0c16c842900aa569259ec3cb0686099c91d876f0ee211f459e9540975715dc2b98b2e967b18140ec827f27b206ec90c84a304ad23fe11595a48243076402881208aeb2f2c647839519d90e5e7718e3f1dd20e5c74c426784ce4f621cbc271101a2faa149c2931c4638ec0a68e2885270a4c74b81491ce90a4e0a581551cd1099e0e081bb2e76032406383970aea2eac14982670b364bec7ab457587965adc7cf93770c09099e1cb9589038206ecb9d974705ee031c0648343079607545d5829311fe1814836847d24324c5424d849f092a128c71d8e3d1c7256942e28575233248a471483cb18d60e5459e93471c4e0a7c13394b70e96390259ec413050a391441c8e431086380a2bac5c50f86016471792ed0a0a12f47218df11bd62cf46f187030aea5a8247fc3972b1207040dd973b2e8e0d0c0ea82d9064a3b8423e92fb11fe122413f8e4d1de73cdc0498ef29c9b39340a081ec9c9b3c2c0498eec872f56240e081bb2e765d1c06380c90686075403581ed1efe39349bb8f9f072e2454770cee124313e7e3fc8f9f258a11f21cbd73b2b1207040dd97471efe0e5c8b04f9f8ff2552a1cbc4b103da0d4c1ef82e11f3e00ac1cb4f9f868656240e081bb2e765d1c0f68f7f1c9a0c940ea82d904ca3b8490c847d11fe122413f808b1f3d3b8624f84a32b4a089c9144e4d87960d4c1ef82e10c0a41b4b5b8ee108fa00ac2588155072e09940458e8d26aa39327bfc1c10376165c5d582930b3601b46354c3dab4a)) (q (ReplayFast.packedGroup 6 0x2ee47488c5c942b099c4948bff03da39941538a14977314c44378c20942b3034ac4826717fe035c648892903da362c3ce8e6517520f3c1da8ba517723a3450a8be11c120abc5f34a1597d62fb4432859d0a6228525dcd30903ba0d0cac48beb17be2fb45ea879905562ee4128868d0d3e2f945f386fd04321b3c9df4c0d981a07b2748d50d261130365ff892904ce0d0c606950d2bdd3a366098c5d06fe2fa2732cbef17f20dfc5ea4e398f261e6462e4a1597d62fb45f4956b142a1f2a0fcc1f9096e47fc71c4e458676512a3f6c6712b0d07e60fc8929068655d43d7920b107a1fb491441f997fe2ea41e783211252324406b82672b12391420d81c11cca4dec6f18e6903f231742988c4483f34dec74681f903d93a36298856f1766317c71f88690b3a3f54aff91869ccb56247328e699b1607b2732c41b038239949bd8e6918ba31845fc8c451cc621bc03e91852bfe3f3a734d37b1cd2311c5f98c4300fa21948778fcf20620abcb5a94130ec63102734c56f230221ec4348c5e9ccb2edc5da8bad10d215bc8c04e63988a2ed42ce8c609c9b302c0fc8c449c8b0d0c16c8ba906424b4c0874ceb9c7a26f2672cceb19c938fe5d9807d17ed38f671e866d273538f66258675179138e690495409bcb2ea41e782672d923792717d0e91f8202548484e118abe162a704c1c12d2930863e58a152ac926f64de8c209bd3310c61f866b178d3796494826717520f3ca2a92d92a812ffe1a18ce317fd01be248806e999b33342b885731bd133366f285771be50bde17b80c701920b64ad2966b093e1284aa98ccc9c0f381c7794bff97520f3c494826717fe4edcaa08e09008201cc24a81291c1f38340f690250272416a706c1ed02a605047f44e0987fe0494094802109460972703ce07011e07b40a7900e9c0f3dcc0a78fa697ff2ea41e7892901ae099c1a1945517fe36247038e0903da411c09e8f369c1302647aa4e07a42212440438e05a1ca373e0498fbc9b1336249088491010e07b40a0904501263dea6c4c1ed02aa357e0a08f1099cf07b40aa81411e15333e667857719b530ee298887b230130b624884950b79245648a81ec97ff56248da808717fb47fc9064ba99252324406b82672b120d0c20a8605038206ec3b7923b05fa0324a2a81d52e4609744f2903b17fd24a606b82672b120d0c1e684150c0a07040dd876f05fa0324494801d079a18143b782fd28aa48ec648972313ca2ffc2c7903b26e52796b5b87c50b3624b671e80991d1924a61a180d7079a1054302876f05fa099c0dd9455019248ec0e096b70f8a3244ac497231b1233a45ff859b1b9e3b6a48fc3cd044e1812057c343018e02ba182cc73254109de0dd818e83f30dfc5f041f598ba2fac5fc81e7191d035e06b834303ea5cec91d876f021e11cc1fe8ced03b2181206bc1ed2b12099c06b8bfd1abe4dec6778de32b1e2ea44f28bb30782310c0d481dd03f20a841a18c2d058a0b1c5f48bf7179e0dfc03e821518ba09dc494892d123e120c11c8305021e05bc1fe85970b3a510c62f4c2d97fa357c9bd8ba913ca035c6778c430a3630ec3e2958904ce0d0cb9d82f71b9e339a5d4cbfd2b12099c06b8d5f26f633bc6f1958f06865cec17b8dcf03ba07e461a8ba9185e0f042928c2d0f8a38141338ce7aa1a031c06483cd19cd381615082c5058e2fc45e2821500fa59c4a51827693cb035c5fe8cef0a3e14c461c87c50686562406b973b05ee2ff46e780c70192099c08783fd0c0a074c4f280269bc7302460985311815357e1a18d5e9b9f2964aa98a5b0a3e146c53296a514b936260ea95a497fb2ff40ee973b018e032406b81f90542099cac483431b1207f41008dcf004e338c087840f07fa543406380c9058a089c6738c910f8a5adc2cd8eda9b9f292452c8dcf0f26353431e821714c1373e5268a49180e29625fed73b05ee0d0c5fe8d5f0fb52ff6b9d80c701ae07d40fc8267068629949ec81c107fa06ec2098c4317663624b9389e51922181462f96b70b3a2ff26c4c2d903f25cec9ec83fd1b12032496a4d8984863b7411d4bfda3064614349887317f9339e1a186052cee4bfc16640d781ae11ec0fa43ffa76e24ea06bc0d71b12099c1ff81f50d261d6cac78d9119ce0b14ac48cef207609626c8d455024a4cc4aa04d89a5f601c4064954099cf0d0c13380d70eb6563c67382c502660ff430281d904a9339e3b7923b05fa4beca2a8bff9b22339c5ff8e9699cf055409e8e6281af0ffc0fa82670686035c3d995ef0d2e187417e8ce706421de43e08cef1b1220f445a958f29ce515497d8d911b9e001c8274dcf9d2205547554d91864a0c8471d8e1f028238a26c4c34307fe035caf787b319ce33bc3bc861d2b12163c41b8d5f8826043a674c493093e1632673c34307fe035c3d982fd2bde07f40fa82cd079a33b423943ff84ce56241a182d904864eb4aa0923b19c603243b7858f00e2339c8c740d786860b64a0e8ce90d4e1ea498480d726f6074c1ff493b9276357c7f181512859357e49d8f0c991f085431e4c07842a59c419d879324c916ee79181db1e390e5e90e80911e3d07d61a181f504ce0e5c162950d247507d60f683970ede1ebc3d487b31b225cec06480712b120bdc06387710eea0b1c162826706860b640fa8ce70c0a308c0998c07038206ec20987510d56) (q (ReplayFast.packedGroup 6 0xd0c06b8059063a105c4318415037607040cd8267045632ac631853121ca0d6465b889f19620ad464243598fc616741e489ae845715dc1a180d700b20c7420a81c104ce08ac87282b11a0908ae06b834300b20c7420b8415033615dc43181fd8a62175c7224129815e111c094416d87820d62094c2d702ce02bc1a180d700b20c7420b8863082a06ec0e0819b042604a46ff8cdb16aa31f43db879306760f0408a973b0192031c47f8df50cbe561c4fb89ff1382243449e892101be37bc0fe923b03ba4ddcb3895c30126165c0b641fd8eea1ecc4e28df3087618d2094c1670686035c02c831d082a0704ac4858f015e06ec133812906fa07f4aa082fd03a61ecc1058d9100820ffa0fec57128aa413488c81150a623202094c34301ae016418e8415037631c40578167022a099c06b834300b20c7420a81bb038256242c785710252515482d412984ce035c1a18059063a10540dd81c12b12163c7078571024a04a400a801b0936125404180731c0d059e05782672b12059c6c181ed06fa34b20b3c34301ae016418e8415038256242c780af04ce059c2238d7882cf02bc1a180d700b20c7420b8863082a06ec13395890ae6059c63d8d81078204541c087e7256241344a8945514260bf43c681f882cf02bc2b9834301ae016418e841710c610540dd82672b121e3c0b381fd0cd6197c1158447870207b2115d58906862bdc6bd8d7d0f6623fc17e41fd8f1e15cc43181bb2b0e27dc4fc92ad134607e463a81fd113e36142ce83c92ad507f643185730f1e561c4fc89a303f208ac6bf41f98702562a0b3cc6519520f0408a83810fce521cac540af84ce56240fe87fd1cd20d0c06b8059063a10540e0958903fa1ff42c781f9015e105c43181bb0336084c19282671c72059c44f85750ade111c2b785310f96175e50089b30bb515d63fe8e4d03d9111e62b8bcf04570aec87242239362175a0b3c7fd1c72218cac48167174e305c6058de318260f245ea41678ffa38e40cd82d70fce059c5d68c43188e2f1c1e087b70676561c4fb8949255a24f44f4884a82cf1f9c3fe81671766317cab08a1913463a348d741678ade1f9c3fe8e392b12163c16c87b70a621f2c4fc8a011406268c4d991af0bae0dfc2cb859b17a60cec1118bb72a3246440b387750f0a138c9e39066844716745d241fd83f202bc1a180d700b20c7420a81bb0382105c133958903fa088c60a8c3718b238e444f8b988447225c4558c3318ae30445d88c4118b61e4c2ce8bb883fb07e4057834301ae016418e84150376070420b832504ce56240fe82232aea49c444b81d30192031c9bb8a15044a569448f8bf117de2fcc5fb822b17f508965288a5914d229741158a648447084cac48a6717f230dc62e8bd1188a089c1118e392b4a14c415d954103ba18f20fec343063a10540dd81c1082e5624139973f03fa08945da8c3718ba2f44622807d0a620aac7cd4225844a06ec0e0831d064a49c444b88ff19da294452c8a6914ba299450a822b8f262ee20fec343063a09cc396841710c6084c0fe88970e4608ac15790ec84571c0437f8c5483fb31745e88c5306760aac49741f98686035c02c831d082e0c9413395890f524c2495d88a705fa074c06482f700a201c490640af8c9a1f740fe834301ae016418e84150376070420b9589015e3534b9f81f924e222ac2ba41f99bd2163c22381f917762f445d18bc50ade14c403e8fc883fb19341a180d700b20c7420b832504ce56243d995ef03fa081417e80c70fba4ddc2ba889f11560bdc115847919c915d632687dd0cb23144b8f88fe80b31d0c32687dd0e86035c6108058889b297c013444b94aa009a02ccb3d0e8619345ff8ba9079e0c8449480d72b120b642ba8e090b1e016471e8de9137a02bc3248081088e07e45dd8bd117462f1443d856f00fa06a47ea92d31f1107e63358c4d17ea2ebc618856f00fa07e2223cc3518ba2fdc71f8bcf0ade07e61558f9c815f02bc6f58c4a815f02bc5e48651179502be32f866b189101666f281f9167a562406b85751c12163c3a1864d015e2ffc5d483cf064224a46488267068617bc2268d45088e021c02c844b03da3a3464c865f181e314c1bf8be4888f111c23a4d4586861ecc17e95ef03fa562417b4c6189325512226d24d08521134b9345ef81ae1d0c32681f917fe2ea41e7892919ca4934951920c8aeb1d0c5ff8929068615d43d985ef2bdd15d63a194a70aea1d0a59ec0d70e862cf4610c64d24252cf64948ba917fe1d0c3d783432aea49c461085ef294e3144064864d079e19240ea8b3c8bdf19341008c51249a17bc3228d4524a9308606b87430c9a2ffc4558c210dce1d9a610c64d0686094471e847b13793036380946697db3c7c04c90768e87035c3a181f917520f3c4948267068655d49068087093a4b625eac59d17a92f9e617887b18692f663c8879d18692f563e58bb913ee3054956956a97a72f4c2ce8ba29733318461b8e63188a2ee462e4a158b2e570c2cd49e982ce0d6a3a1c1f917fe2ea41e789291922035c1338c0d0bf607b47328a1517aa0704704841b0dda218c3a18beb18b21b444f447438e861b544f4d50d17311d0e5f68be70e0241e436789e90e852f56ac48d8b0f3a163c7268bd50ade30845d28bed17b216745dc8e9117d1308636a81ef21ed2f5660a8c611cc6) (ReplayFast.packedGroup 6 0x8ae0a381351de9089615882a706b208941e6821d0c0908962eb8bf883a7074c090805907420e9c1a181c1080e06ec1fc822505f602bc36a83f70456098c15882a706b208f47168f290c0a0874a86423d87f20b642ff823d1c3a3c141088ef8847b0fe41d384ef186e356409d821d0c0a387cb658e2484573cc477d860909de3c9461b96cb02763c2a112c059080e04840fe816707420d0c16c822507ee3cdc71d85072a1a1224779422580b2102c0dd84070382048411581fd07420e9c11e8f491ece4dec7b096e929e6344c1128d26847b01c403b80130922020c70241d3824207f40b38059074e0e640e0840703760fe411e82fb1eca43dc77280770c0a12440e98dce847b0fe420383a1074e08f41fbc07100ee005ca9e423d9c823d947a68f071e72181427782b1054e0d6410e85d717e107e621e90d2825304a480d8143210104a60a581511fe504866778059074e048417d823d04560e840948d191a86349c6838d411a662f8c43d87990a6a06c40fc85db13662842094c059074e048417d823d04560e841b6834305b204a468b8bdd1a02344c6908d1f0fce1e7443d85311022283c50489fb12921f2c722816d0ca232246338d1b079e469a094c059074e048417d823d074204a4112842f03fa4492112c2fb1a4a34b46818d2b0a7621ec3cb86f513f62f7c50781f883ff48340fac1bb010504a632686650ca619a43368d491a8e324c11082c72425048611e822b02ce01641d083a706860b6409080af00da30a4094859b085e07fc1fb81f519d6194c16391a71be107d6150806d185202bc89586d50da2311462e8c590a7607d20ffc06d0b3610bc11281fe83eb2f6416382c503ea0d622cdcc2f186e302461a853b17ce19a440791b30de9089689582691d0a4bcca86859b25a907fe0ff806d044a10bcb7290b2844b30bc61b8c350a761b5486341ff80da098413790dd085e30bc61a853b21e904a603580c9025207740224129819201641d38121045608f41d08343044a005c009806d185201ac16c812905fe095412d876f079a3534244849d0c0a1154ba195a1043a1aaa094cc2903fe017c1ac4121868604a40fe816700b21924130826f1dca43dc20383f7213a1814046827f02423f4a324c06b03fa059c02c83a106860b64324857501323a2c32c92f32a1a166e36183cd043a122414f45758a0e42921fdc06b012e2fb213bc09921c908f63d48059068615d43ed422b80b20e841a1859b0f7e1ea43ed840b07f6042c11e8605018e089a083c059080e0d0c08380c707ee0e8416c8397045638dc302422b864a308c143827703261344115464980b2101c1a1810705e601c40fe9073012e3cb22f7c4c908e9175e2eb8d5b0ae235622ebc5770ae6355a11ec3430479166e0fe8059074e0d0c2eb859b19c6043c17d840721c9166e2eb859b0c9217ba32cd0f704de4b54852464983fa07042f545ef868617bc08746359cce38940468e46815f333405745ef86860ffc094807087ff01641fc81bb080e0e841a1810d0192031c1138c910c0a27940368e26844f0ffc0ec822704a9175e2cd81fd02ce01641d083a706860a849ec81c10376043406480c705e6515403885d70a0e0ad415382b106b23f64124821d15a6252a2ebc2fb0bde175c6368c6918e230ec63745ef9a1634146818c3b1a110beeb9b85ef05f634e22f7c5770ae634922ebc5d7022a2f7c5f48be118762faa2ebc0991e250d662eb83590ae615bc5e245d799a6336c2b88bd08a0f432c283459b80b20d0c2bac40b021d141e7b282631e590ffe0ec953b04b50d666678bc685f715c469642f781363a2204ac0951ddd099e8428143203907f66778059074e502c2c7416783fa324402c83a727b2070420381bb07f24f3c0b386050f8a24b42cd8c6b00da38da11ec0c9021507f602c834303fa101c087422b864a4d5a112c407021507f602c83a7043657c41d08343279e043406480c7044a09dc02881fc844b57c40e9920c83fb0c7419281fc843f426c7b1813120d5086e24984a10de507f6968808483a701440414167abe230b4b0185bc8253032408640d7838222cc20e40af989a30c42b78c3e80b30d0c13380d700b20c7420a81c1037602bc094810d2b12163c10e973f0436087c1a180b10192031ca2a816703a63624013849323fa3bcc61e813d03d9074e4a5955314b2291c5338a5d14ca296c71c856f0a62037c2834167a61208f43ee412980b202bc110821b043a0d0c06b831d082a06ec0e08417064a099cac4957524e2225c45388ab05f607fc0638071025233b44a58a1508ee0892094c31d082a06ec0e0945503fa0bda057c34301ae016418e84150376070419282672b1202bc094957524e2074c06480c704560bdc97391fd02ce124c97f42f7a8aa339c8728ce9241a0144013422b863a10540dd9455063a0c940fe822725a21264249808323fa48320fed73f1b122ff46e74129815e0d0c06b8059063a10540dd81c104ce56242c781290f524c2495d82fd28aa07f4115973f1b12373a115c1d3064a089c17b41fd8686035c02c831d082a074c0e095890b1e06ec192826705ee247c0b3d4551b124392094c34301ae016418e8415038256242c780af082e218c0cd826702ce04a41158d871b2a32d42b881fc845702bc06b82670aee08ac65990e505623422115c0af0aee)))) (q (q (ReplayFast.packedGroup 6 0x6c0404a898a96130c2474a8789de10842bd89971336250c90286b1273e4db252ac0a12da1285688591d494234dcc3784a059136216a4f4c7e702d927961a3821d049126f61fd8f329363128c9ef93f2935f354cab68dde93475a8c8559382930f152c9c1838d0af12546255880d2d2e13a4a50494b89da03ec01793b5086625ac4b781e511ee236405e800500c524be0259380925b00dc09f8551291124a60338f80923f010cb3244f18a4203742f485e5033615ac2784901879622b41d184188b131624ad148ff86961f62458c34b116259ba425c3d110a90f661ec966890231e6c1c382e6901f1e9cad747a99cb6493ca2441b7836e0ef443b810110964ab447e4787912e0e9c20b43458f52556a17fc7a9068a0bfa3c2c7910a821f42077c0ef1bd91e0e2428cd10f4622ea3bec9b9126d1dbe3f992750de10eae2e583aa8e870f9c75046dd88c202aa1ffc58709ed0f9e1f383fe8ccb1184a8745c98d66131c4c343e787ce07b433286dd0b911c1612182088dbb0f9c0f686651cda09542d180911c911996ae6825487cf1b241f386651cfe586c67d8e588ccb53c412a43e787ce1726b1d8e3287ff524476743e787ce09521d5c4650e090d660b9931c85f70a0cb3142dd9b5e57ac6d941fd837e020a0b0c16103fa0956a4882fb1d0507f6a48825502c207f47678263299e02ec73c4255a922026412a816105ba0b641d5869506b2083a1d5c16105ba0b641038359808238ac17dc0bb299d09560b08319061a09443c3877705b2188c1044161a9220bec0fe8ecf04aa0d647658e7f0c0209b40f685a32a8e57347248e5f1cda4c149ca81611d423b0c66b8e5886b30bec767835903f9095676782fb03fa09541acce7f04de38ca12ac75b1d9e0bec0fe87830eee0b7416d82d91cfe09b40f68255058a0eac982883485f70b7416c82fb0eae34fc1218ecf040e082400986930cfa0b7416d8e331d42011c230825b06b23ae217dd4910f0e1ddc16e82db05b2188c2e4820884f3014c266968c83fb09e40fe83ff05ba558c767429789a2177c0bf92f883fb199413c81fd0eb60bec36e8eb91d42118476b8e7f052e544a36ec27913c60ffa339c4cd00a653a434384588ccb09e40fe8d3f05f60ffc33283e79d42001c71941fd8d9207f43ae83e71d4119968538e6c8c0b1954b3943ff87fe49122e4c2c304a90ffe17d82790e5a1e1c3bb82dd05b60ffc3ab8d3f1d423b3c73f81e3052e1acc304928904aa0b0c02f8c8c87ff3a840fe877d04f21e1c3bb8319061a0f9c3ec83ff03ba078c1278ecb0c0634f21ffc3e703fa1d749058e7e87cf0bec13c87591d965bac76742fb83fa3b4a13cce8705f609e418c830d0492043c90580bb1d410d6624e845484f33a1c13c82311cfe57dc06442fb8126392213cce8704f2218c0fe872d05b60b6476994911d9e1d84359864d06b20f7c17d83e703360ffc0f694cb075a3b0c44988a3095e1b744e985c9065a181465b8cb31a5e514a302c32d076e0fbc4af895b13f64ab48678a9f154233cc9fb95648b930b6c16c8a871512326c6508ca527ee0ce4a2992af2ac90ffe16d82d907fe0dcca9143ff85b60b645de836f177d0f9e75f83591cda0f840f683e707be07f4a4887610c9a09e443182db05b20eb441588a911463b0c2e98c9f19b22f1c0a3913285f70d641ef82db05b21ff417d83ad03d90d660fe94910ec209e416d82d906b207b41ff87fd0b9222bc1d645c98c9a0ffc0f688630eee1e2416d82d90b9232746538cbd0fce0ccc867913313ee27e405889a328ae15ac4938cbf113a32ec8d784fb1971172643182d90816227c4598e6d19060b6c64990cf13ee27e495689a3190a515c64b8c8b0b920f0cab543ff990e22ac64a435984f20d6416d82d917820b6c16c88ab196a328c1bc8bd086b30b6c16c835919360e045de435986f60e4c5df42fb85b60b641ba8387193509e60fe94910ec5089e32e8b5e83fb089c3a981fc844f09e4113809301324b7470d4227844e09e415093cf0ecd09e60e88e86844f1d440fece8701264b74724410f9d0e032604c8e32818f16d41ee80ed10ba1e0428c40af8e4a216a02cc343021e02bc1a1805925f601c4064924080b3016420380af0f660e9c1a182d92816043406480c705e607f4124824d064a252c34a827883fb502c02c81bb080e07f467783a706b209dc17d806d044e1f044f2422780b20fe41a1810d018e03241d0822686b301641d38cef281607f41ac8f54844f089c302435985f60d6415883fe8243048471b46598cb22f3c613867318ad196632c8bc30cde2f3232cc6750ce23092324cf01140a3dc22edc7fb262d078e0f186288baf1d9430e87628b37124c37886288a0f363caac4491879a0b1420e43f7867614d433a87d0873304d409f8e2284f3554c13c439787a2217217bc28b072d09e6216849304f218a2153c3d11136107211ec6b7180904a60948f1b26d23bfa115c90104563c4c781812f1e4108963fa91ce83a73c3c7a4813b1dfd059e05d920c815f502c057412185ee39c2083d4ad0dc102be0e980c90242059c03880af1e8a0e5c08380ba815f074c064805900e208f4179812102ce0e9c0e0840705f602bc1ff920d054e089405d86d51e990a9e7208e250c1238b211ec1d3019204840fe80711ea9074e1a181d3021508ae115925b1ded) (q (ReplayFast.packedGroup 6 0x22c04b8fc1283642422adc6e50dd21b9c4f094b90dca1ba462689e10fde547a227c08b1f7d0fc6254948d26d9089645388fe840b00a411282050086187437286e90dce13e4227972d2ae61e0c41483f103da15842ad91252246159e27590168ab75b6c2ad45619a2635a41c18d968ab745540b89024889f010c01482030c3a1b9c22744bb8f86006430c861d0dca1ba439484a528d21584a8f444f89f20fc425d855b22aa408c277844f1981156e428844f09d213962769024897713e48929123202e2144275844f9b7219c46dd43f1ac3e065e237912280531b9c101856709760fc40148833008619640cb81ed029e022c7b841978dce080c2b384bb07e2331c3e186190f560104374861d0e36156c3728019094a1ca422786e70406159c25d83f1198e1f0c0cb80430082186430e86e50dd21eac38d855b0b0a278427245858c8e444c2918f5289cb51bc91543f1805218740208fc101163d6214ec29d07e234ec4368d36897700a410180410c3a1eac373882711fe1c62227c44f28da145a0cbc0190dca16244198017002a065c2d7883f26e5065e41980170dca4dcc2c280290406010400a86e7024e065c0df8718832f1b942c2922902560f4c09385870976065c07684e48977161440d86e5281e04ac093951f24520f4c19381968053209c30e91e90ace206c4198043040601043d586e70976134c26884cd2a5e1c6c66380292442161c8ac8f59228a45ac8bb95c10a0a172c61c44bb904e18748f485670406010400c86190dca1ba43d586e7094a1c6c2ad87c3198e3b32014c61d020e126c25d8041005200542fd8b911d9a547c27285030bde3d444aa8f4a8bdf041c894973112ca47048a2962322e9159e30e847a87e321cc4428d4e853b35246a5886f1a690896a4883f10fd61f0410282030082006400986190c3a1b9437487ab0dce547c112871d0bde159c427885510960a72427c829112e2e7c322cbd703d917be4f08474844b1f0411285ef09490fc632283f10e3b4a3491543f180821c6c37486450fd61f0410282030c32187437287ab0dce547c62883f08c8b1fac02086190dca1ba43d5864510ae213c625871b9c663a8404c83e68c8b080c02080130dce191491683d107b6578c62a4645912e20a437487c104060104373864505b65cbc268871985a64832322c61d0f5644521f8c7eb0f82010c020801503ba1c641f89275286e21849d588631052209c44b93c70c8a24ec6638c5c8e33010c020801903ba315c4318829104e225c44887190e3a1c6cba484a50ace24ec6138bd718021964a6c471983ba331c62c87190ace2e7c49d8c5d984e2f5ca6c8c0098b30b2c39284d32419315e3f5801318960e5c14ec3dd07b60a7462ac2cb2419314e18e8647250131460838c4d8026132c22984e127a5312ea2180190f82216c112943e90a3332c66085311985191618e88510c8911260728448989304ac010825c953f0a0c54f4bd9869a2f6261fc7eb0f46224441b467f8cfe1f7261ec3c7055e5c2a61dc3332e4930de05b8bf4986b0d1c16392b298670e9c455833f058a26d2618c8a328e530a67f8897f1dee054c790483d8fe220f2612cad710fa2b525f2c893245925fe4bf970517ca3d024bfcff11e3110c6218897e9847039407085c082eb1e4c0ba4c21879a0b0420e4c098f360794173942f181127be19880b30f360e4c4f749e5858227923bec2e70efa465260bc52101ba512260ac1af0605304e4f58746982319343b3479f8f3e0b9a607c33907e649b4b924c0ba5161bb2604c2a32afd30163d296ba82b355bc0ac890b129d2ffe02a845897f71ef418589910a152fe67f581371e25056e0ac813702b505ae08a816a97ef49cc0444bf5866255f25f9c5771fd52fc605c80b514551f3e5248a4f03d2297a097d291026e3c6c0978f0e8447088c3e74633ad0618ca5f7c0db2a312fae081805897d31a4c2384be78e4208a43934be5828e053477e40278bee191c21680268ed701a425584212d9d184e02580fb00c5183e307876b0c252f8e38490f897c311ac0554bdd90522f525ecc21d07b1141e41995591362141a0e3c17f038d2f56179912097a737e46fd887d1b412f4699d875517a122e643088b897a31b14a0c4143846654d2053c631014e25da09bc143026e41625e7c46122fd050e045814288a31f143e1845082872f3c0a181372072053c05880990e863e3c8228bd120be39849e2906303da2f4c20380fb0066012c2328bd512f62364031822f1f712f5623296a32c4659ec82e4bd1826e02c47c78099208a2f445e9c9e320ad2f4609b8bd320c625dc4b9896717a241425e9c64d087611e42378099026e41140588f8f028640e498e901323f24174282806d1a292f46256947a979f054409b905a979b1d34a224bcb86260c3c0cb4bc981720ba25e3c0e107ba469a5e1c6e50dd212925e0c4a1004a2efe1e583cd04b92eee2508493103a1bc25dcc4a109261bba5dbd21d176b124c00c8074976759fc3e64bb1903a086a5d7c33322652eb60128019041d2ea63d684f6905f20544109316903b20744179316974f152c4028e92974b076414893ca85fb1ebc17e4ba38142154427793b112ca25ac8dc88f723b64d925ccd46925e116ce2d99504967b086438489f082d70f04958816b0907120c4a74aa1879e065a54fd65702e6) (ReplayFast.packedGroup 6 0x28f69288ae90f361e0c00c842b004610a41968883070e2d3c242959d147a034c599929b016e24e480488c907d2305c5a18c7b8b561442638cb670cc62d6a42bc18f0f0631c442b4c53894210b424c842918a5215e3c1864d190e31740c7842d08522d9494a8647153a0c64188831d18f6337c42b8b13083a105c40e8c4d0382320602d8a3e98bb1e0c0c78c5d18e31d0486a4c5d8f06193462e8c87194a329c5b787c918e23a9c6404c8789421264a5b8c86990355442498499103a5cba428c85119022dba653c64d18f6329c1a58b130cb62a3a652cc5d0c9a1284249972d194932a632786551539329662e88570ca2193c5b7485787be063c3c18ca510ad329e1a78c7a90af19342158b6f12fe2d7c3a08aad1d063a1442b4ca587be19343c1842b0f8e221c3e4887112fe2d745b987c10fd65544753951e99471f04650c7eb262d327e58a8651161d322e56f8811865a2042329cb610ca62ca2113cc8b044e2c82645c653191532761c190a88cc3197c3308b26993711d46374c9180ea322667b8f3b1e62097c7944c5d831e317425080250032095c14c92c92e8531be5938b2910ca2caa62ec64d031e1d92612c24d04a20c54a8f4bd7984a2b1a0c7c0251912063c16193ca831f326c6448c910dce10a45eb842d18ba190c0c787831932327c6358c6f22020dfc64e8ca1155e21f45604ca1885a10ac6518b03162e0e0c4388aef19422de2651c42d08560e441c5886515ba2bcc58c8ca18f6648f264ecca1157d31be6378c9d0cbe3282635cc6b154932865ba838b1629327e01282c52795327621490fb0c62441264dcc8919221b9c2148bd7085a3174321802519364f2a64cc42d004a006464c4c9b8f0610b4012801905860b146348c99a8ea325e3d28626992332242148bd7085a317432184a1004a44a46488b5b04ae0b0c54d866d192b11c45914c9197ae322425080250852095c1618c911532324e33084711641324621486530caa32362388a90991719445934c8985421d0c249878317ae3174aa88c87031e1264b974c87885210b43218e9d1d623adc318873516c93216945820699072d9c4368b6a9903197c54e4c7d892610b421595fd0c4e462a63dc4a109264a1c3ec87a50dd531d618687770fb131762148bd7031e0a843a1849909421d34a5b8c7518f631742b04c7b89264e8263ac74d18e3128424986f098cf022c7a24c6588e22c9262ec4a1092610b424c8f090fd649a20c7cbd70f06128424c8c5d1d62063c75b874d296d063e2148e9d0f821efc19387c3093e1264011863116ce2dac432887110862da45888ead080e0e8c97281db031d31765eb84a1004a3174632949518cd31a66348b6898cf10a408384a1092631740b0881d0de610b431387a50f6610a43a6864308e2319a637cabf1576197c5414c6795622a445938adf1646197c0f290be98cb12842498bd718ba058440e86f30e9a009400c8c6528ea319a636c429020d319e214842d0c86319a635ca8f10fa2a8a634cb6710fa2c42633c42908ea041c5488b271646197c8944c658f0610a494582c708ea041c631cb07164e21f45944c5d85421d0c5dd4c598746309a5ebcea517ad315e250849308561bbc61487eb251d3156250849f0696599c20c497f92fe2dc45b7887d162531366268b5316aa21e45a84bd78eae12842498bd70de131465338a6310f22992626cc4d16e222145ba4c4d90fe21ec5b74c4b963e2ca443f8b2497af0a843a18bd698732ab45b9887116dd30a65618abd10da2afa5ebcbd7184f1284012825a955b2ab443a888716ed30064368ad897af1d5c249842b0fe22e8e947962497232e4443a888116f12e465b9886b16e12ab658c886d162927860308a4292ff25fc58b8879162925fe443888116e925564438b5290af55443f5951e90ab124c216842b103e56f22e0c49f0932554c2e048518cae196c551484f8442192a425c7af04191e0e5da87831ebe025c84b483f96ba2a643388b5e86ff0dfc1b8837515810dfe557837f162d1fbe3f78aad07222c0a3f7c37706f62b023c1c783225d1f2e3da84fc8f07457c5da8f5f0852452c215801f08ba1e0c326847101161f2c7e347838852452c22e8bb51ebe1e0c877842b003e02ac23987cba8365a4c8b847838926006404c80731ebd1ca63c987ca8dd304e4374471d965e1b9459b46e9895200ec5d146e5885610a429f8525146a5394596465994a62bcc1c08b168bdf12245fb45a986264aa22c4cf111e0204ec7aa45858c3a3d62014c61d08f600a22adc08b1ed912ee254854b0b8e542a1f8c1372532406a102c4a92a1500a601480430406010400c80130c32187437286e90dce08141f8855b0b1212ec1868319250e331c394924d094a16a422944bb8dce01041018043005208141f8855b0b12187437286e9097616122c4c8290bc222942f7455b8dce080c1f88205008216244528cc70e36156a2f7c6590b5f30a44bf8149029a05147814589840a00a42f2455b8406010400986190c3a1b9c2ad82cd241a4ee404284d30c851616b968cc68ac32f9c92687208ab7186430e946f0452156c92643f1840a010c020861d0ffa17ec1f88f590b8612c4814912902a213bca50936c87e300a430e9162840b00a40218041002618743fe85fb040a15847ac9163205244a48b5815109de152c1f845619eb2))) (q (ReplayFast.packedGroup 6 0x44d41b2885509ea4c5a0c7ccb5031e29ac5da94a8831f092c6488c0505460584487818f0f0610b42158c270796086c30d923d19da07f420e831506c64a3a676cced19de2d644328b5499df21bc43d8b7899db2dd45bb886916a507f600f849903f9334e25080250c1f0e8412d424b921e063c250802504960cfc42b460b853e095a125ccd30c36092c117860b031e32446028a6b0f06128421680250856096c91e860f215e097c5608abf10ca2b0a669c21b19230a8c487824b045e1b9c6699577177242ba602c2a302c2128401287bf180a2074668825a980b0a8c4878c0504350a8e250849305461bc262bc0cd025e3142151c24b045e063c3c184930032334c67782a3062a0c3440e8c9118ad0a8e487957714d6092c0c782bb157a2bac15181e515a639e473d8cec99df092c1178cd314d60aec487834b0f7e55dc535824b031e2af457582a303ca2b4c73c8ced903a26d2675c86d16bd339e3d684fe99cb2bac576886d15e1336e59b8b3510da2cea487ca6b121e092c1588aae99a7009400c95b0998f11cc3554713885a10a4389919c997301845174c39822a41225dcd60103ca079c5734a6b831e4352487c18f121e4352513ca2712fe1a5c5924a278d261a4463149bf93c22ca24cac99516f221dc5aa4995910621ac5ac495999722dd44448b54921f0adc12546f38a3e2cfa307d0cd046242a2305c02500321874106424b94d6092c3d187bf19b61284249842d003210ac24c802323924dec95b830d069e289c40e8f091516334427b8a8d1526034c1b780b72021092e5358a3d0942124c379824b28b21bba2d6c3ff1669092e3c186c9049632d466d86f3177229ac2168a3d08521d248ce860b15461a845938b67031e05844ca881d19a610f45a38abf16be10ac2d6890f12b224d43079193138a077457683132ae9265621487c51d3a10f45a345ad8f061b241258cb519b61bcc5dc8a6b085a28f42148749233a182c5bb887716a62a8c3508b27077a08745b38161031e127c249842b09321b8c40e85eb0bca334c0cd8597087a2d1c4e285ad01b20c7c53e829f00f605ba305c42b067221c45538b6315862dac35087910bda2cac30589bf132a232c4fc9193198e1f445788a450a6a27d459d46f399b629ac37987830dce30e465a861b094210b4012842b247a096a66dca6b147a1bcc65a824b0f061284249842b151e330466d87c128b21fac3779491251d336e58a86c9085a10ac2148aad16261b9c3509297161e2c1c58887910bda182c4ca89f9198e28bca728b0b087a14a488f4cc7867a1e121ffc7ad07fd29ae65a8cc714d533665bb886b16e9334e21490d307c643ea535ca3d0de632d412586c90f0610b42148a8f154a31ac5a188811106467c54e8a9715361d2434e96f10d223e5cab68a910ee22a6453585970b5656bc3cb85ed152a289c305843d01be14ac4db922f0a1533463df84a1092610b424c87f11e124b5a667c783197221f44358f9716ed33363c18b17162a219443d8b191f2e2c32665cac7057a2b4a5e0c08524191bce65a86f31782331e25084930de21a5410d4bc18de60d1c0c784a1004a2f04661d5b3082d330625084930d3e1a643774cbf89260064524c07524191bce0c7802500321bcc5248cbf02c21b9c5418a99041655dc54581eb1cf6207464e4cbf997e2a9c3798783153a21b4ab98aa2997f2924379818f0f820f4420b949110392926379818f062a0c3419f881d0926006454195fd19211bce65a824b031e1e0c5528cbf0e921bcc551886510f62a9c54b83d110b6217c7cb87e10fee165c2d58a6b151a2a5406f8a4906920cfc5138a8b0a5a0dec868945c94930f44959841703360db40b58a488de732d43c18cbf0942124c34886f2997f2a942508493153a1bac43c887f15465aac54b4cbd953a0d1c5894cbb90f62c3265cc87d11062d4a65bca4110fa28ba65ac24b225132ce3f89258993b12840128857936a215c20b4c9b803e593a62ed6e7245530ce0419742947b1284012825690af0f2c12e424b831e193462e8857147a326c373824b085a009400c842916ce2d7c55f8643252a1c4c551820b15aa079c151909e8497215c64d86e702c23174326818f0942124c2168025003212642148c9d0cd6092c3e087eb1e12207492c820f186632ae38886429867124c00c8c911575092e37381610f0632ac4388ca719662a6c1258c610ec9092e1a38025003230cc107824a996710b421487c30c8e2074658c311240132ae216842916d64a545534ca7885a10a45889295151d327637381610f0610b42148b5b0f86190c3238711103a0c4418e8b63082e21c45874c9b90ae10a4326842d031e317451e8c9d194e190c3898c9b15aa2afc15190d4993710a4326842d18ba215c51e8c9d194e190c38887830cea326a653c42916ce19ac33a8b5b17d22c8a64eca3d10ae31743268783193a2d9c3e48a61279e2aec0368f46976349f40b08bb0993b10b42148c9d0c853296216842916b64a5454c4c9d885a10a494a871115462a944328aa6947b19342168429147a191c18887de96872a944358aa6947b193492887bf10ae058462e802500322ba451e86e724921e8c40e820b15762a6c11281e5193a2c4251ec64d18ba1e0c5b48a3d16d621ac8fd8b10947b31745b487bf10ae0584326818f147a2c4495d8c051761) (q (ReplayFast.packedGroup 6 0x10ac3fe886b189e29a41d6912b247a20143d3901b016e2962278c44d14ca0fc404a8a53031e1e0c0128019090a577cad78a670f4a2204531912b0d3e201410687cf216111361f8809514a6063c3c1849f004a006400f849900460ce443e888910e2221c5338a5d14d2298c41d945f28b246a43f5912b250a0db43d687af011229340938a47089a035452784f100fa2eda278c3b9092600640cd80732e7a0ab403e83eb1dde3de47d78f6f12be154449a919322750fc604a8a530f06127c216842b003e126401181ff07e229944448871110e29745348a630f8251648d487eb02c202245268127148e207c98b8b9f0f5e2944527836f1a090fc604a8a5303fe063c3c1842d08561efc1f88a5d111621dc5318a6902c2207c61f43f1812a294c0ff95df144a161c52c80230032033c24f8493085610a436b937b0626293c4e280b714b6148480c41ff8f06127c24980190856008c533859310fa29940fbc80f26f61e9c06684fc812b315c04a8023093e06fc09381ff03ee2e7c61341f798ae0254249801900e607f40e081bf03fe0fc40c78783093e10ac00f8023085232ac41d85df0b0e07dc28880cf19b603c49388ce50f4234046568a63147e2d1405c833109e134062508499296e1c9cb73920d054210343a191e29957315c04a8023093e06fc0938493003201cc0e081ff07e2063c3c18cab189e2dc45338b79127621b406788b116e932ae249801900e607f4250849f0932164c4588289195a1c9c142974285132dbc5b9886516e1025662b83f1031e1e0c25080190932008c1448095195a52dc68082d9067e2fac0679351262e32ac3f5966f189932ae3c1818f012a32b4680833f195534063c1818f07e20254656828918ae07fc00c8023019a035464083490f5a20dc3f58caa812b0a240ff8c5707e2063c3c1801900462d4404a80cd01aa320440787ad106e1fac680409587e20a240ff8c57012a0064011833f17d6445c0e28a3f079e105c1218d0780b62a72680cb7319e721bc5b74cab83fe0fc467b8cab082d0a2624f828903fe063c249883b0b1a334e3d6842b09f932ae24c856c851307fc62b83f1012a063c3c1849f0926009400c801f189a16443df834b068a01cc6698cab195a583ca938cf70652105c11f8289241d334e5318b7115d60e4c6c94cab893e124c2c881d314ce0d8e43f8a5c83ff334c62b8bb5080e006400f849900460d8c0ff80cc86c7128401295b306c530ce72a881e86c7334c62b8bb51866101c04a818f0f060d8c560887f19562ada1b1d61107620d8c679873f0da63cc48048a6706c204da679c02500323ad486e8f4d262e0984859861f041d30ce62b83f1094200943078407176a30cc00c8023019a33ca619c01f093206ec6194cf389420094ad98bb5080e0ec41b08a63093e124c0e98cab0b2132063c180190046033406a81c1101e313262bc3f1012a315c6798c810942009455e825704b60b041d08a9d176a34045758a6303ca01b47944c818942009412b83f119e6315c16083cd153a539c6404d0580fa3e8a425c02500321eac4254d03874e4782680c2432bf933ee0128ec699ef128424c83cd1cf933ce3c1818f195a315c2498019003e4cd465ac07505ed32b689587312259321e3678ab898af12840128c57177e107262bc41b07e21e0c1a58349067e31645da84a1004a0064011825b06c2315a1f8cbb507e228f4248833f06920c540c78095190e32b420d81610f0620fc55f8cb5158221945618cef8e2a1d8a65ac42d003210ac011881f149603340944cad803e12641628c9b810a0bda643c3f1003e12641a5849110af02143c3cbb505ed0fc6250802514d6063c04a83f10d3a1a7c3c380250696128442b4787976a101c41f8a8300be2ac21f8c18f02c202545da83f1080e20fc6558786907f1284012801919224bcc1d0927f040d1e1e1fc8405080e2ed40c78783085a00642158023157e2adc525886f10f62b0c56087c128861fac3c3881f25d220d40e987ad01a90fc65da818f0f060fc464d81fd058a0f34b7389b5067e57f46488abf156e21bc41f871515850fc6250802514d60fc241fc86f10f62b0c5f28ac087e32ed4ba1412f8e2a097204ac18f107e04bc04a84070ecd025609784a1004a29ac04a91fb107e1e0c24f8023013251dc86d904320ea04c453287c921ad02560978bb5031e3c6c125875f1e62007c9d98094849712840128a6a825f20fc25080252b661e0c8fd8c4d190e20fc5da849f00465844628812f0256049c0df824b07e22dc45b7886516e630162d8924a87e320fc5da818f0f06007c24c90df0806583439d8cad1e9904be3c191fb18a2313441f8bb5031e10b400c8023025e309c1d080d5242e0fc46028abc8497092c7a5412f976a04bc2038cab83fa5d0a648d6ed2d7d30165b88b5d004a006410784a10daa3d348598bb904c207ac86e8a8b10ab0b0412b483f8942009441f885514d70b1412b490f885a10a46554855831e1d9c41fc783031e0fc442a818f0942124c2168025003210a403a8abd1d8e095c32182c116ca20fc89c910104e23d2a42ac18f21be2ed421684291962191c5b2974319365b9c894883f995221445ae87a511fd0fc6895873b22510d965528b2916c25c2457742a396ba1b545b8426799be20fa0e9c3f103a5092e8428eaf1d62099c098814b20aa) (ReplayFast.packedGroup 6 0x1e0c1d6844d012a2e4469083f11062276c0e9849f004621ac1de8aef16c20cb41c2868d148606b40598ff31e2a24e4499890b12ba35041f58113024e05ccb7b81568d1b063c0948783075a113404a8b911a422d840e98aef10620fc4012801906a2203cad78b390d1a3a0405c8b4303d23ff204ac3f10252113441889db03a602540c78783162e2b748958805203602cc05c8a2f101e2c22445cd05163221cc589444d889a04a43d188310f7e0fc424f8493085a006421580230dae01cc1869317103e1fc4095888b026e3cec09c8f0e911740447f2813d1dfd113622681289063074c0948019004620c21d6c1d30252006401183ad1063035440780cc875b0254445883115ba2c5c09483f1031e1e0c216842b13b6313c1d6923d0f4e2c242bb8d2a911704a40c7849f09261e8c3f58ca3106a0c3436b48318252063c24f84931062203c2c9888b07e200640e98023025220c440780d50926127c2c98aef167202e480d857116aa34b46a04831906204a40e98019004603344ed818f1117222c89549db893e124c21585930f4e13f2445c3f1071a074c04a83b319a920c61f881d30032008c06680950926290c57781ad01660e148088ff3075a492c97492bd1a810f5e1eb8b7111162d521ebc88111062d420e9d37b0253309c1f88095031e1e0c00c802302522ab409781d319b21fc469d8fb101aa34bc59b8aed16de02e41c28d35186640420e9c783012a04a40978aad07e2063c00c8023162a2c4c58c8865162e1fc469d8fb115ba035458487951a8a02e441d928506da32b45878d33155d04be68a89da825302543c1842d085648f4925812f0252256458a8cbb162d04a61f8818f093e124c00c80231a761eb406a858d00f2074c9748128825f10ac216923d0fee0fc40c784930032008c6968b9f025e0e947d888311a7104be25080250fee0f5c42d89d5025e02540c787830ece25fa097c0950f0612840128ca112fe2f0458a8b1710ca2c640978c398fee5bc412b412f87e202545e0878319422c5c58a887b161a219458c8d2d031e25fc89588050ffe201c2508025187229c40978ccc98732bcc24f8493085604540b6904920a6253c1d685931216056c0ce89f5145d2f06249801900e61e0c650895919b234b404a8c3917820ecc5cf4bc19872328404a83ad178130e61f887831942256466c8d2d012a339c17a83af17830fc43c18ca112b23364696809512fe007c24c8c391f2e1d4438a8bc0987334fc43e8b01187229f269fcb03187229fa17ac42d08562e7c17a923c9a5b127c011812b180a049a66cccd910fa21c45bc4ce7893e124c21581d30f971f2c2c94ca18c9a34b469f80950f060064011842919ce035406687ad2bba35342c38ca11112221c68a8b511a9f1f043f58161262d32865858b0d0a4a21bc7538ea919422c626a6c019004603546a4c7ad085613da673c3f1012a063c2158d2f15ba0ccc3ca8d4510760db46a489f912662f246738b089a930ccca2e84f9161205d46a3c51f145e554c5854d458f06063c04a83f11a8e351458c886f161a161c58480b9186640441c78aae9a8f05847598b130e7e1d0a6a2c7eb0f82127c249842d0856008c40f93170f5a2c242c680b9235240440938379173e2bca697c783085621c44438d2f1a7b1eb427e4d2f9a7a0fc424980191a5e063c41d8d43893e008ca3b4d41892600646974d3d87e21e0c24f84930b1a34f46a0901107ca0e141b98ff315e22b6c2ef924a9a83127c0118d372352049c5cf8d4118722b6c05c8af698730dcc61c4d4194da02e453a4d3d893e124c2c6842d0856008c4188c331a6e1f048d4923d103e049c0b08e5d14f6045457f4d37967602e45784c33885a10ac72b8c329a5b0fc404a8783085a00642158023162a34b469b8587166e34fc57680d5070a02e472b8e551a7934fe0c78d3b184d34f640f90109a771ebc3f883a5106d34de2158ba9031e1e0c1f88095162a34b424f84930032008c69b8b6f155a517c8d487af024e34e606a8d2e9a6f1284012943b1a6b2cdc0c783f1004a00640118835250a1ebc5af8aed01aa02e41078abf1a6707ac7fe4d2f80e6074a696c49f092600640118d1516a61f043f58d1b02c24c5c3d687af0b1a035459b8aed0ae234ae05c901a9a4f10b4ae44d25885211cca6a8c629a4310b43d286910c453416682888b10ea2d62642c0250032321410749559a3625545a84d1b911622245b74d1983d62afa68bc9f91266464c55b4d159a2a2d644388b529a2b222443b8b769a172a5c4448aa29a132a5c43b8aa69a0b2dcc43b8b509a0310a434e8470995b2c3c0ee842d004a00642148add041a55e494b8937162226e432885ed0c2132ae5858c57885610a463d4c3f885610a45728af115d22b7c21e8c7b15c52ede25080252de21fdc12d4927803e126404180850e2a3e5a346c7a716720d3c21584290fbe53948f9868d16922ca45b4851d087a447a3e7c9c10e6227f2278c42d0f4a18a2226c18f094200943d1943b10690fc604a818f0f06294c1f8844d14ca13c4441887714ce29a43d187eb106913c62268a6509e24dec52744f194ba113453283f1012a294c0c780190856008c170832d09e2289406687cf14ce20ec3d1836d09fe20d4a2f8a590fe229a43d0929b14a2249c49847cf85c2113453283f1012a294c0c78783085a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10bc54c8b5b14762d0457e8335042e0374290844d887a0b5c5fd43ad95222c6c5908a31163a2bd45918335042e1e6406e87bd09ae0b5c1db884c85eb068c3c18881012a10b42148b91166a2d741f88c57233e1e645928b4516ca47cc3de84d7195217b454e937b15d60b540f48811126224dc46689b90ffe18320d1c78311020f7c216842b08524a2c3d292532b5e0e345c88b35153a28fc5b28c57247a1e6419a87bb042e2d1457f84d701ba148416b83b706ea24f4185893113224a6c2848aeb087a289c9284113821606b43c18881012a068c17a81ff075a044c5c88d01071a0d5a089c7831102025425084990852315c6028f9702261dc43f095af09061134929838d0e49120e24c971f1a021a2cacb444d8dee11345928a9116362c8458e8af50e221e6426b82d713562c8a226c44d085e2a640308a3a889b2a4c0308a34875b025494591f306ae044c3b892b525561134592435796562d8c2178b3a85eb1e0c441899507ae55ec152ca9705ea0a941c68b4c85eb1e0c1eb869d163e150c407806114710a962fd8a97004a0064928890f041a2b943028b4e8347042c0d683572af6042c0d681ff06ae0bd41c6838b1a0202540d1864d0d0a0a945688a99066a30249bd8ae6854b1e5c36a82a5085e0eb20ffc42b0f4e07fc27b42a595222b241528b22875b2b2c5498b33054b0a9419a821503ce17b4a1441a382160d5c17a81ad071a340404a8429090a4944ace81a32c8e0e2c5958a9115922b7c48783351812195459141a3966229e45908a3b15322b9c0d180db0a6e07943d4438da5161a4464c43578f06220453142f58216292a154cad1085e2b2a13aca79085e29d20e9c42d08522c8c94b8a90835b1e0c43e8a6483431fdcb788a3c831f063c388871518d208645eb418f84261e0c4bf842d0852192c6348219042e2f5c63583db2ada0b0c2cb829f00f605bc241835682bb249c0c8410b8f0621f41ef801900460e3408580b1031e25fc4ac8cd91a5a06840668a4126a2033c17a81ad16020edc0e98a7d07ba16c4a27815c83a710ac08a81590ad613da0d0c783031e256466c8d2d07be25fc058838d10fa10a40e98a7d03420eb41dd80cb2bba2bb41548b4705aa0cb4abe8b010f7a037c49889330fee492c49e890d12ba5bc42cb816f07d609d45eb43ad834202c41c680190046035459b82f50aee2c041db811502b1063e00c8023031e203c9bd80d4831f006401196f482bb31a40c787bb0f06256466c8d2d07be25fc058838d10fa10b4215856b09ea48f458082d7076e0aa40658a41066e06b40ac811514fa333c9b88715168e2f5c06e8219061624fc485895f0d1a0572154c0b1071a00640118aed019a0cb4abe8931129227a453e81d387ba06f4b8c418f8f761e0c66c895907be25fc43e842b09ee47c43da94512de22bb45a38bd705aa0cb4abe83b9043224c449e80df14fa044e1ee941e8217044c15483ad0f0621f427c810b03a62bb2085c78312b2336469683df12fe0e3443e842d085610a416a832d2afa24c43e58cb72bba2d1c27e87bd0ee21ec4b788b5f17ae0ee40c78c6b252e0d34634810b043224f23e5c38d065a55f4499895d1272242c3c184f90ad633641ef897f085606b40ae84fd0ee25bc45eb83b90d1b02641f543ad8f0621f424f84930b262cdc2bb90248553044c3c18881004a00644ed84f926f60aa41d6868d0d2e1a743518b5d041a2cd45758a9d03d215dc801468d8c9a4dec4ed84f9071a1e0c44080950d1a1a1434f86910f962014401857715c22ccc5498b31065a55f42f681e92d5a24da3e5c493003201cc781468d88522cd4592857708c240822a1c0950f060f5c597869109ff10bc5a6444d812a4a2c34f83f196ba10bc59a43ad8552044c9bd89db09f202543c1801908525c7c1f883ad20663c1440292c91c410eb622f901e8553044c9bd89db09f21e0c440809508520aa41d690212066117cb8f83f1871a1e0c4418b1f15be2c6c5958485065a55f462b8a3112722c740d688c9182d0eb604a8429175615dc09f8b35167634046968b1b1fce117c7f642a982264dec4ed84f9071a1e0c440842905522eac2bb813f166a2cec342869d1a5a315c5998b1b1fce10f459642a993b60f7c1d990148227044c9bd878310fa0f7c04a842903a60aa459b80b5196e0eb43d98b5f085e11cc63143ad99b20f7c216842b247a0ebc9fa42a988561ed427f41d3893e124c21587ca82270e343c1887d07be025424f8493085a10ac21481130ad616442c989db12fe33645768d2d05aa0cb43cd80b3196e57745a384fd0f7a1dc43d896f116be2f5c1dc818f18d64a5c1a68c690432042c49e8947126228244e488110c12180c40989f10fce1bdca008b008217036406f810b037a29f20c7c3b90f7a0cb416a81e9042a0aa44088931126624f44ae80d901be0fac53e819b07ba5c52089c7831106220401280190852044c0c784f90252055c1a883ad1a5a315c68095af090a074c3d2957b1d021a142bb813b165a2cc45708b1b15262ccc0f4843d207d0eb657280b9165d074e0ab809508523404242868503a613b405c8c3f2299074e21485431635063e43e8aed017213e459b415797e22b840598a3482532cd405c8aea812b1e0c0c783f102520eb40e98831089a276c895809516f2201480d811389f234da04ac18f0252) (ReplayFast.packedGroup 6 0x1e6c16a87b9058a0b1c55f8ad515460e441e38215065e079402d82e7148224c41a4893d01b2338a0ffc3cb15da1e6c24980250032008c20d841d06da0d1c1a48abf00f229945518207148203340ff81e50166232c7fd8fef1df2284c0a58269102507fe195834705ce0794551410183ee042c3c180d710ca2c5442082b9051233b42508025067e0404248825d02d70cfc1e583a10831040619f878310ca1284012819b037e070453e8a4114ca036c0808b0107960e84535841682031f8c2158429070205ac2cb859f0a222d1a06bc78303ee2104676810b093e124c00c8023162e2dd406b81ff16720ba4521833d0a720cd40cd81bf00e629fc093859314ce033c06d80b5127604041b683a111fa2c0c4a487e902d90cd63c181f7108233b40ff849f09263382174c49f0932070402c8c230bd107fe420878303ee035c0ff971f18de0a9402e8a42841b128424f83210796176a0ffc42908e61e0c42081f701ae0a9415c8289085a10a40ff8b69252e0832152c42b13e907fe3c1884103ee31bc5ba8a43067a07fc106c9bf154907fe326810b162e035c0fb8b750f06210415c82890942009434a8b6103fe27dc4e08b3d15ae183cb7340d783ee2dd40858b170f06210415c828919da10b42148aef06661e541068b39054a0d1c163929716d20cd432686950d422d8463781ff13ee27e44e08933167a2b5c1e696e701ae0db452182e90166299a19ac78303ee210421480952e3e0cd2175c4292c8d0a960fb8783108210a423982eb154908360fb8b750f06210415c8289012a10a4152820d17d219f419a420d885a10a494b8aa515de009400c8b61041a10bc33581e916521a1c85f42a58f0607dc42082b90512025421482a506ca2d8421794bd16510d960fb878310820ae4144809508522fa434a8335ac8e31ba152c78303ee210415c828908522a941528be905d7017c63742a596d210a466382a4857321b44338b7483ef02543c18025003207dc15c8335035a0d949bd837f15de1e848fd96ab0c9a2d8421782eb16510dfe3c182b9066a06b41b2879910ce07dc04a8025003247ecb55864d07e22c94175d1f30d16083417543659672219c59a42eb908212642508721012a1e0c1b28b6116e22bbc5528b69065e07a437e89fd2192270c276893305d50d96420849909421c843dc88670fc62bac5ae8a9d16ca0b5419781e90bda085c1b29553168a135c4668931136e0b9c403860c86cb2bac19782d509ce1ee400c802301a628fc05b8e5b200e4004498884501ea24f219ac33510ce21a45a8433596e221cc5aa42b983ee49bc1c682b916c207dc1a58095165210bcb378b3885730e340fb834b10821e0c2508499085221a415c8b4d035a34045988b21066a070424284912aa61a14568872b16822d6c384851d087a454219ac38d1a022c8451d91fb0d3e018454c42b983ee49bc3c1886903ee0d2c15c833506ca59bc597436583ee0d2c4208025003210a40d6937b15c20d940e08485092255ecaa98e810d0a31845658a93165a2ccc38481e9087a42da1b2c1ad146a55ec0308a92866b06b458d42b98f0621a40fb834b0f7202542158429085e2c7c8fd864d0d0a1a7c5918a91042e4dec56f82d5065e07a415c8b1d138a554cb8e80d9146229cc72d83c923790ae60f4832f042e1e0c4348095085e2c7c3cb87e309ae0cd4465892305720b9c11c8a3106da0a8470443358bda1ee44e4876d167a0b5416b8ac915be2bd416283a113690ae61988095085e232ca6b8ab083ef042c04a8783162e219c0d68b131612044e1c68d01161e10bc583410b812a1e0c085884110d633645c88d01035a0e345948b39085e2d82085c10b16f21e0c089895907be2dd419c81f716c20ae463182f5885211ca15ccb75012a1e0c21584290cd210bc59c81ff13ee280c4e0922f05723e5c53f940316060bd463d8b4885eb1edc29480df2a321e0c21684290426192c6348219087a2f5c28585972ad90ae64bf86f70e2a1c445eb8c69043227c20ffc6690f2210a43c287d1148614a4aee8b4883ef1e0c1ef811302162de44ac8b75067207dc0ff8c6b00be318a0ffc78312fe10b4214929718d207fc10c8bb717ad07fe5ba878318c625fc2168429252e31a432e869505720bd459c95dd03fe14a45a442f58cba14d4214955305e90ae65ba878318c625fc2168429252e31a432e86950f6e290c2a081ff167205d450182b905eb1b645a442b9885216ac063924b14fe2fbc58141ff8d2a10b421587b1247a189c58181dd04020dfc5058aee83ef044c3c183df12fe10a45f441138216044c94587a5154a56bc4df86972e3d044e08580950f062d840898b71035a2ce43ce842f16525c7c8f9864d0d162a949bd8b69066a0ae410b8aef0bda07a411c94290f9e246a0d6c0190856008c0fb411382162d8404a81ad0d3e1a745528b29085e044c59c41ad82162de40d68b6924a207fc59491f3054b2bbc5b0802500322a94106860483ff49445b08095004a006422d842f16721e9c95a820d06c906b6342890e83471a74ace4113901e2782085c7831106042c0d68113034626541eb96f10ee24ad415241a38226042c0d6809503fe068c17a8d010e260d5c62b83db0e2a5bc47cb885f0ee21f843fb85972b5e4ad41d682750776120c5498b33146a2cb457b8335042e0374295844c8907)) (q (ReplayFast.packedGroup 6 0x64011815b02ba49443518697019e082c17f415d95ca21fc575415b85c20364063834b0f06035c08a816f054e1efc1e88419012a0a841f38bbb093e124c00c80230b16034c0ad8b2f14722d4405b815d100a0a2464284f1200a07ac5a6415da06a1b3c39d8b4d0d2e40ca0adc2e10032008c069887f166a06f451f4115818e0d2c06c84910926006400f849901b701d464d40c781b6042c0638add0f361e0c0898b13022a2c1cb8f91f30d2e19343458a8f161e2c4419781e9042e1b3c2f694290e724efa08ac10b035a2c2404a842f161e4a2c3d28a8f2b5e32e2089c1ad1612044c04a40db8f06042c06c8b1510f62c342f4810b0f062c5443d8b0d018e2b7419982d501ae2c642cb85ab0b622c2c53880db01be042c58a87b70f0625fc06b8b19085a10ac3fb923d28065bc437b871117ae31a41e2821912820c2c4e3899128ca513458787b11611036e5388b15022a294a063c0d702162c643e08783085a10ac16c937b162a21ec5868a5301b64c5c91e87e115e619640638b0b02ba165c2d88a7102b605b406f819d129a28bc4c782a5289a2c220aec10b01ae2c6406c937b162a1e0c43d8b0d1a5a25fc0c7815d14e1063e215842d01ae042c58c80db247a4dec58a8a5302be04560cf815a818f10ac21680d702162c6406d923d26f62c543c1887b161a294c21485ab018e4644538815b033a28ba06dc10b01b24dec58a878310f62c3424f84930f6a338206cc10b0f06127c24980d901b60454586887f1626086c2c8937b031d086e1c68b0f012a0d444078b09085e2c1c34e87de831f2b743c1887f162600640118a2f031e2c2406981bd8ade14cc05b902e831f1e9c0d192b5160e0184547411581b6042c06c81ad1612035c58c8c571616025424f84930032007c24c802314a6164c2bb811526f656bc24281bd15ba03543d2864d010601cc05c8b0f1ee63c0c217808f0156403a08aca53161200640118a2f019e02d4290902e81b7036406b849f09260064011834b031e06b40e081fd0b26033c10d8407022a39ac06d41158926006403981ad093e164c06b937b167629a4578857701720ba206dc40707f20db401181ad038206fc0fe834b0f7e007c62b80f10652084c13e80db26f6045206dc1ad03364dec06d427d89420094a52940281b729bc5168adb15ee294457c80db0a4227ba08ac0230032033c24f812704fa29b45158a4f15c2045405a8bf284fb0b5c0118019019e124c03982b902ae0ba42bb8a3514ea2cb419880db17ea0f0413e42e9adde3c0a15cc2d714b2291c5128a5b07820cc406d8c3704fb1ef48de421b804600640e080cf092601cc24f81bf024e07f449d834514d2293c52c8a25173e02dc528837b0ab63bf20c7c27d01b2063c5da838d0436035c250849f0926009412d8269034232142c88a6916b22b0c5788b630ae607ac2ba4289956e21fc55e427d8f0610a4a6a84731895063e3c180d7049605bc1fe80d9069633eca388a0482df2dcc43f8b58820324ec52540d98f061284012810101b205bc0c7827d14d6313213ec78310f2128401281c114d628fa0c7c78301b205bc04a82a107ce040443d8879031e0ba414482b904fa036c53d42898046007c07983fd081a084c12582890f820ca462b80f085d3092c62642b982020cf406c816f080e1e0c43d88790f6e063c13e8c4d051229ec6968b9f18a22bfc08a82d70fce0e041e088c684fb0364125816e831f06fc62682c700b62a5a0b7cd250f0503663c1810110f6066c06b810b01b225fc58c8b0d031e1fdc9259403180a5bc42cb85ab0dee1c445388bd7161631a41e280df043201f40b78911125609f20c7c783020221ec08580d9161a035c58c897f0f6e066c2148af305ae1f9c15c8ccd018e06f438a87110cb22c2c5178bd718d2037419e83bf043224fc1858947129a283c4648a03031e4ac215cc0d90202066c0ad418f831e0ae402e8c6285730cf43c1887b161a1e3c04a845b18ae5b0458588130a5a1b2460887d0831f0cf4ac08caa82b7008c24f812d021629c457987e714a619640b68115129a253c49a890b02b615ac2bb8b09031e28bc1528add09f20ccc058957c831f0f0416b80d702162c643c1897f01b6063ca6d40d98f06309c06c8ced03423132134c3cb067e0e8420b41ff83fa48320fbc11500fa3bb409b8f6a8203035c08584a1004a2c545bb83d102020cfc0fb860f082d07de0858b15080e035c5bb878314ca092c6268d2d173e111c580410182162c54576879b0202101c5328bb5072607dc5328aed01ae2ddc0858b1503361e0c6268c81037e07046968a7d14822e7c49d833101662c042b581152d9907de576802500320b1c55f8aa3040e01b40f28f268203042c58a80d716ee0f443c180d9189a04041b6927d082e2a8c1a4815980b62902080c10b162a2bb406c810102b229045fa80b314c905663c18c4d16a6042c58a80d716ee066c24f84930032008c0dd8a7d024e29942c880730ae6068458083c1022a2fe4058815882031e0c0858b1501ae2ddc06c8c4d094200944988949020229040dd8a7d14ca27a461c8b0082031e0c0858b1501b2313402d805d15462c9c350971e81b3124c00c826881af042c3c18493003221040fb8ced05720a2406b8865162a040457680d903fe09a60fe8a4883ff1e0c4328aed01b21f8c0ff8c2681b3) (q (ReplayFast.packedGroup 6 0x126403a920d01760214041912b21e20f145ad8b2115722c3c0fc8b40878b042c43183c515762afc5608aaf0bda1e3c19c94e30c210f1621486d5162e2da45948b4903f30acc0fc408981120f1427ac4a1004a5252085c10b00c22c5a26bc06101ae2de2219d71f164502be2508493085a02ba044c429085a0f14044864d252a1284249971f020e2c9459186570c9e2c9c59080af8f4a1bc43114089815e0a8c04441cf885211cca6a8b2081130f142508493015e1bac012912b10aa02245da83c509ae091c11f84a1092602bc37582a108520f9c17a86a50f7e5354219801f093259f49d281ce81132ed41e284d7047e128424980af0dd60a84216801f08520224325868f12fe4cd43c1912b05ee13d445b819b233e53545928b2715922c841dc8c0e89eb10a4b2f8b0689e3067456f44d7815e128424986eb22e60a8e1518ac1190e2af2151c2a30da61b445b040af878a1284249842d093210a426b88630216018406b8b1716f20b041e886f1015e4a5431187250ee2216a057c4a10932090c341877f015d135e1e2842909ae47b45b784f10d36535459244f196e2128424986f1157a189469381dd09ea2baa26bc4d7078a13c48f684a1092610a437886251a4e44e40ee96472e3e2ca45938ab115be13d61c894d889e30f143c184a1085a090c34d819d16522ac42cd87b315be0e440f684090765135e1e284d70d36103e0ce840e89af10a4b8f86e1081f2ca43698ab0878b10641e2842908e605721e4c0e115410f161e483c500c2104c2498019003e126420780831969120e37f8b6a889b1efc59b43c9878a01841e4875b05a5111e02f8b24883310a423994d515210f261e483f78852041c64643c9878a018443182a10942124c21684290792077422386c90eb20fdc375862708321e340838475164a2c9cac38c1313fd111e1e481dd0c4a1076214810708ea2c840f38ab0879312842498025003210741e4820b040e1bc469343c9883a0f1403087590792349cafe4433a2fe3d6a1e4c3c9083b0f14030842d085242fc1eb83f70ea61d64321862519262d6a1fbc3c500c20f5c250849307ee10743788624883b2d7432d8b5a883310b464b43f7885a10a4323822905990f5e250842d093210a432a866d0cce0f5c66f8b650c8e190c114872711360b421ebc42d08521d4c3218c948793006496a43c5954a0efe214805f076311cc594428d82a60a321d6c5c311150e8644e8926872f14c437243938d7a52021c0c34d178d0dfe2578ba686cb1e845e44363871635820d0c87503410cf60b0954c818f03e40634335806e5cc20bac33d02e90cc6255973c844b1e8c112432789c216ca185c3d12cf101863fe806085ff005c96442e989523dda16bc03b08650ae62549488854f503c997428d895e524a144c4af2d8909f624b9404841b375497541bd896a5bfa0d0c72d1c31063e2ee896282e312bc9ee416d8336429a08ad40f170d03662358170818f00ec9f24089885a10a4b884061818e03643c1811500c2313400f849901121e0c08a8061018e313406c8ced25660cfc20d81a10761018617a806082b707a45b14089858a215a030c11500c2031c06c84930032007c24c808915460d1c61080da8113018408a805f164d01863c1808910f22c94030805f1539018606380d90f06042c43c8b2502b60d2465e8061147d022608a80c701b2035c3c1849f0856007c24c8023085205b41a382c7186a30842d4841d16ee31bc1e783cb1502022409695f90a322d2c2948f7c82db03640b6818e833b10a4a6a418f831e045406380d901ae1e0c5bb8c6f154e19d40de8af1033a2b64162849108360d241b68a450a82497c561419d81ae063c3c1811518de2a9c0de8af116ee19d419d878f02c2031c06c8215033a0d24106841906da3024561420d86761edc21583cf0796083454085c1160a1ec48c88b3b16960fdc06f9519140506760ce8aa6837b035c0b080c701b2128424f816b0f661fec98b832700b206720c7c11501ae02543c1818f16ee0d5c5b18c6f154e06f457882a5033906f6334842903d2018452295dd169629a42948393141506760308a44831f03640b6415d80b6017c518411581b2035c04a8115035a05741c68d0106ae05b65da892705ed05760d680c706961efc06c80d7012a10b4214815d18aa106418b831d07a20f2c67b931726f62bc4582864b0f1a1e941bd835723e605b20aec0c70696036406b84a1004a0db40ae971f23e61a2c34b937b0fb61e343b8816d07a20a9c4ea8a0482df2ee454c8a8b03d62a0a0b6cb73154e2dac5b18af10d9e0cbc0f4877c82bb04540d680c701ae02540ae96ab06ad05765da80d9018e04541a582a70f7e025415083e702ba10b400f842902da467c0b786a911fe0bdc3b88dc3242905be08a96ab018d05b600f8499193505761a5815b803e12646108856822b1e0c08a80d702de056c215842d0f4e48f4613415b8f0604540ad8c4b01b2031c1a580d702de0a9c3df83d10832025415083e71776127c24980250b160574278928b2a4a1e9424f842d0856008c91e812b176a08ac1b18a6282bb02543c183f110fe13fc597415b812a0364063834b0f06035c08a816f054e0a841f383d10f7e128424f842b093210a40ad91fb29ca1f6c3458771072e216c2dc872501c20a320adc0c7069659bc3c18115004a) (ReplayFast.packedGroup 6 0xdd62cb829f152a1664553889927562a8c5468525076e0dd4a23440f952e22cc54782b315050efe1df842908e6103c1d882b70a6b017c583440f8a6a103c40683b10562022400c80990b363d1497391248b37059c05d92e71b9d103e15883b10112103a29ac3b1011202745da81ed08162fb2207d12b049302ec12442b1876204040578429081e1d541fb8475020e0ac4558440f815e018455282b115810ec62078101015e10a429a859b00c20ec22cdc0af0202103c0448535085a10a43aa874b08ea190c5918575a1d2438431890ec8a6b10a4083805f0eaa0184552440f8112124c00c90d501762922080c1010a6a022425084930de243aa080c0af085211cc20781008ae72dbc28f8b448adf2c240d78a58848b126400f8085048915865a98c8f159d14d605785348a6f0ad454145358a6a2a741588abc8a6b0ad415d8a82888f00dc999438785760abc542434d90a22a6c5b2867116cd0a8e21686272416188a124c0931f85009e2508019003e1264011842917ce009c3904195832a2a7415b8b12832b0aec15e8a8e8203111c54e40d7a52a15d2057ca3d069a0f341a3824903ba167c2b9856f00c2218c10e80d70112124c00c8075054602bc0ca88b502020e1c5758b6f29b21934128438780c2218c250849908521b4c1c3864d0e7a1cbc2b090ec8203018424f802306da14d420a86d3038206fc2f194b1024e04020cac2a303ba0184249842d085610a48cf88a1032a0db440685350da62aec55f85370cae48f45cf861f0f6250ac8b14535957a0e44575419580c2218c0ca83870da62baca6c8b6e870f2aaca6c8abe832b1b240308863085a193490b81950da62aec32b8abe832b2bac5a88b6f166a0cccabc819528950d3612481dd0b3e15cc2b7806110c628f406b842d08520a8c05788b7233e0d343698b1315d62dbc5b2838b29b20d3e326865d18c90d36030886315562aec55e8abf070e195ca6c42498926006403a8429085a28f406b856f00c2279410e808904920d3c45b919f049a19341a685a90b3e15cc36488630942007c24c82a30b361a6c3d8920d010602ec2848c890a6a2aac5148ab3070e02dc5d745a9947a27941d9859f8ae6035c250842d054608043d9859a870f2abc1c38aaa8ae7124c06b84a10de2006403a80890ae62e6a2bac57516ca19445ae457598e2193c32b8b5e8adf035c5b8856f0ae915de04e907e8aeb022421485751652147628e90e08aeb022406b84a109265c7c34d86eb054643aa2b9c0bb225515be15a8ac08ab701f47d040af8d3202ba2a1c42d0852213a295c2f5160d147686a845d21c5087e110868f0c8d042e66582ad055e2c4a06bc21f0216035c2168429252e0224594855b0a862d2429585290a3a290c5ba89ad1671150e215801f0a85156e0858b29085a10a494b8b6901ae0224215801f0ab610f45a485438a863e922adcb290852453c329865d23da2dd22a1c313064609421cbc71d072e14e42998b52872f28e41cb8a4083a7150c0e98b3f0a7e2d1a2a1ca391482149451b4541893e10ac24c84290a22271407685bc8a770ccca6f93e68a6f1fbc555429f885610a4076851883a714b42938b528217035c21484710216210406b808903a60c5423e41d381ae042c29b8089053e074c21486e083a710b42149297108208bc0e98b070a760874126847d257e07741a08b272cda2b7a29dc841094212643958ac9055a2f8a14fc16101ae042c29b822f0112007c24c853b03a62c1c2a086f70e121d8456486c9043a150c5ec91c501060a7c1e995e08a872104518847d257e06cc19b8341164e2b7c3c7838712c1150608585370112035c29d8b07077a2104030886328b62864499824d08fa07741a08c8a8a7752d42149647078914de04480d7021621041a3847c844f089c6528b230cd22d9a23ec42d08524a5c250801f09320934128821d010a1cac906920b0ec1042e0858245811232fa085c06101ae022400c801f09320214085821f048a11f438a8761259209345f695e128364eaa23ec42908f90916214824508fb041c59542458932007c041808502c21f0444e8bd903f1087e06b971e83f307e40d981b5161907e651781b91471042e24c801f010a08741a3825081af022434a810b01ae01843aa889f03f22d8c65f80bb22561b5456141f9811232fc06b80610eaa042c61383cb068e058404484930032007c24c8085010602ec10e90f100ea07e420a93a502e61de423e41f980c222cc24f8499113e16dc3aa8493081620fc1b08ab5156e292c2c885990ae6087a06bc10b184e0f2c35086950d3e19342168429252e0224249801916d22ca45ba8b6101ae218c3aa874f1166227c5aa8b790a761bd44fb89c1167a2b5c10e829f09fe02ec03a8ac1107e440a06bc089012a035c3a48bb502cd035e08586950112018406b876316f21f045d8410b8d2a1a842168429252e02242508493004a006408587550e9e07e403a853715722aec55782450a82096a122c019092601d400f8499010a2aa4ba18b9b0c1209122a0cab10112007c24c83d32e4202ec0418509078a10f455a45378942009464880bb27ad14d605d8b67164e2d1c21e83c48a1749b41f94509885610a49a044ff817643521e2c4292239091615690a083f309140ee810b0eaa1a5434f86a10c9a10b4214929702c202242498019003e)))) (q (q (ReplayFast.packedGroup 6 0x9ec1738e5b00fa0db4520958f14f9099e2168429063a0ed41e68cf7079e0f4456a864b14fa0854151807d2c1608e20acc225015e01840e784e704a20c7c02c815884a349c445680190046340c0e080ce844b018405781cf057622b404a83e7004e19340ad87830e5a139c19d879310da089413387af24e255dc19f8ca304a2301c31e82af0426085c1e68c831a061f0ca554267915a2bc41e89443235251ac2cb82c0844b01840e788ad0f0621b405782bb012a0f9c013864d02b61cb4117842d085208943d586a704ce28f48cf825114d20e3c50542678c9a22b41178ac307a20c2ca21946b2d86165c133851f1569099e3c9945d180e18f44fb8acd061248bc4f64225915a1e0c4368793012a0f9c0ad8ca304a2089456142518a720942112cca310da10b4215863d1416085c1bb8c83160a1f0c3f8878a82b722b43c1872d03ba55dc112815b0f56328c67281e51851089657681e5157d009e05782bb00c2073c456809507ce1e0c396822f044a07f401381dd2aee099c3d5815b15da07a45af415b83ba55dc45687830e5a0cec436815b07a2510c8d4946b0b2e0b040f48a7929a62d02160ca6d29a62b8a0adc15b19c9099e0ee872d085a328c3138ce503d233ac5b1402780c202bc117872d0576073c456809507ce08940fe87830582009a0fec42d08560d3413387c305621eac92140278e5a0184456809505d608941f38783092642fc4258ca316ee009c1588c830dfa43e49048f6900c2328c0138eeb115a025400f8499008e02ac8c4967d03fa340c63e42c185761cb411786710f2621b485f884b19460ac4641821700b618f4128ca450a3e554c5a541cf815e0aec39680610e860a7c0e786710f26094416087ed13fe248416382b1064a59c402f821708650c9603080af058e10b40ee95772a36017cb8f8b2103d22b7a163c0af039e1e4c03082bb0e860a7c12882c10fda27fc4f58671085a1d1c36482c703ba56ac14f8061015e073c15d874304a20b0416381dd2aee2ee2163c2bb0ce21e4c19d94bf0dee1fb44ff89210e5a08bc2149671042611cc10642c190da22145ac42518f2619c4396822f09ce10ac44b830b19461e0c04a87ab0f5e212c4428b4d15ca10bc0f48b1f217e1a9cb618561072e147c2248b3e839f0a7c05782bb0e5a1d0c1178061039e0c2c65187ab0f5e212c1338b5f15da07a485f90a12d860b320e7c29f16a602bc15d872d0e8608bc030842d08562ddc4398783039e1f0c158864d04a209148eb86ae856310b421480270c85094605782bb0e860a7c5a98b7710e61e0c030822f039e1f0c216842b0c9a1a045af82450f16208c3d7884b15da07a485d90af09d242e2122c42d08521f843f88c3d16022b541e1970c839f2ddc3a1872d00c21284249842d09321c841a68b670dfa43b476a9175225a20bc35686a722f2116c3d580470c5248247ae40af8942124c2168019003e126421480af10c6025420c824504a20ac4160933500ea1c9494a86830d1e19349ce81cf29aa2ac40558b250da23d6a158ccf7068e018425080251985094643180610616094416382b1055d0b1e25080252b665b9a158c27314790abe6008ad284a31284012885504a10a8e151848316e50a8e380870916c9094603084a1004a56cc128429faae60182128c54300c20c2c1a3801f093226d420b8085079e55cc5b78b6716ee2b5453e86fd055e156a122c0af08320b1c1a38863193a087662c806082432ed40b0809500c2007c24c8085058a106c090881d0175036e04a838d1a022a642178a90815f01843c188ad015e036c54b88a7154614c432688ab153a225c55384a1093208743908a9b0dfa457210ec783115a2a5c4538aa30a621ca44ff89eb11562a7444b8aa7085a10a410e82a10e8a1bdc380919d150908763c188ab153a225c553842d085208748ce8a85070e1c04876421d8f0622b454b88a7154614c439489ff13d622ac54e86f70a6e1d1206dc78301b6124c00c821d1492102c03084990942009400f808302e64dca10ec78301b61e1c1a380610942009400f84992cfa56cc20a40db8926006400f84990826036a057c0610f0622ac45388970926006400f8499015e104c10e80db8582036a10ec429085a009c3218a9d154e0d3454d86fd22e902be0308783115622b44538897015e104420083f7085210b401386430f0612641228477053e09441518b7316a22dbc5b28b5d0a621ca44fb89c1167a2b4cb90821d274a02ec75842a3a1d259d48b942518632094214fc0611d9a3b2c417424580c210b421587ab0c46189c40a9661105e0c946124101a9a23a22057c429085a01844558897004e190c453842b015e0d3423b83470f56188c1518627102a20a4090951f062e1052057c061003e1264717967d225202ec4148415068e0fda044cb5f0cbe2d6a030c101015e02241d882b1048a018426b8aa5055633bc56b4245876204040578429048a19341fb8475020e0adc1558b07159222bc38986611645091605783bf053e2a6c080871304890a7e0448cbf0932007c0418089015e04041d882b1077e103c2e183f701761d3c1e28375151e227c553829f224e506c2bb429f8b2e166414f8a9486eb2a9443181b906ea14221e2c101015e226434e854115220f1421e8a948a1306e45528aa30a121e3c19c8a950f9a149450089b30bb1) (q (ReplayFast.packedGroup 6 0x294c5848b1515ba15c429881b083eb006401180d51a362224a2c8b3714ca2bb456a857101720ab480741e5804e04bc0308b0d14ba2cbc5a98ae5035e0ce4443836516a224cca2c895d159e0ab493c40af80b2009c03080af161a29740d781ab0f064adc0ddc027161a01840978b531946221c0b08b508357009c586836d00c210b421588631052043c40c8ca30f8a1f0c3df932d16b22cfc5a78b53077a0ce41f7895f13f604045a686230c9a1a4c3e98529163d04063c886510f9902be02c8061085a10ac08080af004e01843c181ab025e2c546518885036b058458941aba56e0182080c06102021e0c95b81a9804e018468d8d4f025d04ce3df87c1025d040602c8061085a10ac057c829021e206408080bb1d49016602c802300c2127c9ea812b2c1e009c216842b2aa602bc3d7834324b2328c41e878b24764cb4030802500321d54373847d041502be0308d490046009c00c80d50266294c52e8a5914b6146c057900c826700640308d490046035401381a9035604cc5848b0b0a3615c40d8c0b9205d06ae5718ae10a3615c48179119029e3d820d4cb0d15ca04ce1c281ec80b3009c02c813314a629740dc8bec80b3018401381c9269e127c00c84990046016449d96192aa6352406a87af194616dc48a81a915f62be42cc8b048353009c0d581a9161906ae013815703530dcc0f641579616166458c4059804e294c52e8059015f0acc525405984aa018400c801f0046554c6a48a5b14b2146c8068f3501aa022c3d78f9b1946506c8798a68804f12840128bbf043a0164249801900e6018401388ad03fe106a013c059092600640398061004e105420d81a9061a20bc1fd81671e89009e02c8493003201cc0138061003e12640d58b2f14b233a40d88b3b036a105c45581ed02ae06ec2e08083015d055e00c8023019e49c40ab902502aa3c020dac41106961e0c4378b36836306ac674802714b2016403088972886105c9a38177036a383a0d5c05900c21eb40d5889719460c3420b41ab803e12640d881f5035606c40308059036a105c45387ad085a00642158023019a071488b82d90a82074c0b997452bc202ec0f288171d521e2a0f2c17905b2126400f808500c2487c3bc8488836b006401191a48363016465f41ab99a601820d4c315064210520cfc49f00461fc440b812b02650166150806100b222b43a184090826225c249801900e6009c24f801f093210a40d48a5d165e2adc3d6806d036206ac0cf8a39042629da0d8c42d08563c64711837d0f161fc457d41a98542018402c88ad0e8610242098493003201cc0d88a4b03da06a478f827103c906a60138a5900b2104c03088ad112e127c00f8499085206d40d48a25148e084eaee85b7238e0f220f2ce71105e424a0d8c49f0926126401181b11e3e07b44a98e711cde121cb1f40598942009453580590f06079414f821310e621b45a9421399e62d420f2c059054202541f3806103ca1eb4651878316b22dcc442957316ed079602c82a1012a0f9c3c1802700c22cbc1258b3510e6221459d8b37039f1e8c6514059854202541f38493003201cc0138061085a10ac011824b00b2056459d8a590f820f44696825101aa2b840e78407042d073eba28af706f207b20acc06101a710ac1ff405990820a8404a83e70f06124c00c8073004e018424f842d0856008c0ac886d00b20e9c1d184070256073c40f81e51162577c52c80d30455079621581e4839f21b44208493003201cc25084990f861efca5b8c8314ca30a437e806d1c8501660308059039e20ea0f2cba919b5016601380610b0e01620e7c2a1012a0f9c01380610942124c2168499039e161c2268f08839f0a8404a83e709260064039802700c2127c011815b166e2964aef8cd1019e04ac49d415b9a9201820acc02700c204a621585ac82432914071c05b154d02be59a8a7510e616743c18f571f7e104c04790e680b355cc59b402780c2009c93884e70926006424c802300e6033c02c8beb01c60bda013c1cf09ce018424f84930032008c0398ce901aa04a401380af024208ac92385ae824322ac2508025149e02dc51283490922095a057c02702520064273802301aa124c03980611156048432440278032124c0398027015e018400f849902b2020c0dd815a82530064273802301aa073c674802714c604a45a885712049056611780250032081c0ac9232839f139c03080190046073c9388251019e0c7c02c41cf8032009c05784e700c2008c06a821d039e056e0ac815a839f0184456834903824a4a0adc01909ce008c06a849300e6056c02d8a2482b708bc0128019040e055c77c805b00da28a20acc22f004a0064103842d02de1eac31486e715d6079455e402780c255cc013864d015e0aec03081cf115a02541f3872d09ce127c21680190856008c0ad822502b22bb4197826700b629041a481c129ce084c4808bb50f8246a409682388427126400f80af00c2073c45680270c9a0aec04a83e702b608940ac8aed0426020c396832f04ce08bc273849f085a009400c842b00460704a738127176a081c31a823994ca035410bc81f0455084e5bb827b15aa0cbc15d809507ce1e0c1518937124208e4109821700b6320c52087c306920f62151c7a105ce396c1b6958f148109ee3d0832f057608541e387010472246c48e89251266) (ReplayFast.packedGroup 6 0x6e41c28ae315da06dc0ddc5251db506e65328a4f14d2296c19c87950b32149411141b795e2166457141b595ca0e1452e41b1835e06e452e41a980b201844158743067a07b2093c06100b2205c411882b004e10b421582d90f161f1418a87bf05fa049c0fc81d3039a39ca093c49f092649ea02cc493003201d402c410180b62a3a05ac1bb15d502261c2830280b30164030842d085202d4093822f02021eac3d181a90f061d4c3ad8088835308bc0138061025e51641644101824e040405a816100b2009c0308ca303521e0c09781b10d3a06dc43b81b4836f017c59541b580c202d40b0802700b2049c0d48783194604bc0d8869d043605720d8c0270f061f5c09741a980c208bc21684290ea61d643ad88a30c46022632181a907ae02220d4c75b045e009400c820b083a42fa093c0b502c201640138061024e328c27a8a8f1a1206a2093c101016a01640138061085a009400c84290f5a1eac3d187af024e2c545848b0f151e2b742989297155e083c58881eb193e282c85f836d0eb61d5c41d412780c21e8c05a8059024e342c0d4c7830eb60fda093c4a1004a02d4a4a80588203009c5868101035e2972080c027161a02d402c806103622b94080878d0f5a1eac3d18b4d16a6017409381a9152d049e1618ab7159e0ee409341a996a619ac9358ab68203009c586832d02c20a84030842d0856328c5ac83bd02021e2c3f88afb06de0fac4af8935036a06a43c1812f25060e3454b8b4d03d21e7a0dac6e7156e464c5a641b1816a058402c802700c21ebc65181b10eb21d5c3c19251025d06c605a816100c21ebc6518027161a0164012801903521e0c0978c312506297455b8b4d152e082c03681e71e5506a60b08ca316b20ef4150842d0852218c3a9875b1146188c3218b53169a06a45a74101961a0a8421687c30f7e04cc5a78b530f060ce43ac875b07e6188c4af8b4d13f60402093c32d054210b41c183eb12be24d48c982e7169a07743d581e2816b018402c82a10e8603743c18027036210ac216932d1032049c98587f10fc222f43d18429036a2c4c58c8af3078606dc3268c3d143a5c3c56386f7016906de58c8b13085a0ac43118b112e262c3a0dac059024e0a843a180dd0f06009c0d8842b00c210b4996881926161fc40da81b9039e06dc2a08d4915f2146c57b41cf80b20a843a180dd0f06009c2158061085a4cb440c81ed06e60dc452541bb95e210b42148c0d10922b1437b86fd233a2ba20dbd15b22463d4c003908a836b0184150874301ba1e0c013842b085a4cb440c8b0d15f607b41b88ab6824f0164150874301ba1e0c030889119461eac3d781b5024e2d4c5a88ae5169a345c61d4127836a018402c82a10e86328c3d7842b01ba1e0c2168027265a20640d887eb243e049c0db8ae103da0e0c5594127836a06e40da806100b20a843a18ca30f5e1eac21580dd0f0610b4013932d103206c43f5921f1122127c00c802301aa072409385af03da2e7c81c8a6314ca297c5288355181d06de0da81b900c20164150874319461ebc3d5878d085603743c1842d004e4cb440c81b10fd6487c4488019003e008c1ee81b710c21bdc99a80d5037616bc0f6864914c6299452f8a4f05c65c5a0ddc0610fd60f7443082a10e86009c24c81cd050a1f941c082d0836f06d4030805905421d0c65187af0f5610ac06e8783085a009c996881903621fac90f88910b6a165c00c802301aa06dc2d78177127506de5318a6514be296c19c8663181e0c1c4c541b580c20164150874319461ebc3d5878d085603743c1842d004e4cb440c81b10fd6487c4488b0d16262c545848b0f15ba198c1998c3b0a6252fc4fb8a010dee48bc4d981b50b2e46ac52941b5885610a44309437063e29c428c94f516150376013806101ba073c0ad41b1804e0184996882e83572bb41c18abe83530ce42858100833f0ef41db8b0482b725545868b15110a2c4a095ca8f00b628ba06ec3ad1a0a2c32067c2b3057a2af205bc6f70dfa02d68ce8b10815f1f1c0138061025e06ec6518885111206d202ec3970e3a554c29886f280b3009c0308019004601640fc81cd015e218c02e878d0f5a20943d587a30f5e4d4441083970b5e289452c8a5f14ca293c05b8ff31ff2182429d405d819e009c02c81f9039a39b40308ca3015e127c216842b004602d45298a2514d2056c40c882f0f1620f43f0812b2072150419b8a69093e12642db8a5b0a4e03742cc81b703da420c02e86e92135056e24f84990f8a4b8c73b859914b502d6057802700b207e40e68e6d00c202d41498e750732350c81c40b5885a10ac40c80b4819f02bc013805903f207347368061085a10ac52e81ab052602d60cf878a815f009c02c81f9039a39b4030849f085a10ac0118783026602bc5868a5d016a06ec651878b1a0a1fc4941812b152e40e415b8f16816b297401381cd00c2006401187ad0f461ebc9a881e506da16ba057c783004e01640e681f900c2006401180b502b6033c05787a30f5e07d409740af90ee009c0998e6d00c206a465181b114d22cec69b80ae83631284249842d0856126416c834519461e2c994822b14d102d60138059039a07e40308d49145e294c00c8023019e2c242b880b51fed02be2b88ff680b3009c0308019004601641b680af0f5a20943d187af0f0604bc06a81e503ea))) (q (ReplayFast.packedGroup 6 0xe943c5807314d22b0c03683891c51022605b80af00ba016403088951152218c05a8b7315e2195c15e90cf1406495c53481af011102d6030805911520174067805d077a02d402e83bd016e0ce4057805900c222a44318429017203741f9895f13f60d3c86740dd835e298a05cc0b70f2a017419c80af10c61bf432b94be816b017405b8339015e016403088951152218c575865701ba02d43b487cd0172280a06ec339143e02e692b815707e502de057805d00b2018444a88a51152218c5b78b77057a1bf41de80b715da02e458087e92ad226ea05cc05d00b2018445280b7112a2ddc05788a916de1bf415e8499094218b439087f105b62bb419683bd10c61284249842d085606ac55f83ed12be256c49a92ad232621245af87690f560b9c3c581dd1d1e3a6c84c8628816f01640308895114a2ddc05788a916de1bf402e82bd09321284316872110c6009c216842b08520b643d780b716021fc41d2878b0f8a0c547478ebd168e55d421e8b27270a5c7a05bc3bd0fd2212450f9257157e29941b88c14815f017402c8061112a22944548863015e2dbc5bb8b67057a0ac4326824500b2018445280af16ce1f0c216842b016e2bb416c87af0f1502de02c8061114a02bc5b387c300ba22a45b782bd112a2ddc431842d08560b8405b8b0105b620640d581ec816f0ef4216842913761fa44ad92ad2ae221248988ad4815f017402c8061112a22a4431842d085202bc5b28b7305620ef432680b715d6433c4fb89f914064ab449992570172037416d831915fe192c3f4958281bb018402c88a915d61f0c02e842d08561e2c3d58b5d23262af205cc05d00b2018444a88a916e60ef443180270fc21fc44248aff0dee26ec2a18194816f018402c88a9112a0ac4326805d16e60ef43e1833910c6009c216842b08520b643d7878b0fc21fc440b8aff017227dc50192ad24ae212405b86f7233a042a05cc7cd0f2647c459a40b787da0dcc53140af80ba0164030889510c602bc05b80b901ba049c0978af1077a04cc5738c0f02af06bc52741338d0213c2097c7c3025e049c02e806110c610b421590cf1406495c4dd81330f561a043a1878b0fe22bd402f8a8c8267218c09780dd00ba05bca6c8383070a292a097c0dd024e017443185430d061bdc19c812f0f2a52fa097cae70f2252fa093c2bd00b9037602e806100b222a4067805900c2225402e87c30f5e10b421582d90f161fc40cf833910c603744fb8a03255a495c1f987c30f5e10b421582d90f1606bc0d981a70fc229a45128a47181a0d0c07091cb1499044e1528a24821f009c2b740dd80c21f0c3d7842d08560b643c5881700ba0ce443197250f9a1e4c8f88b310d021a0c58d805f152502e6057805d06720164030889510c62dac15e83bd01ba0fcc4af89fb0f9a1e4c0698b32816f02bc02e833900b2018444a88a910c60ac45b582bd077a02dc57487af0172280c92b83f301bb06bc53040b990c610b4b9287cd16b61e4c3118b33104e352205bc3391a620e1453040af80b2018444a88a90c9a19bc158843280bb016403088a51152009c5898b1500ba193432b8671194d0176013886300c201644548b13112a2c6402e88a5162a0374216842b01721e2c3f88af3016e286c4fd8817015e1ca40ba8d468173009c02c8061114a2c544548b1310c61eb43d587af16122c3c56e8c3b13fe26e405c8b11155e07ac8d140b990c6009c02c8061114a2c544548b130f5e2b743d58b0f187627e449987ad1612043c54781e92a3a02e4529410f80c2016445488950562009c4318b131632229458a87af15ba1eac58783330cc61eb4584878d00ba0374417842b085a206424980190a861a3c37b8b07085e01d45579103297d037616c82db15ba2bcc1998795016e286c4fd87ed0f9a193432b8ca6816f1fa41e1842d0852303442480b7158d0176013805900c2225458c88a91626128424c87c3296e2c4437e8eb700ba3b9c76f802700c213a4057cd4916110176013805900c2225458c88a916261f0c58886fd0f8a2c2c24c84a1296e229458a85871612147c76f4059804e0184093805d0f06016445180af16290166030805900ba1e0c40b8823004e10b400c842b265a1e2c75083e705424b9c08740af804e049c02e878300c2016440b8823161a127c216842b09320584449878b0f8a4b8c5858157037501760578027024e0164030842d0856218c099809501ba058440f8113025e2c543f58ca328b249843d687af158e2c3c584805d15ba10bc583815b03462a3c33581e9180d068e093802710c6025403080dd02c2044c0978ca30f5a2c242168059026610ac40f87eb24c22c3c2178b070f5e2b7458a805d28b22b1c0578429252e1a845888c9f043251744fb89c128ca1bdc3ae415b961e2c54216842905420aac54792970d422c443af8c9f0bda086437b863328b9044e06e8863022503764318095015e049c0138b1301ba3b3c39f83e68227009c0938112815f049c02c802700c21284249842d0932209c4168783012a02bc0998b151e1231d40b083e719820652093c12710c6009c03081b103460584736932502b5068e0308059093e124c2c687ad004e049c4318ca301ba04bc941880f03460574684412780b20184216842b0f0620ac4118817024e06a4651878b036207b424f849925c61efc3e2856b036a) (q (ReplayFast.packedGroup 6 0x5749e441b9851e02d49e241b5884606d20dbc1e72d0106d64a191c12e6506ce0b995ca836305544b84079ae5601e20d7c6c301bd02e635e9559017106b618782f883571d6c4ee41a98d860a1496d41a783aa02e20d1c82719922f420cfc6bd05fe5bf20cec28523de2e7c39141958c4a53120bad527238505be3aa937a82bb1b1406d415b8d7a4b820acd703266904be09790ef07ca07b2095c3612a55038e26780e30255050e17284eb0285055e1728000828703e4000413389725892097c3e103d904ae26794b7239e035a094c8290eaa1bc2093c06920f5006600c8bc2824700645cc40eb803203aa090c01911c903be00c80ee82270064091410f8032247a085c01929ed040600c930e81c70064a3440df8032510206ec0190ac5036e00c91d481af006425240d586ba0a5412c400f801e122c36d81f081a713bc2bd40cf807a050a062c99b11ea000205fc29905fe4f2a05cc6bd142102de00c9642816b1f0ca6e40af8ab2508a04ad547207102260aa899280eb0d8483e40738936021a036c2210d064932030c01914290176806805d21b213b4807405d89d213ac8044001818a000405f40598abe569a013c0192806579c925402586820804af740239b9a5a446cc401f86c2581c12e40118b763d740088f4e8033018402c805d00da006468095df250602dc0ae80da803302bc013805d012a1e0c17a808900320d5c43880b5166d006605782f500ba124c00c806100b201d4039806d02c210b4012842b003e008c3e091a928b20e846518d2d103e1ebc5cf80d5017229cc564844b03ee2bd205cc05900da0e840309459235202bc02e8095019e022617a806d02c201843d58ca3033a022203ac2f500ea06745934075815e0bd4013805d012a1e0c43880b900ea0d5a05cc027067202bc17a806d02c2017402c80610fd646a4a2c83a11946514494280b90c9a17942cb80d3015e017404a80cf885209d4067807d27c5033e057805d0552025205cc0b9045e033c17a805d00da01843f5928502c2328c02c94512352089c2f280af004e0ce42cb8c6d01a72c6c58e94d314e502e6067806d00ba01843f5928502c2328c17a884b0d561dcc05c90be819f01b4030842d08521c447ed8be48173017403680610fd64a140b08ca30f5e05ba05bc0af033a2c6a044c02700ba02243c1407580da058403087ab194601d205acb27085e2d7a03ac075165502265938871165501d603680610f5601d434a81611946017c5534027804e018404487ad1612017404a87ab161e10bc2954089885211cc05a802700da017402c809500c22c1c05b8a8f0d2a022205bc0270a6902260448b0e816b5c7c0138075161e017404a805900c22c1c044c42f01a62c2203ac06d00c210b4657406d804e0224589806100da01d40448b6f016a017404a878310e22dcc65180cf07cd02d6326842d08521ddc3d580d703f9022603a806d0c9a017404a8783004e018421684290e822ab41f38ca303fa1eac94a847680eb01b4326805d012a01843d1971f18ea4aac65182eb07ee0ac4592865b164501b602e809500b2009c03080b500ea2c3c03681ad2bbe2c24517842f160e47cc080406d804e01b403a8add05aa02d4587808900ba02543c1805900c2128424c8aad162a1fac8d487b7066602bc5388b09085e2c1c62b8b0b01be262c28f859728ba49d442e89f7076a0f6c6299281127a2b1c3478215151d01d605a808900da017404a878300b2018444382bd07ce02dc8d48ca3015e1e8c59b8aed16be29f421782d5065a069c1dd8b2718ae2d1c3de80df017203745b3810b15aa2eb468c806100ba02541f38ca30f462d7c2178499003e01648d4808301c602ac03a410b84321bfc8fb407596be01843f5805d092600641ed885b00ea2afc9d086d11e5d038e03080592352017404a83e719461e8c53e8499003e020c7c5906f00fa2b541ed94430bbe428a06ec42d0852087a05cc08900ba1e0c443806100b201b405a80b72352025415e83e719461e8c53e8b5f15da126400f8083004e10b4214884b154607a485f86a7233e2b54168807d1f1502de02e878310ea025402c802700c22ab40d695df06ae29148f980e2816b022402e80950f06016401380610f5602d41f38ca3155a577c945812b10ea048205ac027057a0ad45574089804e2c4c030805900ba1e0c0448b6f10e22dcc8d48a7b0776069c3f5806d15d60cb40578b3518ae2d142b980df131651742cb8a032496217492b8aff07b60dbc08583ea815f056402c408980ba025402c8061035a577c51f808907e22c948f98d068113018402c95df147e01749458d0680db01743c18059004e018416c87af194601b45898b7310e233d45b7406d80c21ebc16c8ca300ba1e0c02c802719ea2ab202ec06100b222a445280af01121ebc09380b500ba02dc19c886300da0ef405c83f3035e06cc089810f0f26037437e94be81bb03741f941278c5a10b4326885108ee080431340b992b64ab44af89fb00ba0ef405b8339015e018402c88a910c61f343b4879310921bf409440b580ba018402c88a9019d01b602e80b70672016403088951152218c5b982bd00da02d4501925707e606bc53440b5816e02bc02c8061112a22a45b9865700ba0ce443187cd0f26034c59d406d80c202243d782d900ba016444a8493085a0064215819f0fe2) (ReplayFast.packedGroup 6 0x16c07582bb057a0a7410d8261011d06762f2827a82eb0094077805b0dda1e9431387d90be617c4188830f0c1503be02d84070dda57b442c81a10f4a0b02012d20b004903ae120819c80531ce48ba4025a41a00940fd80eb005220cc0ea86bd245609fc140943926e603bc0ba4029804a07ec075883303aa1af4915828128724f249b9802904ae4c34a9380ef047507ee30e8243231a46b4aec830c81d703ac012820903f6010c190840705c50c86b20928700b60c82104c0eb004a0c94203927118ba0822192c1fb004a016c1699249064349d415140eb804a00a431081d52bc248ac14087f11072101ca9080eb2bf50c666ce8ddb10e2377a14fc29f110a21cc62f42a3860a17941514025aa060092101d3f117163d12012c025040312d4ae74025a416016c1018201004a32c4ae9922a804b016c01289890dda17ec16e831922fa45dc7e38f5f225e18c402693f1006e117c9ad4319804a080c376805b0c4223fcb4883190dc2085a18cc47100b6041c18c87351eba0c760458fc48633376c6ef88651bb9080e905820284831cd43a090ec8407483416a805b059e55b40d081fb9f8e022c7af4025a416576c012847b08a103be71b808b1c95009637686192bb60094100805b03f6480c1fe80ee83f7483437686192bb6016c012840d07fa015423d845528de0b32012c0250f7e1f040fd4025a41a1bb430c95db0402016c169802501de07b407183d3059d0806905920d0dda482c203820304020eca101c4070e3107ee0d08ed881df07ec12091970476080c0778bfe861b4b54104804324c50c2eb18898c811312bc04440a7897e029a184d49f0a0d0ba603482e885b7005416d42d5a3d20b52159c88105650ac625682b0836312c40d841eb895e07aa17ac46505e9079630c81e4860f12a4543430382c21b8a17fc03d21590bf6235894a85d3108417442f5805a184a179c0670b910bae258892c81d703ac0cc42e790e2348a171d5e1196653ba16ecd0f1e9d0ade1f182b685b7138c16d42c191fe0b0216dc0ef0a310b5692891f504110b1e16a82c72236423a15dcdf9057637ea16ad36b212d0b1e2e785c721190b0e0458fbc85834a2c16942bda1ca171c873427b860a0ad20cbd61f032e363202dc05b241609ea15dc8651bf90aa615481ec84f709ec02d93c124190ade6ba8d6506f636aa15acbd3056a37fc4438da4856b220443f88791b450ace433887f1b4d0ac601b929c855f00849bc419da1d206747ac42ad81323d7a152c2a503d90aa61548f5502a63c02154c155029e4092152cb831abe3d5210bc2171eb1086e7aa821b1ead0a8eb428e131bf221c46d0429f988621b462340e381c633f41b18d6706ee35da0d0cdaf05ba36a40d088791b6109ee81b805a84af1884100926305a5038e1ef8d6319f9016e9e7827b00b63d3c14a805b04f63d3c687827b00b6095c75d8eb9278a038a12bc05b04f63d3c12b82958132438212bc05b04f63d3c02d82571a1d09ee14a920d2d1609ea14cd0e521aa5a5c871429584f60a649af427b84f6132c3a682850fca1904af24293823e001403f427bac92483213acf591ea61f247af40d38952034a133cbcb2abd023e0478f9081a74db44ce80d2833b023c7e040bf84e60d4c0f7406d82a6561202dc06d033a016c05f823880b710ec036805b04af51f42fb956280db0674036823d80c208f47cc406d833a01b417b41d184d60742128cc671f59092e02182f3020652ba111d59f1ea50676111819c83a738dc04c8e88833b067402d843b03a508ae2a882b883a3180c256844680b708ac036805b0456038e7e682f680b74f3c35b822b0e920a843a181d100b619340718ef0848b1364b51423d813a3e1211ccbed013a26f2115c2230339089e135962e80b7016c905807b206e483202dd3cf00b6087603d82f680b7016c3a4821d050a5262112c569260d087603d819da79e4832036d72b25910186049809120ed016e9e7807b05ee319c030923703da2e2c0368f5500b606743fc8f571ea607ceb4b938d2d45067621d819c81872594b4b8f5280b73cac01e804d09823c040a984ef05ca11849d882d712da25944b5805b122e470447b8443018618b400581f30bf64524acd406d843a48da030c07b05ee48dc1508743087601b421d8060843b01ec32686dc81c71b747d6406d8abe4ceca9384b50e9a1adc14293c9279631245e6861b0c2a07641b380e30f8601b49e1832883a3134ca5b93c4833b1d34142819d23de2e7c2b6823d044a4522030c4b50e9a1adcb1281d1050a087430d861500c22f348f780e3050a0896ba2806d0595088e35b93b3003a5a9a110c4b506021ed44168592843f12d403b40b9896a4b2400b80b8843b1d2424d94b90e9212d435b81010e4a1b1431b421b8b8e3d7a10bc0ab225108562e289868427138406b420f89d20ae20ffc90726f907f60f6812f2d3e41da092c01b024907e6b8390e9046a42820fbc40703aa0a0cadd8fd71ca2095c120849d274907d60e481cd17b20b3a090c12117ed07c625a95d083d71544b5741e78aa60b320f2c6b90bf1078e3aa950281c70a148f780e32e51074e3a682851d8e47bc16785f707fa104c3f28723099e1fdc42e41cf814204e406141b7836e3dd20ddd2a526e506e63a881b8810b584cab18283003a0b3c0428081080e576c0b9934e82bb))))) (q (q (q (ReplayFast.packedGroup 6 0x179c01485cf00b604f40ba873501de04c47aa921b26de217c7888135188d04c62e7886300b6052c90d936f10be416c0988c468297173c431805b0296486c42f8c4681df0a843a188630bce173c02d921b10be0a2c71b8f591de2059463f80ef032105d602d8132827b210c099c0971eb904be01288630bce00a42e7805b225a4494421812f0972504c3b79017028e311a097c0971e8900a6012886300b64254421812f096a00a483b8739244a07b420d81fd1b5a217c9d587f324ea0c3c15b95e12dc500a6012886300b64254421812f026605d425a8028826704bc912813302ea218c02d9095096a1dbc421813d02fb218c2f4413da3fe12d49048ff503da04f48384133826604ba0bac5cb211504ce02d90950e6a424405c81db21121334099413d82ea58b2099ce711cda0572097c05b212a210c43182c70bce04bc83b8739018637f40e081fc825f4f3c02d90950172076c4f1908881730a2c78f40b38fe621643fa80d68157106c0978da0811f051c047402980b61dbcad64025805200949e78f57010a02648734029817202ac25a822100521ce41508843004a218c02d8e952cae240cb4780ad2806316c09981ed07c636b413483cb082e35cc1a4813d174202cc780413d83da016c13282248267503c0f8877b09fa1ec49f440b9815612d411080290e72218c02d813d244a07b40d3813301560094110884300521ce40f680b91ea6172c6fe81bf048104ce42f93ab2d22216493a830f026502ae05593cf040502ae01480ab03da0f8c09e82210e72210c012886300b605f474a821b0bca030a0bec739108605f49e78f5482fb07b42e3954f144226644b882a528263832055c13d0052088401293cf10c6086c39c8843015504f604c802882671dc491d82b680530094099821704f6085c09980290442210c012886300b648940f6813d12065a3c8059403029e316a09ec221042e411486a84ad004a00a4099813d244a07b425a805b10c6210c0d390a12a6e237c90286bd21c2147419a85fb0dd649d411d413d9086218c02d84cd244a07b406d855d0abe2164822813d18b504ce10b8261042e435487280290442210c431805b026607b40aa80eb21425784a018c5a8267085c15e80290442210c01288630157016c35e80d510be02aa014c02502fa0a64012822104a205f412b92250e86210c431805b042e3a24014829d0abe595c0b9968f06d20d9ca938015015a04cca8f821125a90a7687084ad00ca07b425a8421098641140d38557027a428401a88db2382250c37c90e327fa10fa14cc08504f73ccc74a80b884af58c4266874300b6021401486bd01b61b140d8c2ed277905f6012822102fa0214872854b21c20eac871417d804a218c02d81b104ae217cab6817d254506c601281b1010a09869e78f32836307b4012808521ca06c44cd92050531095e11087350e8600949e7827b04c23ccc12b8f5884f71d0c15e85c704ae458a130c0252c621d0c110884310c6278c0fd90e5208a04fc2f28c4684af58acb194251804a021486a41bfa332316c0df8dad0712352a120d4d508e6377a11dc4732976377a112c76f1a95088602d82210132088e9e78f5c8443009402d808521d9085e042802484133efc0f7c09321cd070642f956d2b7104ce2af81ed2142016c97796510442402ca01814f05ca300a078c5fb026500969e78024818737f4b488da0804b48349e78024815717946fe408f8a960c1a012c0ab1eae016c7ae88431c6e3d1443182a10e86009404780c303da12d407881c11ea611ac35e93c902ba1bc430a861b0d8a135440d878b09e64f44222876f1856348c1c4838f1b3e55dc6b641c190c60a843a18025011e016c06180ab01e23d5c7ae88431e8a3cac0f684b51e020b9435e93c90ede1bc430d83011ea6172c2768d710b0e35ba0bac2f926120cfcb4240f19eae016c7ae88431e8a3cac25a88631eb203c43018735046a11b47058cf12dc2377a055c25102ea1934055808b2d3905d6227886305421d0c012808f00b6030c0f6825102ea070413584b501e207bcb0f821683df210c39a8d4a8383016c18e417580b6218c1508743004a023c25a80f1218642f485f88430e6a42e43e48e1523d25892078c7f310b249d4b6f40c390c620ccaac84072c6e1fcc9bd81a0815355b40f7408f8406218c1508743004a016c1288421011e086c7aa8ef11eba3d5c2a584c7108608240f681752d221034a0880c32382260449485a50b423f840af85031e2202a46a58d73071e316a054c3fd081a3bc402484c71c6e0a843a186f9044625a416682dd04fe015419480a901e2070408182a9188d05d62108ef11eae3d542a58f5d03da20244218049098e218c10d8719059e09ccab68281033a3c4406188e723822604494807f0b42057c281817504473d540f688091de201242638e3705421d0c39a86f91eb258ac8c780a912d20b7402a80f102060aa411142099de2012471b805b1eba0a843a1949904e6067478881fb81de520c9939624833b131c0b48fe111de01fa047c44f0586094443182a10e86009402d923301d607b420394992ada0674326808f0545067604582512d3a02aa0bacdad1a96385c1c193ad1ae5030e0618f5481df08941c940eb84d64732047c08f24925762047d3cf011d00a6120802921d1023e012805b01de05d40ce96910bca) (q (ReplayFast.packedGroup 6 0x56c146429f8bea035a14ec32723310a6631d84cb271e52cc289429381f64682148c17328aa4eec1b3849b0e2d0a3635e828d093657c4b7d96572a4e0054145419f8972067a146d5e12456036c1e993cc8517578491592d529de2e941e993a884fb463c0d5427b80ce1acc8888fe084d318e4a9240ad904e1d64ae74059adb202b42ef87f9096a016469e95d484cf163c81d96fa83771af425a855923a24f7c95e84f3103606ea132c26d2c71063e9a7836b238e57b4af8412388b21a1c2294113899a044c8cc410f808648aca7782f1021d02be25b92bd28c2177c2ac84cf25c6048c057818e84c713b407d82d681bf11ec27c8db4815f12dc06f86bf099651842ef92bd04fa048c28680ae83ef07dc9a9403384e200ca0aec75702b909863ab84071f5620ccb1583b30612490212bc7570bc62f44209932c84a3101c153424981f62422120c5e1280508ee050813905ca4d12114d54703d9089623c85e50a45007e0b9801e844305cc1084199880e0d84b2683a90f5e066210fc3610d7a0e4cae5825b09360c9c00e936284373e3410d9478833320d436381988437126c228421780d25c6a00fc283003d08461419563041b0074040412ba472202c40093ea803f04ac251801e84131f5410641ff8eae0212094c6bd02510696050803b0aa204d4069936d19ae069491341fd901a12a4304939703fa25b424696588013218c3a7800883fb12a4a46939683e30f2c1e795f283834bdc9a641bf8aae05a414941a786024c2417c833f0ee222e20ccd47f27a9064690396b282fb1d9c02d8764827b04f4b5e40cf88be033a093c12709ca45520bcc40507f20ca209ec53d0179049e09384eb09de448a093d02309d2405a02fc80d08461544093894312e6265c02f413382ee0722061c13d2b2501de9c6953e80130024875800909fe002403b907701223e6203bc077001243bc0618132829723d452a40c3a1aa02ec0188f9921c611ac0a5817923fe030a0bcd2fb214247644b290e309561084872854b0b8a13a449482050d961b340388d29007e13e20a5d0d521c611ac01881ed02964c14872400b92d6474c47b800b0181052e2a5880d029504ce004816721a900ce01988dc80130024982813282eb178c415840b039248fc45d83dd03310596982920c828b12f488796a2801300248958009049104062659688801304cc97d8165028a44940998077215e04042bb8e9520a201a43268263095e152c8978ea11d4a3a7c7518913225a5d0435981750986002488e85fd0c0e13349dc919900a659f41488179274a4b4c19587d5275e170c3878841108e22dc3fe9431084a2ecc5b641758d6612bcb8d912282cb05145ca4101849a189408041458176381405d823d00ee02ec099814501263f1c018854b01763eecb4b846b09d217144b5820523b61ff440681ed2a8e2f547bd96bd1ee1058e146899d2761051603b80bb01263f1c7c8823104c602ec7c886090062152c255814503da102c7dd846b09d2171417f820505c21ff41d9414581763e440a28fba829713a42e2820482931174a4b414589d24e5c4ce80ee827b22fc1e888b4820344a4857873d020104ce0b3813181323d12097d1f91f0d04360ff8a5482031804a6440f187521912077c54b095e1714406857881d729544d0948e801f05145bd40098e6608c4017800f0011030e2f1840b105648fc0e688bf06a20432055c4d3020100268df94070012275a046c02105b501de89380bb0411017e0f5852f0b0100a64d085808047017c10f8023004a218c02d82c70bce017c25c876f0052449c8b09413204e051c27780f710c6310414f8c2f101e2dfa02fc0230052025c7ab4029804a423c011c023043e00a401282388053008c25a807700460094014805f0156157c02d8133011a004426680da811b12d4431805b108602340f685cf029217a43b78c468157023402d81ed0266076c42183e5096a173c431817d00b61dbc6d394ed18fe058c9c5905680bf00a4011802510c617a402f408f8a0618b422b405f80b602340f6813310860f9425a85cf10c61dbc6d3808f00be3bc2047c5cf0292311a046d30510c6016c2e78175108617a425a88630ede20ccb1a9629027a162c70187b110f20acc70084030fb5008e01485cf004a218c02d85e7011e07b41f280230156106c04688091b4a49d46d38843013a43b2046d1670e724392011c12f0052023c0f683e5004a218c2f385cf00b6023425c876f0046459c4218da70b463ef402fc16504ce31fa011c86300b612e43b7842103da0f942e784a90a9605344b8899701d6210c26180c316ae250c35886f90df61bbc6fb8d5d045257141fa8cdd00be008a075c05b0122168c7e2408d825e00a404781ed004a080c04680971ea9023604684c31086173c02d854b029a25c44cb89810b4a057c0b2921d012e4e2c008408d80b6459c7ae80eb218602349cc8fc4811f009443185e70052173c02d80ef026203c442184c3029612e4a09876f1bfa2d5c39c90e5011e402a0a5c02501de08e2078c5cf00b6459c87693370a96016ca09902d028e03c406941318b9e218c86a912d0e720fa442180c281df009443185e70052173c02d80ef027a210c89680971eba504c098413d90c6030c6fe83df24ea55b415a8c0b059503be9e780ee8263016c8b3902d236243f2077c02510c6) (ReplayFast.packedGroup 6 0x20ac0ba80b1117500967198e370eae2f4401240c183da3cac0178f5b0182178c08140c19eb607b479580c102073d7c0268f4481833cac0f68f5b04da1acc7ab86f708261d6c7a28b93084247647d489650ffa5b1c45d8f1101634eac81e4055a41a02c40518243270e015402187f90bbe075413380cb040d015602182430bbe522c7198f531c6e07140e68dd7079e05ec19482af1d02030402a822c818311cc4e285228163177ca458e331c6e02c42039529039248fc0c08a17231e393a058cf2b0bbe522c7a280310ab238cc71b81ed0162040c0608f5f009a3d6c25a87572b4e1644279881b174503062ef84130eb607240c096b1142d02c60f68f2b0bbe522c7a280310ab238cc7a98e37038a50540bd8f5f009a3d6c25a95a70dae26c40b28473253e148a026c60904da2e02005c03d1ea63c04016920d1de2131c71b804d1eae002c12193db1e8a3d6c67f842109da1acc825896d12ca279c4c296211e224e1c7af88430b961cc498d8273016209440f640b18e62201c30b888e80173d5c780802d01f6131c0338e371e563d1421084ed001607b41308f5b19fe1acc30484310aae02c2005cf45001603043ab8025804a3d7a060c00b1c66095a005c2e51eb633fc30491d904da002a058c2511e21023e0248fe1033a269c13988d3128a018a026c03d1ea63c0407d802d241a3bc402484c700ce013412193db1e8a3d6c67f842109da1acc9da896512d6239c4a188f700ee3c4405094c3017a07b408b95b522a501de2ef85592a4e05dcb7c404d9ea63c047788f451e56177c01680fb0092019c71b842109da01340f6840704c204cc7ad8f1123b202844b2896b12de230447b88d901820784031404d89da013447b896b2b1a4ed47ad84a70eae23dc4b59323086d013617281cf04fe3c4201ec08f009a02c48ff920d1e3e38dc7788f531eb23d14234803d1e560454788847b00ee12d40de8f5f04ea0b5439a8ddb03ce3d5c26485590221079e37b88430b9605a46f08dcb1f2e31e20b2c4c90ab2035a03bc04908423d6c67f86b30e5e17fc8f2896d12ca259c96196c71ca63d5c3fe84c900ee4af41398497245100f68ff8f531eb23d1423484c700ce00f43018165096a06f47af82750e6a012411a867b139a272c4e88967130223649c4843700c611fc27385210a66474479e8f5682cb180c01e842123fe38dc7ad8cff0d6618bc8ec826d12da25940f692c3128609442038e531e221ff42ab83b31eae177cb6e8119819654a2047c08f054205946e7408f809a023c08c411f87220e5413141199eaa4f3c892915522c611a409391650bfe02b606f92fb0c49023e98286f71e023ccc78f8ef11ea63d6426381e7096a012407d802d08de28347ab808f015a3c442af933b1ebe09d442185cb023208d479582d508f63554ab68de08233210c39a804900c6235c4f388c5130a4d3433d888d0d6217eca0b40ad8aae05a48db8118811f3d647a9846f009212d4263827300fa02b49e5922b1ebe007479587351086172c11a806311ae233c4f3898108f6023a08cc0a10232047c09c83532bea07b20f3cef11eb23d4c78f8f331e021bdc7ad872f009203ec016846f03ce177c2f18f570eba3d7c13a884305823cac119847b135d08ce7ab8f5f108609d437b82732a1a0b549d58e1483cf3d647a98f01005a03ec77880491eb6131c78f82331eae079c1248f110abe549cb7c815f00fe0af42768f44857b11bc39786b311da23ac4f388d313064c6c38680630cbe15142cc854684933c7c77884c700921cbc35980a10aae05a403f88e911da24144b389e70232047c8f2934d02720d4c89781ed082620ac1d741e79eb23d4c2378f01005a03ec77880491eb61bdc13981e700c623444b391e51e8908ce7ac846f005a03ec77880491eb61cbc78f86f709923d148f2896f12ce236403b806304e6079e11781e680ef131c47489df00fe4c6c0af88412dad013602680771b9e0a845fe411186064af2026c04d00ee02c69ca8f54809b01dc8ff80b10dee3c7c7998ef11ea63d647a7804d08c618c4883897312f2259c46281111e8a11c41198f2b008606f42e6827505aa3762119c0310c62118c33b82350c06242439a8679086e03d49334111a3fe3d3c7ac8f5308c63bc4026910712e6259c7ad91e5057901de1248077058e0b0c08880931f6d044690582cd1f06024c7b98fd11f9204447c9803b0e6e18c411942cd81263eba163d305298d08ce3018233139e10da161d4c7049301dc16182c722820b1c7aa920b22aa458c812824921750b1e9e78f4f279e3ccc7ac86312c8a1bdc7788f011ea611c4a9f84ed007625cc4b384370bf6180c79589a904ea0b546ec862b2cb64f2a161c077279e3d1203bc077228201dc8b182c300ee1bdc31884f91f06459423881270bfe36d4a978db680ef0b0c98296471de23c047a98cff1eb23d3c03b93b485870af489242c1846a180403197010cf508ee07d823a857b4c147a2416f8d5205bc35542bb8eb22772047d52d011d08b60ec822c83eb104c4ee932d03e90ade25a80ac84ff177cb6c8177013e56fc0e2408f8e16023c2d3422d8c7e09fc116427b8aae09ea15ac26d09de054c0fe41a589de06920d7c4b7035d0ace41385e30b1504961b083a88107101cb26407580ea05cc1b0849b024a020a153c50d17fd0a8e01f940c851b))) (q (ReplayFast.packedGroup 6 0x67601c807b033601ac01e856b098e019c038912b272a005435984af202e13e497484eb20a2154452a813b11e2295c4a1419984da01ec0cd806b007a15ac80b84f909d6054c5ef40839ffe29548204039833601ec0458038807713a40ab8fff208200ec041405f895e017a0a2c423028905ee01693fa818b12ac062414382a6050a0b7c2df05210576235826282af09b40fe413da9220572096c05b0011047e26281be8163178c058411b890a05ea088c4b50565037617d81f6819f165c01140b18eaa068a051c737019d00e6049803881071acc27484a90842131c033855105d204ec0508157128623ec4cb813c807300e43a180b101063ccc08884c700ce3d14b4b896b11ee2594018846b09d210842b582031c6e090c24080a30ff205dc2b293211e0213e415480fb29fe098c88482e1025a1c141b4964a81473c442a88a5512863c0435886b301465becb0e8f5a810702c4799811108f6065c7a2969712ca239c4b692c300921bdc2649533006213a47ac856b040638dc26380831eb64f2c35e95e104e60a0403f815f022a1fe41348f11054a4c4c5cf8551057203742e18c2c822b3d14b4b896f11b225ac8ed88f7006213a42b582031e0213e407d8a551a26018c788822f043e0aec0f682a91ebe047c08d40838842131c03386b30bfe250c72985510ffa2034788808303d902c608881151e66090c05881111e8a11cc7a7969712ca47042ca862d03321fe4788876b1eb6585430e816e83333d14b4b896b11ee13a42b58f0109f2295478893db1eb6090c2b59321035620ec8ef8dbc822b3d147a78f5928c604520abc4af05e504360b4810c801b12bc40681530b02265c4cd894311ea003405e40c58842131c03386b301890496359971a823717440cc40e38e6a0c6201cc03901163c7a05fca2303d902e625896f28073022c005d2351c6e044491880390016131c05f840701723d14101842109d25a5c4b2896b11ce46e44c091db01c63d5c2a585c5125215e43fe8f8d075e3c441a981690e0e06fa071c0e31e8a5a5c4b788d912d6476c4b288e709d211ac2038e331c6e131c37b87f909923c442a8921b02363d643ab81251ebe17442bc87fd2c6e0ebc9bd9403034104963ab84c9080e53e441485e10c2a186cb1b83af117622fc177923d0cfe0a9a08dc02f0092193411a847b00c654cc07993cb2b6e070a071cf452d2e25ac8ed8965238213a42358421080e012426380670dee3d3c239892f03e625a47ac8f570eae038c3fc8f110aa2250c2bc81b50e061ff46e48ddf04820eba05cc0392462044426380671eb612bc3598f45084211ac27496970c12259421893f70aa202e2071ce330b8617447af875b03e902fe7198e37098e07b40928f45040611ac274969712d6476c05f87f91eae152c2e29585042a15e41ca880902563d7c24a84132a4e4ffc686827d08f502feb4b896b23b6259427481ed00920a9478893830aa23d5cacf80bf0af61ff4404812b02be170c7af8c2d08261d645cf88bf2612038a05fc8e7237201fc05f811a82571ff440495cf0eb23d7a092c1ed1eb61acc406826d1e8a11ac7d440c5aaaa4e5a05ccf110ff23d5a01cc039017100d627584b1006a237c47a80fb02ad00e60458039001648347958111018a3c0409581248333160c23f857c82571d5c7198f4508d60672092cf0101f613ac0ab88f712d65a5c7a240c582223cac7808e351c6213ac07d8f5b0376101c35984af098e019c0628589264206641b08083024a3d5c3fe882524ee152c2e28343091e28cc26e84fa818b0db425780fb09d638c471a812b1e224c840928f5705c203149c1412b8d6612bc27584c714aa154447888f511f60bcc9b38cf91336109c21283c1025616020ddc6b3095e0aa40f6815704da0b9440688f911ea4b0c4ab899b0dbe0e7c1ce85810c0e17f41db85510a9a153c9f5835a807348340458038806b0aa401a81ec8073002c37b81111eb23cac78084eb0072012407d846f046a018c48488d11e9e4ae44798a551e2206ec7ad821f02af0aa40ab81ec837712bc30095912d02394c1368f5f0ffa07b4209964c833b3d1471b840703f6072c7884181ab521fe40dd417ba4a25674068400b8ad6022c0054033896600ca0bac46922fd05961389556801f07b400784b706021ebc3da95bc818f563491180c68267066c11e41178fba47b4986411588c654fa088c03d009b066c17b403d807a002c0888fbd211a38149ca9155204a4bec08a80fb005a012403390bb224a1084255846b00aa18244b6896512de4b0c46c8063045e06ac8b4804d2a265b4c0f681df0ffa101cb2688c10142416a08ad3cf22c904467aa800b80164c1478f400ba60a002a081d0e308d64352047c09321c5002e047800a816311942358f42811f3d4c2358f4480174c140054025804a5a8a02ac4ab28f500964bd88d905e9002e01e800b00aa48347a98ef1004a3d6c04780b11e8a10845c98f57098e3d4c71b86f70b86178c7af884304f63c4408a92ef1e9e11cc8fc8f97018314146e240b1804a3d6c7ab84c71ea638dc37b8f45172610849c38f5f1086172c13d8f11022a3d3c23989f2811f00947ad8f571de23cac06096d51e22023c2e185e31ebe3f844d289751e89023e77880251e560304b6a8f11080e00bc7ab86f72a5202c40798f5f0b96023a058c4070eb6) (q (ReplayFast.packedGroup 6 0x504c7998f4f005e08c47a2804b08ca5a5c27481f312ca25bc7ab91c111b21fe4b1180631e220a94293822a81b303640898f2a81b303640898f5481b30364089803b83da3c041548f45040600ea06cc1ed282658c47a280d902de3c4206cd69712d6476c0a0958529fa3d5a041c08301324282041c1ed017202fc135846b04ee055404140bf8132435205ccfbb22ba036405c80df22b602fc9828f53000e448a06fc0d901be422c04b965c81bf03649cc90b901b245744f1913f00964f3c7a99123095a4e040ff9158817303648ae80b9017f422c2d1816c817302e485c80d91d82037205cc0d90b4603648aa915d1ea6037c8ad816d211609bc35984b100ca0a0c4f195ff227e455ca98959922b2274c46d8f75017202fc8af40df81be025c84540df81b2457414180852c26278caff87590eae4eac083847922ae457c2f2830517b5036606c80bb2245036606c93cf1ea5036604c90e28127010c087804f0515023e2b2818880f3002c891800b00f201fe02d915a80f301e403586c90256001c0b3407980163d4c9ca805b00f6010403f808b00f2002c7a99159032e024c2ff90e3260a049c06f90370c4901e604580790016023a03cc0ad00f2133c00580d92d1644fa06cc4c108c24ec44b291c12a2e1992056c00b22aa002c9828f5280f3022c03c807f8016408a03cc0790016455a03cc09300f2002c06c807f01fe17fc2368f53024e02b203fcf3321ca43a4236816302ae01fa07fd3911eb103661f380790016455487180ff01b2055c82c40ffa2aa3b0422d94d50532015c07f85e518e6457c402817a82af05a499f40d982ae058c06c4157a7223d52048c00b0122422a03cc08b00f10526848942720ed01e6049800b0292438c25b80788293002c7a9407b8016448a020d15b0017002c020807b0116088a03dc041001644b4020800b22f201ec9ca814900f601040059167205a5a5c4b588f714aa418c97d954722ce40b40f682b521850526982807b808205c4005807b22f244b47ae80af800e4832020c05b0081020e27482b080935a8c8a340418092020c9c88040805313ac0148a54810701249ca8157010601240b8819d012606840f68199101a05d40579041056a3fa2057c743015e13e40f681492722402a0ccc743015e06620cec083009205c4049819d03434e4486a419d835e0664b4b896b11ee4e44990900b14aa41120ccd39121c905d62a881412b3d055e97d80488293281c41d9738822b049c0ab408380924e440418149022a01249c8812d03de00c4235809302e905ee27c81271bcd05d687290ef09d2201425d4115832e11ec024939125f604520a4d30500910456312824d03f2331435a91290c0242ba07fc7750a1d03d605c8089a3ba0222024c08b009101f60ba8be0809301ec9068f4508d63d6c7188e35206e0a1479591d912ca47040248f592d163d3c260814902f61992024c46b23b225bc46c896d118a18241508031009205c40cd864d046a11ec3128063198a354407f80f500fa04540cc86790cf6374c10c873b23ea46ec2098d9a833314e4296853f1b6a37049b88dc682f749747ab41718016024484a812b80f608f49c8821c823f1444ae18dd6822b587c23d86b50c4a31da086c80704ca40dc79540d9ab8e07b204fc5d302e101fe114904480c326c406b40398ad612c41988f5a801700e400580608073022c048803880770b940ae403980724f3c03f403980160434048809f0092002c03d803d272a41fcb4b896f11b225b4961846b006215ac08484f91fea03ec06c806308f608bc01c92fb20e100e601d82b5212e00e40f6410d8122424a04fc09100ff002c78f403b8c125a0201cc75b1ba1002e045803b0016482c01c4067a04e295482e4039a46a0124033803b0072131c37b800b24163d5c7a2854b0b8a07cc274846b00625a5c7a7820512ca1ff447391b92c3a11ecaf0922b06a609cc08f807f1e22057c10f8115243207b424a812a801700ec0cd807b279e002a033c19b00f6022c01e4041812643aa01dc03b25f601ec0cd803b00d600f402084a9084200e4033809f22da5a5c4b2896b27ee476c358939500e240ac00b806d021a096c0f6836120c1027e03d819b00d600f425484e9084200e403386b3013e07b40bd93f712ca5a5a0bdd0bd018a551cb0b409f895213a421086b3101a027c85e85c51511027e304939704da5aa2041c09321a9010601d912b00824bec8574041a72a01ec0cd806b007a00e48939017033204340f6954720a100ee03d8c67241a33fc210819b00f600e4235917f1eae00f47ad854b2d2e1acc4948964807300ec9e780388077024c0ce807b033600e4035803d007643aca75804103da101c0389395002a40ac97481cb20c10106020939520550106b4b896b11ee13a4374804120c2027c974403b80f6066c01c806b007a06742548421098e019c35980492d2e25944a1855100764e540cd806b007a5a5c4b788d912d623dc4b692c3006211acaa390451fd24bec20380fb0106018c1178235036e0b4c82f875b20c900ee01c939500f6066c01c806b007a067425484c700ce1084359969712ca250c2a4803b02ee4b7a020c15302f500ee0f6807b033600e4035803d033a12a4263806708421accb4b8965128615444b788d9006201242358e0d1fd2057401d80fb05c20104031822f2619) (ReplayFast.packedGroup 6 0x13a47788f7b00e63dc403ac46b052501ce0008f7b1f5a00347de80b900ea3e1400380731f8501d62a8950680e700047de8f7b027e15447d68037017213a40068073080e2f84235959f0c9a0ae43fe847b0b860ecc08c8c1c80e7000400680b903da3ef47bd813f0aa23eb42748be108d6567c32682b103a220241c5847b1f223f1c26f841323e2365a02ed20b1f21003600680011f7a02e47d6805d1ee201a47bd8f991f8a11ac9e78fc3051208a2034d69700cf488c52a405d800202e47e2800d1f323eb47de969712da4b0ca098fc327f200ce97d8f90801b4834000c0b9000200342d18ec522ce3d544f1914103b601740b7902500ce4594141801f2bfe07b48b082450065019e8a0822103b501768a081db1eaa00ac032905b00ba409409b80670142450402581db08460a0c35e95ff1186155c8b04067a2ca12cc359803b1fbe458202ed14103b63d548929375006a459201dc557028900d60398002801b00042d1800101720034024803b0069012678f816d1eb900ee4f18000807342540ed9088806b00d404b9088806b076c04b9094805b58c426696132ac64e2c5d280e7002e0f540c9831301c203b49d394e917fe0fd431587570dd9003601d8075001a007c7ef8039005a3c04788858901d63d5a016c08900ca585c4f1802d006a45b48a1806711e25a648b7403589d6523c4d1899b0296415a016d02d2056409c092901e801b01d401d800d2a023f7c1548039005a3c047ab96091e9d00b69a9802b055207b402e827102ca236c8e08081204e00d485e400d80760aa403a8fdf03da585c0248f011eb63d747888f5709d603ec01686b300d2130c006407580ea3f7c041408982a204fc7f44083880e0a0c042939913c608445d28fb912fa1d5c8fc949d2af60892040d6a32c7a407a03ac03b05523f7c4f180850eb21d5c96585e5020e11e460f405f81120592024d61703da0a0c9a989e3009245e48b790c30b8a03d2024c98900ca01248b6905d22861acc02f4049ac2e171403a844102be012203ad14701ea42d2024c08701021274a04403b85421d0c1018049080e01d401d817328aa0d7c14395e91da23a949ba8e36807700ec895912d1e8a1acc032828313c657fc88e971b224d00eeb4b89650506278caff961700763d6c7ae86b3010500ee210806526ea00ec8bc4075809201ce20380852732558c5d28fb90eae008400b949d290a093a024c0030506278caff94d5009205cc03993ba809326240f682a52c2e0124895912d1e8a414488e86b300ca017a024c4e900620ae4acf85c5101a45b2001d353010a584cab182110eae00740b9818e8003000c000908d013a4392000c0030172012400084fe809302e400180750003000483b80930212402c07c814709d613e45be4001813602540498001009213e42e981092d362e145cb85eb105202f409481e3094e12e47958f011e8a051c17e40bd832e11ec5c6409b813602560498ff5000241fc04c8f1f2d2e25ac47b8a550129024ea0982388003024c00084fe8127000403ac09d017641fa000c00120ee01d41fd8f33201607b490590a1028623dc4b5969721a901d600083fb00db504c7994049824e159a000c09d07f63c7c002920b03da3fd483882e502a613ac07d800111ee25acb4b907e800b0feca098f1e8007000c13b8f55279e02ec8924003800602e400280bb009244ac03690d5012601d47ae40939d2a4bec27c9017215e414407d84eb046204ec5be9543178901d603a8f01095e3c44034855114aa23c48dc969901264df2041cf111e9e085c7ab406d81764e547a24049800a01b201dd1c11312250c359804922d9001600180b9279e0014041803b1e023d14b4b896b11ee295499e8f108077020c9e78f4508d64f3c5ee8f5f1c6e092c0218e331eba578401d9605174a500c239861d0b0a045c2eb817901c5020e9e78f331e5608c404193cf1e0206cc7888a5511e223dc8dc88d526fa0bd4049c15f23323d3a041d3cf1e663cac1188e371c663d747a2846b0d7a2e9406a935901263d7c2e880831eae05fc0c581790385024e414840b224257a417792c68107165c42185e50e3e008c6e68fd919b9001600180b901324354081800503664112002d69712d6476c2748e8904aa04fc17595850b86439ca0d818b02fe01440bc81c8800702e400181ed000a01b605d80be80bf012c02f405d80d640ac01a90c0800b02ec892912d1e8a43548958e950a2a12bc406905113a6276403485510282476cb4c857f223a1714a7e9126800707b405c8003241601747aa80831e020aa40168f5509d603ec7a282032d2e11ac374815d12d625bc78882e111ee476c46c80bd00da00147ab806311c208bc009801d040d020e9058e371c663d747a2969712ca470401d80931e9e25dc2c2405d84ee017404c90ec80bb07b4041815509f20264081805d01b211cc60e40d9a016435408186e92a024112041c03b29aa524404c8e8921c2435404996970c3a25942ba8d1c8077010caa4963100a648ac087861d23d609e2001c1ed017200ec87691672186097c11880991eba3a54a099063205a0b9452a88f9122e000c2fd819e807707b405c808301b200ec85d8f2b216a3a54a09846520823ffc37490ae807703640f6803b1eaa43948a08e95282608c4232804b20b608ec812403b81fe4f3c01d40ff81b2)))) (q (q (ReplayFast.packedGroup 6 0x3bc0178013018a152c02d80370125013600981ed00520244077805b012640dc004c08b001202fc06380e6806f034c01b402981ce00a406a8013018a03bc02d809300be25ac8ed837f09d202b2014c029009a551c07380e3026a15449a580ac805304cc0f683e501de016c431856b1076066c04988050052038407b805917125384688405980b6024c1369037017900a60cd82f703da0f940a685d5033603bc02d8093100a218c2b5803f0052038c0528c451836179c2b281f127de539c0b580cc80530534077805b012607ac4cf8957206e1b0c1428259017a0d4c136839a8043152c07d4017835a069a009c01300b215ac019805b012602b4034808b0352024440285d1002e023c07140178ad600cc81b828500b6024c25780ad00ee07b476384072aba008400b81d905921d44038949d049e0254a42813f005101de05080ac80d3016400980ad054201dc2e1808f00d2038a047c01300b215ac019805b012602b43fc932101c207b40a9895101cd01de150801300b215ac0198077015e038c0bb9321011e4d1a057c0ad00d301a4906402980520382034d39500d101de02c80130ad600cc503807701c502860ba80e6805315440144077815a01dc034c0e100d2039a03bc2a1272a483202ac0550159017eb4b80ac80b3004c02c80050129016602f807700b2004c0508093056e022a050c05f00260284045405f854201ac02f40778026029a02cc01300b2029c0028013015a004c04a80770992026c0578093245602f4ad481ed0026119404f80eb0302038411380e6815f004c04a86c900be01f407340778026025408580ed0125016600980a70122001404a805f00b207b4ad480ae80b3004c14280d900ee0164057c0930143001c073405980260a1406c809f01d609cc0c080e1029e039c00980eb013e06040708a0d0136012c36e846100b219dcaeb863101c602f44b9936101425784482848d023901de39887350126283404d86dd01cd017e009920c800b029c00281af01b101760738093015e0252028c03108c24e4a020cf5d1e9e3d6c0208f58802753f4b5c803300a24b3400996b909a2062c962805e80a35ae414b80328027004ca488051002705fc2f096b72d72134407f80330ab2214c02e8013038e03941a185ee80270174268817f2d7200cc00985e125f203c45cf890300ed0176268817f2d7200cc2ac88530bc25adc208805c802705fcb5c8033002620ac20594cd173a559a02ec18b0bdd013e85080991e55004e027801300a31d0c75082a10175004e00980ff29fa57740bf85e12d6e1344a84404f81fe004c02784db2d7213dc02e9220809f004c07f94fd2bba05fc2f096b709a21ddca84401381fe05fc2f096b72d721344a0d801b0026014c028804f08e600cc4e28559254e4bf497c878910a62104090810301ba02ea081c5e12d7205fc88e912b225a3d1402080992252140486a875b041103fe2f0817f221a5ae401940fb8b8a083a02fc85b031a017a07cd32b04ba4b1c10640f5a69e0722076c0af01cd034e2e280ac810f036401e920c80bf0f6c043403d80be4f3c0494005814e01ac002819b0079001606a91ff0009017e37b803300be50cc05e405f805e03b404580f501f2038c02f8073a60a029a02fc0e101ce182402f82b50aa2069409d81ed01aa01cc06940f981ea03840739305014e0ad411440f58dee00fc973803281db1bdc07680ef8ad600ca076c09d00d600f2033c5d312a101560338054818f17fc8f2873d0321011eb188eba801f4c0c023400585ee001405380ed03ba038407b80c72a8e003a063c0b9000a029c07180e101da4f3c04980c7015903b605e809728660252002c0b901da001407040ed817213bc0a3856b01ee13e40848b7c801f042400740b9a0fe025c7a280e7013a168c86a400b801602e2000c00b00010036005800c81d7002c72540e780163eb2071c00b1ef503860058f7081b3002c7e240d580163e12062c00b1f7d02fe0058fc0817b002c7c840ad80163eea053c00b1f79027e0058e488137002c7da409580163bc2049c00b1f8502460058fc68117002c7cc40899086130c2e7891881070adc03c406d887210dc256845d1e9d001604080bb00da00147fa406d810202ec041809d00da402a041c08107f500ce00580328103168c7e6804900f7025c4f1803880e7170c03940798016016c019405fa622002e005808b01590106359872f014d005639c96528017022c0058f53279e010400592fb217201ec9ca801500be15ac0059157024e152c0624015812201c400a939500f64bec02f856b00164ba485c812720b2154406240738276028420381c9039a057c07982be80c343b487493812141017e005807922b9017625a84d102fe156414b92bd25ca4cec9168317096a13442ac806123a100ce019800d00023ef405c8fad272a3dc4b4b896b11ee2954aa38f7a8067003400080b903da3ef47d6805f1ee2054c02e8fc3022a00ca02ec15309520574172805c80bf3eb40f684e92d2e25ac8ed94131f86203407781751f7e3dec3fc809f1f0900de0aa805e801b0004778803700023ef47b884f9017200340a88fad09d22f84235864d08f6307201bc07300023bc490e80b900023ef400687f91f7e152c2e28fad006e13a45f0846b03e6193415c8fb508f6055410d81ec80e702e40008fbd1f5a) (q (ReplayFast.packedGroup 6 0x1af40034001800a278c000401b853a0012001c47b003d000600280110002155c00d800700b600cc06f8003218642d41d582b72189000e00280110002155c001800700b600cc06f80b9225a44a488e8909075603cca0a912e8003000c0009050800711ec003805b006612d400f80050006001c01a80188007001423d8003095a006c003805b01be01ac02292f5004200248168fff205224bc80f4021800612b4003805b0002418c82f9041125e415a00fc005099a53a4b1393b923320c9c14f400f801e425a00dc0052732001a00cc01f00090046002800700024174893800f211e016c06f8003001200d48134007800a001c01080131d92037485e8283004e01748b7800120ba000c00884b3003207b4a9b88e325861b042aa9170803300140088003000e00840098ec901ba42f4137915713c6450c2328283004e017420380190036288cabd86a122e21c7c68f82e71a19009e00280070042004c02e916f1d9200448b589e301ba450ca9890bc804302040024007800a001c040401f801e3f3401c4007800a00440018007009a007c2598065223a448c01d86b31f9a44b200fc0010022000c82c937520a1006e7e58004802344ac00192cf000a000c01e800120c200448b28ed1003611ac25682a107ce00ac03280132c660a6c8b6914722f226242ab804b028a14141d586b1272645ec27394cd0826178c14180f901ea163a00dc005007a000c15083e700020c54188830f20c20024815800f2126004c206935922da522c0e185570b86057c22089e3228d0046008801b0002418200dc013000600ac09f94eb007a00848b64019a9360012008d2cf0005003e04b8003800a168c002801100023c4402e8f5d0092004c7ab855700063d643ad8f5f009a003c7a74003800a000c02e8f5d00323cac7ad953113c63d3a00cc005006e006471b80dc8033001401b90370091004601b8005009a00647e68010803300140268f4f1ea6119402580031eb600047888e3705421d0c0098f570aae5a8c4bd88d905063f3406e8f5d00663cac1d5802f2a623d7c7ac84130bc60b441178247047e018c9639342800700049e78f110006004c7ab855700b63d740268f4f00321d640078f5e803300140428002801f0eac7a94003a79e000c0418f5e8007001402d82a1279e004478f80011e223d743a180031eae02240168f008007001402d80b70065000601b80030036006402d801100520014001801b006e006402d80111eba00040f6800f1ebe3c7c1f281871eae173c0118f95004e210c2f48da68033001401b80031e8a00647ac846d0036003c7af800103da01247ad873b0219000e01b80190006016c02f83590009000e0028019001e007c0b9828700061d7414193552bc9000e00280010006007e03d8004803700140b9931d2a02004c01b8019001e3d7c7ae8f57108608440204001ab8e001400d93050001006e002801f00360122014d199000900460088004803f007c002401bab8e001460c806b0019006600282a10e86006474a81b9001a001454f8019800a006c00c8039006e019a013c055000900660028053099a006c034800b003219cca7484590d0202e401b93c90051006601b801b001600643ab8029017100660028283000a009c266801b00ae01a4150874300b24a8c28993a3030a463c00c863f061601cc0378071017101ce0028069099a006c02b813c80df1e043ba800f29f620da00cc0050036015c1508743099a01649518185231e01a401b800b0abe02e40378071003200a2038c00f004e17a401b800b1c2212d4014406f8eea003c35387db06960b2a00dc00500d2157c0558005004e0a3c3a884d300d2003c24b872724960014a10801b266901a6002805d0001015e02b800480bb3f34002400f800a0a843a1800f00661d4c14780b5284a0b3a007c00500d2003c00580b9056e168c014400f800a0a843a18753051e02d4269805902b201a401380b9001e01bc7a98f5701fa11ac038851708e63d3c2828b8f266a16fc02e4071aa720012037c00500d2056405c8097001f001402d8f1f001e424a02fc0b9012e017a034c00502e6104c98e80010bc60722033c0970091017e1508f1f0292424a02ed687000901660028313063e060c5fb4057808e076c76a4055858a4ee2026c9e3000900f603f800a806f168c0024029800a01249ba92ce804f4dfc002400989da01d2002c0270026002400282f6804f015401480d9007a00240538027056e4832013c037015a039c23580550052036401e8095018a02444218023004e015c5f087570f92567423d8de0804f0024053802900aa009c05440378012029c02a84b5006e00a406c803d012a031402b80ad00b20384073906908d62f84048864d0f92210c08d847b009a378202cc0ad00ae00a406c803d012a039c23584ed17c2193423d913d1a25015e014808680ab00dc01480d9007a0172026c0b324ea01ba01bc02901b200f417b4029805202540048072805301ac90680e700b601f405640098012483400480950052039a004c009272a0382004c0e7001200dc0714009aa8e002201bc0ef00b60154049400981ce03bc02d809303da002406a80ad029a019a014c029012203bc02d8093013e03ac8bf8bcf284e116c04d8057017d0026077805b012607b401480910026013405e800901de00dc9c88094806f) (ReplayFast.packedGroup 5 0xf69ca801f00623d3c01bc00f00aa003200fc01f0082016425a80310006009a00fc01f272a00c498f401fa72a11ec02184b5003d00c60188037007a00649e78059017100f6018809d008d001e39b8006806f01bc018c0370066016c02c8031008601ac97d8f44806f47fc024803700fe016201bd1ff009a00c4009803709ce010c02d803d009e012c7ab8f110aae020a025c0130876016c4c4804b095a01442828099005d010e02c8048807b013499d8bdd0aba137a01bd1ff0092016483491ff00b2016c0448059096a164c40d843b0062010c009811f27a24f7c02d91ff00f61c6c8f386bb2a3e075c0f2820b04a61a2437740318096004c21d8037009a47fc030805900621184364805b08e600f404596a30a0a25cc4bd896711b2021403684e720d2034407995c300c635ac03e847f0aae10d40f4904080db004c21d805900b62624230803100960144a8a806d08fe38cc79580830c0602c47ac408580c20164364843b006e00f48ff808b0a0a11cc009805b1312012c16c808709ce5654065805108fe02142f180b10fba148a045c013269200ba043c06100b21b2401b803d096a016c8ff9069010e20cc2c980898a9201f2043c03700c2016483486c9007a12d48ff804d010a15242c99575020a3f72042c05900b601f603e80990107004c7ab8f5d07563d7a03ec013005e00ec1d5806880c300dc027d1ff009304c40204037809610ec0248475020e008403e8037009e42bc8948061282604c2030c1950109013e0258049006e016402d9413009e080c04c8f5901463d7201bc037008212a402c805b00c101fe364803c8093004c21d8033297611cc024807f00b6179418280592246449c28280831b7d021602c912a808f02e402c806f279e3c7a002c047000900060008294809f0004027406180020182041c12f00090206146800480ff0004096407d800207e203dc00103a501de000823880eb107c002407380024ff2038c673000901be00083fa80d30004877406785360012032c0b70009017eaa4800480bb5a3c0024059800a000405d4057acae001202ad3b30009014e9d28004809b240c002404989a60012022c00102f9010600090d48077000487640398002438a01bc00121c900d6000900a805f0004873402d800241da015c001208900a6000841a804f000487040218002093200cc0011e6500462668004801f014c0024007846e50f44bb4001800a001c02d8033016e001400380010eae021400380010eae016c01984b505421d0c02b801109461b1400786ea80230014003805b006612d401080d7099a0062007c00700021d5c008805b0066209c067800e8043))) (q (ReplayFast.packedGroup 4 0x8409c82e5177900569128201104e4f3c00a80290026006200ac82700b64f3c00f91c9061e48b4011800f0029008e9e78005104e0ab200fc00100b6007c4138023004a178c06187810ee2157427e8110804b4f3c03b4023803e209c25a9338803f01949e78019801e008c7af4017801a3d5c0128f4e802b07b400283e31eba005c00a8f56802f004c002809d1e3d0046b2a8016801f0264002400d80023c02004c237000b010402c805b0066010402c93cf0032000401a80050056002401c4005808201642af80050022036a002c55f008201649e7801900b600ec04b802d0026017402b802f2756023499d80691086010402c93cf003201cc0138097005a004c017803908e60302000c00500624e540008f4e800b001401b8742800b003c00680b900b2004400f8031000a1af406d803d0d8a01c40d8403d801e003405c80590037004400d80da801f003405c807900b10036006805b00b2013c00f800d0026003c08092c10636016c02c8031000a012401f806701d24e8c151400d806647fc021801f0026003c0088031000a00340b08123007a0c4c18f832300a500f625a93a30a265444109400d803e004c011800d00d21d0c058403780be00fc064400da8261c6ca09805b001a007c018800517a20ab200fc03d006200049ca801f006d) (q (ReplayFast.packedGroup 2 0x122000d3cf001e016c00580150002000c3aa8f5f00b63d743968005002601da002cf4f000a3d5c00b83ab2d460aac24681c08007000400a801b00e1000600084b5000500067ac8f4f08ce0024002809d002a016c25a8001008a38dc7ae800d1e3e209c00380130bc657542fd8f1102b602040f680111e56) (ReplayFast.packedGroup 0 0x200cc03a801d00a900060008059260a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39226 : (runProg 6 (evenMask 217) (s39226,get4 s39226 0) p39226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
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
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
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
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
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
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h40 h68 h78 h85 h86 h98 h104 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s39226 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3166,(R Z7208 u108 108),(R u1 Z5 1)⟩,⟨Z924,Z3863,Z924,Z924⟩,⟨Z1642,(R Z5117 u78 78),Z1642,Z1642⟩,⟨Z2554,Z5851,Z2554,Z2554⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3279,(R Z7447 u98 98),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1176 85),Z4252,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1876 37),Z5310,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2676,(R (R Z6372 u40 40) u104 104),Z2676,Z2676⟩⟩,⟨⟨Z588,Z3437,(R Z7693 u98 98),Z588⟩,⟨Z1358,Z4504,Z1358,Z1358⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z5444 u86 86),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2815,(R (R Z6909 u40 40) u104 104),Z2815,Z2815⟩⟩,⟨⟨Z760,Z3665,(R Z7822 u108 108),Z760⟩,⟨Z1510,(R Z4955 u86 86),Z1510,Z1510⟩,⟨Z2354,Z5677,Z2354,Z2354⟩,⟨(R u121 Z2940 121),Z7064,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3195,Z7259,(R u65 Z31 65)⟩,⟨(R u91 Z971 91),Z3888,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5151 u78 78),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2585,Z6040,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z411 1),Z3300,(R (R Z7504 u40 40) u104 104),(R u1 Z411 1)⟩,⟨Z1201,Z4303,Z1201,Z1201⟩,⟨(R u101 Z1899 101),Z5349,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2692,(R (R (R Z6538 u40 40) u98 98) u104 104),Z2692,Z2692⟩⟩,⟨⟨Z656,Z3512,(R Z7737 u98 98),Z656⟩,⟨(R u91 Z1389 91),Z4568,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2227,(R Z5471 u86 86),Z2227,Z2227⟩,⟨Z2853,Z6940,Z2853,Z2853⟩⟩,⟨⟨Z780,Z3749,Z780,Z780⟩,⟨Z1527,Z5053,Z1527,Z1527⟩,⟨Z2403,Z5734,Z2403,Z2403⟩,⟨(R u57 Z2956 57),Z7116,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3211,(R (R Z7312 u40 40) u104 104),(R u65 Z67 65)⟩,⟨Z1026,Z4112,Z1026,Z1026⟩,⟨Z1787,(R Z5174 u78 78),Z1787,Z1787⟩,⟨Z2639,Z6092,Z2639,Z2639⟩⟩,⟨⟨Z483,Z3317,(R (R Z7543 u40 40) u104 104),Z483⟩,⟨Z1232,(R Z4364 u86 86),Z1232,Z1232⟩,⟨(R u37 Z1971 37),Z5373,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2740 101),(R (R (R Z6604 u40 40) u104 104) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z681,Z3575,(R (R Z7770 u40 40) u104 104),Z681⟩,⟨(R u91 Z1422 91),Z4628,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2243,(R Z5496 u86 86),Z2243,Z2243⟩,⟨Z2877,Z6986,Z2877,Z2877⟩⟩,⟨⟨Z822,Z3784,Z822,Z822⟩,⟨(R u27 Z1565 27),(R Z5077 u78 78),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2434,Z5762,Z2434,Z2434⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7148 u40 40) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3263,(R (R Z7374 u40 40) u104 104),(R u4 Z161 4)⟩,⟨Z1107,(R Z4172 u78 78),Z1107,Z1107⟩,⟨(R u4 Z1822 4),(R Z5192 u78 78),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2657,(R (R Z6264 u40 40) u104 104),Z2657,Z2657⟩⟩,⟨⟨(R u91 Z544 91),Z3376,(R (R Z7652 u40 40) u104 104),(R u91 Z544 91)⟩,⟨Z1307,Z4436,Z1307,Z1307⟩,⟨(R u121 Z2102 121),Z5404,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2779,Z6656,Z2779,Z2779⟩⟩,⟨⟨Z726,Z3619,(R (R Z7803 u40 40) u104 104),Z726⟩,⟨(R u85 Z1481 85),Z4688,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2313 101),Z5587,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z2908 u104 104),(R Z7016 u108 108),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z885,Z3821,Z885,Z885⟩,⟨Z1620,(R (R Z5095 u78 78) u86 86),Z1620,Z1620⟩,⟨Z2471,Z5787,Z2471,Z2471⟩,⟨Z3105,Z7173,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3174,(R Z7228 u98 98),(R u1 Z13 1)⟩,⟨(R Z931 u86 86),Z3873,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1647,(R Z5129 u78 78),Z1647,Z1647⟩,⟨Z2560,Z5857,Z2560,Z2560⟩⟩,⟨⟨(R Z352 u69 69),Z3283,(R (R Z7453 u40 40) u104 104),(R Z352 u69 69)⟩,⟨Z1181,Z4263,Z1181,Z1181⟩,⟨(R u37 Z1881 37),(R Z5317 u86 86),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2680,(R (R Z6464 u40 40) u104 104),Z2680,Z2680⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3446,(R (R Z7697 u40 40) u104 104),(R (R Z613 u68 68) u108 108)⟩,⟨(R u27 Z1374 27),Z4520,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2194,(R Z5451 u86 86),Z2194,Z2194⟩,⟨Z2824,Z6917,Z2824,Z2824⟩⟩,⟨⟨Z766,Z3708,Z7849,Z766⟩,⟨Z1514,(R Z4964 u86 86),Z1514,Z1514⟩,⟨Z2369,Z5693,Z2369,Z2369⟩,⟨(R u121 Z2944 121),Z7076,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨Z35,Z3199,(R (R Z7268 u40 40) u104 104),Z35⟩,⟨(R u91 Z980 91),(R Z4064 u86 86),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5155 u78 78),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2592 u98 98),Z6060,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u65 Z443 65),Z3304,(R Z7512 u98 98),(R u65 Z443 65)⟩,⟨Z1206,(R Z4316 u86 86),Z1206,Z1206⟩,⟨(R u37 Z1910 37),Z5354,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2696,(R (R Z6544 u98 98) u108 108),Z2696,Z2696⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z3539,(R (R (R Z7744 u40 40) u98 98) u104 104),(R (R Z668 u69 69) u78 78)⟩,⟨(R u91 Z1393 91),Z4584,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2231,(R Z5477 u86 86),Z2231,Z2231⟩,⟨Z2857,(R Z6949 u98 98),Z2857,Z2857⟩⟩,⟨⟨(R u8 Z786 8),Z3754,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R (R Z1547 u78 78) u86 86),(R Z5064 u78 78),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨Z2409,Z5747,Z2409,Z2409⟩,⟨(R u121 Z2976 121),Z7124,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3233,(R Z7343 u98 98),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1036 u68 68),(R Z4128 u78 78),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1799,(R Z5178 u78 78),Z1799,Z1799⟩,⟨Z2645,(R (R Z6138 u40 40) u104 104),Z2645,Z2645⟩⟩,⟨⟨Z499,Z3337,(R Z7550 u108 108),Z499⟩,⟨(R (R Z1248 u72 72) u86 86),Z4384,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u101 Z1995 101),Z5378,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2753,(R (R Z6612 u40 40) u104 104),Z2753,Z2753⟩⟩,⟨⟨Z685,Z3589,(R (R Z7774 u40 40) u104 104),Z685⟩,⟨(R u91 Z1426 91),Z4644,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2276,(R Z5503 u86 86),Z2276,Z2276⟩,⟨Z2886,(R Z6995 u98 98),Z2886,Z2886⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z3792,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u27 Z1572 27),(R Z5082 u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2439,Z5770,Z2439,Z2439⟩,⟨Z3069,(R Z7152 u108 108),Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3267,(R Z7378 u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1111,(R Z4188 u78 78),Z1111,Z1111⟩,⟨Z1832,(R Z5213 u86 86),Z1832,Z1832⟩,⟨Z2661,Z6308,Z2661,Z2661⟩⟩,⟨⟨(R u91 Z554 91),Z3384,(R (R Z7663 u40 40) u104 104),(R u91 Z554 91)⟩,⟨Z1330,Z4452,Z1330,Z1330⟩,⟨Z2128,Z5408,Z2128,Z2128⟩,⟨Z2796,Z6692,Z2796,Z2796⟩⟩,⟨⟨Z739,Z3635,(R (R Z7807 u40 40) u104 104),Z739⟩,⟨(R u85 Z1493 85),Z4704,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2322 101),Z5608,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2915 57),Z7032,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z898,Z3828,Z898,Z898⟩,⟨Z1626,(R (R Z5099 u78 78) u86 86),Z1626,Z1626⟩,⟨(R (R Z2486 u104 104) u108 108),Z5805,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u57 Z3118 57),(R (R Z7180 u40 40) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3181,(R Z7238 u98 98),(R u1 Z18 1)⟩,⟨(R Z935 u86 86),Z3878,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1651,(R Z5134 u78 78),Z1651,Z1651⟩,⟨Z2565,Z5863,Z2565,Z2565⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3291,(R (R Z7464 u40 40) u104 104),(R u8 (R u4 Z358 4) 8)⟩,⟨(R u85 Z1186 85),Z4276,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1889 101),(R Z5323 u86 86),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2684,(R Z6496 u98 98),Z2684,Z2684⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3464,(R (R Z7708 u40 40) u104 104),(R (R Z617 u68 68) u108 108)⟩,⟨(R u91 Z1380 91),Z4536,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2217 u108 108),(R Z5462 u86 86),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2837,(R (R Z6924 u40 40) u104 104),Z2837,Z2837⟩⟩,⟨⟨Z772,Z3722,Z772,Z772⟩,⟨Z1518,Z5014,Z1518,Z1518⟩,⟨(R Z2379 u78 78),Z5700,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u57 Z2948 57),(R (R Z7087 u40 40) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3203,(R Z7277 u108 108),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z1001 4),Z4084,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1733,(R Z5159 u78 78),Z1733,Z1733⟩,⟨Z2600,(R (R Z6069 u40 40) u104 104),Z2600,Z2600⟩⟩,⟨⟨Z459,Z3309,(R Z7525 u98 98),Z459⟩,⟨(R u8 Z1213 8),(R Z4332 u86 86),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z1914 37),Z5359,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2700,(R Z6556 u98 98),Z2700,Z2700⟩⟩,⟨⟨Z673,Z3563,(R (R Z7750 u98 98) u108 108),Z673⟩,⟨(R u27 Z1397 27),Z4600,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2235,(R Z5487 u86 86),Z2235,Z2235⟩,⟨Z2861,(R Z6972 u98 98),Z2861,Z2861⟩⟩,⟨⟨(R u8 Z792 8),Z3760,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5069 u78 78),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2418,Z5751,Z2418,Z2418⟩,⟨(R u121 Z2980 121),(R Z7133 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3246,(R (R (R Z7354 u40 40) u98 98) u104 104),(R u65 Z126 65)⟩,⟨(R Z1040 u68 68),(R Z4144 u78 78),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1812,(R Z5184 u78 78),Z1812,Z1812⟩,⟨Z2649,Z6156,Z2649,Z2649⟩⟩,⟨⟨(R Z508 u78 78),Z3352,Z7640,(R Z508 u78 78)⟩,⟨(R Z1252 u72 72),Z4400,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z1999 101),Z5387,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2766,(R (R Z6620 u40 40) u104 104),Z2766,Z2766⟩⟩,⟨⟨Z689,Z3596,(R Z7780 u108 108),Z689⟩,⟨(R u91 Z1430 91),Z4660,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2285 37),Z5545,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2892,Z7005,Z2892,Z2892⟩⟩,⟨⟨(R u1 Z840 1),Z3800,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1586 91),(R Z5086 u78 78),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2447,Z5775,Z2447,Z2447⟩,⟨Z3076,Z7159,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86),Z3271,(R (R Z7403 u40 40) u104 104),(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86)⟩,⟨Z1115,Z4212,Z1115,Z1115⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5220 u86 86),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2665,(R (R Z6320 u40 40) u104 104),Z2665,Z2665⟩⟩,⟨⟨Z560,Z3412,(R Z7667 u108 108),Z560⟩,⟨Z1347,Z4468,Z1347,Z1347⟩,⟨Z2140,Z5414,Z2140,Z2140⟩,⟨(R Z2803 u86 86),(R (R Z6893 u40 40) u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z751,Z3642,(R (R Z7811 u40 40) u104 104),Z751⟩,⟨Z1502,Z4716,Z1502,Z1502⟩,⟨Z2342,Z5637,Z2342,Z2342⟩,⟨(R u121 Z2931 121),(R (R Z7045 u40 40) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z906,Z3835,Z906,Z906⟩,⟨Z1630,(R Z5106 u78 78),Z1630,Z1630⟩,⟨(R u121 Z2519 121),Z5822,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u121 Z3138 121),Z7191,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3188,(R (R Z7250 u98 98) u108 108),(R u65 Z23 65)⟩,⟨(R u27 Z954 27),Z3882,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1655,(R Z5144 u78 78),Z1655,Z1655⟩,⟨Z2574,Z5872,Z2574,Z2574⟩⟩,⟨⟨(R u8 (R u4 Z365 4) 8),Z3295,(R Z7469 u108 108),(R u8 (R u4 Z365 4) 8)⟩,⟨(R u85 Z1190 85),Z4292,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1894 101),Z5334,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2688,Z6520,Z2688,Z2688⟩⟩,⟨⟨Z640,Z3496,(R Z7712 u108 108),Z640⟩,⟨(R u91 Z1384 91),Z4552,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2222,(R Z5467 u86 86),Z2222,Z2222⟩,⟨Z2847,Z6935,Z2847,Z2847⟩⟩,⟨⟨Z776,Z3743,Z776,Z776⟩,⟨Z1522,Z5029,Z1522,Z1522⟩,⟨Z2388,Z5710,Z2388,Z2388⟩,⟨(R u57 Z2952 57),(R (R Z7110 u40 40) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3207,(R (R Z7299 u40 40) u104 104),(R u1 Z43 1)⟩,⟨Z1011,Z4096,Z1011,Z1011⟩,⟨Z1737,(R Z5165 u78 78),Z1737,Z1737⟩,⟨Z2623,(R Z6076 u108 108),Z2623,Z2623⟩⟩,⟨⟨Z478,Z3313,(R (R (R Z7539 u40 40) u104 104) u108 108),Z478⟩,⟨Z1219,(R Z4348 u86 86),Z1219,Z1219⟩,⟨(R u101 Z1941 101),Z5364,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 Z2732 101),(R (R Z6570 u40 40) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z677,Z3569,(R Z7763 u98 98),Z677⟩,⟨(R u27 Z1401 27),Z4616,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2239,(R Z5492 u86 86),Z2239,Z2239⟩,⟨Z2868,Z6979,Z2868,Z2868⟩⟩,⟨⟨(R u8 Z797 8),Z3776,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1558 27),(R (R Z5073 u78 78) u86 86),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2430,Z5757,Z2430,Z2430⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7141,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3258,(R (R (R Z7370 u40 40) u104 104) u108 108),(R Z139 u68 68)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R Z4156 u78 78),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨Z1817,(R Z5188 u78 78),Z1817,Z1817⟩,⟨Z2653,(R (R Z6202 u40 40) u104 104),Z2653,Z2653⟩⟩,⟨⟨Z512,Z3359,(R Z7646 u98 98),Z512⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4420,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2076 57),Z5400,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2775,(R (R Z6628 u40 40) u104 104),Z2775,Z2775⟩⟩,⟨⟨Z694,Z3613,(R (R (R Z7799 u40 40) u104 104) u108 108),Z694⟩,⟨Z1470,Z4672,Z1470,Z1470⟩,⟨(R u101 Z2304 101),Z5557,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2900,(R (R Z7012 u40 40) u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z3814,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1596 91),(R (R Z5090 u78 78) u86 86),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2460 u40 40),Z5780,(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3100,Z7167,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z3275,Z7428,(R (R (R Z298 u69 69) u78 78) u86 86)⟩,⟨(R Z1170 u21 21),Z4232,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5274,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2671,(R Z6362 u98 98),Z2671,Z2671⟩⟩,⟨⟨Z578,Z3418,Z7683,Z578⟩,⟨Z1354,Z4484,Z1354,Z1354⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z5432 u86 86),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2807,Z6903,Z2807,Z2807⟩⟩,⟨⟨Z755,Z3649,(R (R Z7815 u40 40) u104 104),Z755⟩,⟨Z1506,Z4732,Z1506,Z1506⟩,⟨Z2350,Z5673,Z2350,Z2350⟩,⟨(R u121 Z2935 121),(R Z7058 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z911,Z3859,Z911,Z911⟩,⟨Z1635,(R Z5113 u78 78),Z1635,Z1635⟩,⟨Z2537,Z5847,Z2537,Z2537⟩,⟨(R u121 Z3150 121),Z7199,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3170,Z7209,(R u1 Z6 1)⟩,⟨Z925,Z3864,Z925,Z925⟩,⟨Z1643,(R Z5126 u78 78),Z1643,Z1643⟩,⟨Z2557,Z5852,Z2557,Z2557⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3280,(R Z7448 u98 98),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1177 85),(R Z4256 u86 86),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1878 37),(R Z5314 u86 86),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2677,(R Z6454 u98 98),Z2677,Z2677⟩⟩,⟨⟨Z592,Z3441,(R Z7694 u98 98),Z592⟩,⟨(R u27 Z1363 27),Z4508,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2170,(R Z5445 u86 86),Z2170,Z2170⟩,⟨Z2817,Z6911,Z2817,Z2817⟩⟩,⟨⟨Z761,Z3666,(R Z7823 u108 108),Z761⟩,⟨Z1511,(R Z4956 u86 86),Z1511,Z1511⟩,⟨Z2355,Z5678,Z2355,Z2355⟩,⟨(R u121 Z2941 121),Z7066,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3196,(R (R (R Z7265 u40 40) u104 104) u108 108),(R u65 Z32 65)⟩,⟨(R u91 Z973 91),Z3891,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5152 u78 78),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2588 u98 98),Z6044,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u65 Z434 65),Z3301,(R Z7505 u108 108),(R u65 Z434 65)⟩,⟨Z1202,Z4304,Z1202,Z1202⟩,⟨(R u101 Z1901 101),Z5350,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2693,(R (R (R Z6539 u40 40) u98 98) u104 104),Z2693,Z2693⟩⟩,⟨⟨Z660,Z3515,(R (R (R (R Z7741 u40 40) u98 98) u104 104) u108 108),Z660⟩,⟨(R u91 Z1390 91),Z4572,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2228,(R Z5472 u86 86),Z2228,Z2228⟩,⟨Z2854,Z6944,Z2854,Z2854⟩⟩,⟨⟨Z783,Z3750,Z783,Z783⟩,⟨Z1530,(R Z5057 u78 78),Z1530,Z1530⟩,⟨Z2404,Z5735,Z2404,Z2404⟩,⟨(R u121 Z2973 121),(R Z7118 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3219,(R Z7333 u98 98),(R u65 Z69 65)⟩,⟨Z1028,Z4116,Z1028,Z1028⟩,⟨Z1788,(R Z5175 u78 78),Z1788,Z1788⟩,⟨Z2641,Z6096,Z2641,Z2641⟩⟩,⟨⟨Z484,Z3321,(R (R Z7544 u40 40) u104 104),Z484⟩,⟨Z1234,(R Z4368 u86 86),Z1234,Z1234⟩,⟨(R u37 Z1972 37),Z5375,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6606 u40 40) u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z682,Z3577,(R (R Z7771 u40 40) u104 104),Z682⟩,⟨(R u91 Z1423 91),Z4632,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2245,(R Z5497 u86 86),Z2245,Z2245⟩,⟨Z2881,(R Z6992 u98 98),Z2881,Z2881⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z3786,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u27 Z1566 27),(R Z5078 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2435,Z5765,Z2435,Z2435⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7149 u40 40) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3264,(R (R Z7375 u40 40) u104 104),(R u4 Z165 4)⟩,⟨Z1108,(R Z4176 u78 78),Z1108,Z1108⟩,⟨Z1826,Z5196,Z1826,Z1826⟩,⟨Z2658,Z6272,Z2658,Z2658⟩⟩,⟨⟨(R u91 Z546 91),Z3378,(R (R (R Z7660 u40 40) u104 104) u108 108),(R u91 Z546 91)⟩,⟨Z1319,Z4440,Z1319,Z1319⟩,⟨(R u121 Z2106 121),Z5405,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2781,Z6660,Z2781,Z2781⟩⟩,⟨⟨Z728,Z3620,(R (R Z7804 u40 40) u104 104),Z728⟩,⟨(R u85 Z1482 85),Z4692,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2316 101),Z5596,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z2909 u104 104),Z7022,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z888,Z3822,Z888,Z888⟩,⟨Z1621,(R (R Z5096 u78 78) u86 86),Z1621,Z1621⟩,⟨Z2477,Z5789,Z2477,Z2477⟩,⟨(R u57 Z3106 57),Z7177,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3175,(R (R Z7230 u40 40) u104 104),(R u1 Z15 1)⟩,⟨(R Z932 u86 86),Z3874,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1648,(R Z5131 u78 78),Z1648,Z1648⟩,⟨Z2562,Z5859,Z2562,Z2562⟩⟩,⟨⟨(R u8 (R u4 Z354 4) 8),Z3284,(R (R (R Z7461 u40 40) u104 104) u108 108),(R u8 (R u4 Z354 4) 8)⟩,⟨Z1182,Z4264,Z1182,Z1182⟩,⟨(R u37 Z1883 37),(R Z5320 u86 86),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2681,Z6472,Z2681,Z2681⟩⟩,⟨⟨(R Z614 u108 108),Z3456,(R (R (R Z7705 u40 40) u104 104) u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1377 27),Z4524,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2195,(R Z5452 u86 86),Z2195,Z2195⟩,⟨Z2827,Z6920,Z2827,Z2827⟩⟩,⟨⟨Z768,Z3716,Z768,Z768⟩,⟨Z1515,Z4969,Z1515,Z1515⟩,⟨Z2376,Z5695,Z2376,Z2376⟩,⟨(R u121 Z2945 121),Z7083,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3200,(R (R Z7269 u40 40) u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z982 91),Z4072,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5156 u78 78),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2593 u98 98),(R Z6062 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u65 Z447 65),Z3305,(R (R Z7514 u40 40) u104 104),(R u65 Z447 65)⟩,⟨(R u8 Z1207 8),(R Z4320 u86 86),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z1911 37),Z5356,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2697,(R Z6548 u98 98),Z2697,Z2697⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z3540,(R (R (R Z7745 u40 40) u98 98) u104 104),(R (R Z669 u69 69) u78 78)⟩,⟨Z1394,Z4588,Z1394,Z1394⟩,⟨Z2232,(R Z5478 u86 86),Z2232,Z2232⟩,⟨Z2858,(R (R Z6951 u40 40) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u8 Z788 8),Z3756,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R Z1548 u86 86),(R Z5065 u78 78),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2414,Z5748,Z2414,Z2414⟩,⟨(R u121 Z2977 121),Z7126,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3234,(R (R Z7345 u40 40) u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1037,(R (R Z4132 u78 78) u86 86),Z1037,Z1037⟩,⟨Z1800,(R Z5180 u78 78),Z1800,Z1800⟩,⟨Z2646,(R (R Z6140 u40 40) u104 104),Z2646,Z2646⟩⟩,⟨⟨Z501,Z3339,Z7554,Z501⟩,⟨(R Z1249 u86 86),Z4388,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u101 Z1996 101),Z5379,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2755,(R (R Z6614 u40 40) u104 104),Z2755,Z2755⟩⟩,⟨⟨Z686,Z3591,(R (R Z7775 u40 40) u104 104),Z686⟩,⟨(R u91 Z1427 91),Z4648,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2278 37),(R Z5505 u86 86),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2887,(R Z6997 u98 98),Z2887,Z2887⟩⟩,⟨⟨(R Z828 u72 72),Z3793,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1580 91),(R Z5083 u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2441,Z5771,Z2441,Z2441⟩,⟨Z3073,(R Z7153 u108 108),Z3073,Z3073⟩⟩⟩,⟨⟨⟨Z247,Z3268,Z7383,Z247⟩,⟨Z1112,Z4192,Z1112,Z1112⟩,⟨(R u4 Z1833 4),(R Z5214 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2662,(R (R Z6317 u40 40) u104 104),Z2662,Z2662⟩⟩,⟨⟨(R u91 Z555 91),Z3385,(R (R Z7664 u40 40) u104 104),(R u91 Z555 91)⟩,⟨Z1331,Z4456,Z1331,Z1331⟩,⟨Z2130,Z5409,Z2130,Z2130⟩,⟨Z2800,Z6696,Z2800,Z2800⟩⟩,⟨⟨Z747,Z3637,(R (R Z7808 u40 40) u104 104),Z747⟩,⟨Z1496,Z4708,Z1496,Z1496⟩,⟨Z2329,Z5609,Z2329,Z2329⟩,⟨(R u57 Z2916 57),Z7037,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z901,Z3829,Z901,Z901⟩,⟨Z1627,(R (R Z5100 u78 78) u86 86),Z1627,Z1627⟩,⟨(R (R Z2487 u104 104) u108 108),Z5818,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R u121 Z3132 121),Z7182,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3183,(R (R Z7240 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z936,Z3879,Z936,Z936⟩,⟨Z1652,(R Z5135 u78 78),Z1652,Z1652⟩,⟨Z2567,Z5869,Z2567,Z2567⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3292,(R (R Z7465 u40 40) u104 104),(R u8 (R u4 Z359 4) 8)⟩,⟨(R u85 Z1187 85),Z4280,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1890 101),(R Z5324 u86 86),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2685,(R (R Z6502 u40 40) u104 104),Z2685,Z2685⟩⟩,⟨⟨Z618,Z3465,(R (R Z7709 u40 40) u104 104),Z618⟩,⟨(R u91 Z1381 91),Z4540,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2219 u108 108),(R Z5464 u86 86),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2839,Z6926,Z2839,Z2839⟩⟩,⟨⟨Z773,Z3726,Z773,Z773⟩,⟨Z1519,Z5016,Z1519,Z1519⟩,⟨(R Z2380 u78 78),Z5702,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u57 Z2949 57),Z7089,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3204,Z7279,(R u1 Z40 1)⟩,⟨Z1002,Z4087,Z1002,Z1002⟩,⟨Z1734,(R Z5161 u78 78),Z1734,Z1734⟩,⟨Z2616,(R (R Z6070 u40 40) u104 104),Z2616,Z2616⟩⟩,⟨⟨Z471,Z3310,(R Z7528 u98 98),Z471⟩,⟨(R u8 Z1215 8),(R Z4336 u86 86),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1915 37),Z5360,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u37 Z2703 37),(R Z6558 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z674,Z3564,(R (R Z7753 u98 98) u108 108),Z674⟩,⟨(R u27 Z1398 27),Z4604,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2236,(R Z5488 u86 86),Z2236,Z2236⟩,⟨Z2863,(R (R Z6974 u40 40) u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u8 Z794 8),Z3762,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R (R Z1552 u78 78) u86 86),(R Z5070 u78 78),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨Z2421,Z5752,Z2421,Z2421⟩,⟨(R u121 Z2981 121),(R Z7134 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3247,(R Z7356 u98 98),(R u65 Z127 65)⟩,⟨(R Z1041 u68 68),(R Z4148 u78 78),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1813,(R Z5185 u78 78),Z1813,Z1813⟩,⟨Z2650,Z6164,Z2650,Z2650⟩⟩,⟨⟨Z509,Z3353,(R Z7643 u98 98),Z509⟩,⟨(R (R Z1253 u72 72) u86 86),Z4408,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u101 Z2000 101),Z5388,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2768,(R (R Z6622 u40 40) u104 104),Z2768,Z2768⟩⟩,⟨⟨Z690,Z3598,Z7783,Z690⟩,⟨Z1447,Z4664,Z1447,Z1447⟩,⟨(R u37 Z2287 37),Z5547,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2894,(R (R (R Z7009 u40 40) u104 104) u108 108),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z859 65),Z3810,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1590 91),(R Z5087 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2448,Z5776,Z2448,Z2448⟩,⟨Z3077,Z7160,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z3272,Z7405,(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1148,Z4216,Z1148,Z1148⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R Z5221 u86 86),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2666,(R Z6324 u108 108),Z2666,Z2666⟩⟩,⟨⟨Z565,Z3413,(R Z7668 u108 108),Z565⟩,⟨Z1350,Z4472,Z1350,Z1350⟩,⟨Z2150,Z5416,Z2150,Z2150⟩,⟨(R Z2804 u86 86),Z6895,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z752,Z3644,(R (R Z7812 u40 40) u104 104),Z752⟩,⟨Z1503,Z4720,Z1503,Z1503⟩,⟨Z2345,Z5649,Z2345,Z2345⟩,⟨(R u121 Z2932 121),Z7047,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z907,Z3841,Z907,Z907⟩,⟨Z1631,(R Z5108 u78 78),Z1631,Z1631⟩,⟨(R u121 Z2523 121),Z5841,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u121 Z3142 121),(R Z7192 u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3192,(R Z7251 u98 98),(R u65 Z25 65)⟩,⟨(R u91 Z964 91),Z3883,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1656,(R Z5146 u78 78),Z1656,Z1656⟩,⟨Z2578,Z6030,Z2578,Z2578⟩⟩,⟨⟨(R u8 Z367 8),Z3297,Z7474,(R u8 Z367 8)⟩,⟨Z1193,Z4296,Z1193,Z1193⟩,⟨(R u101 Z1895 101),Z5340,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2689,Z6528,Z2689,Z2689⟩⟩,⟨⟨Z642,Z3508,Z7720,Z642⟩,⟨(R u91 Z1385 91),Z4556,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2224,(R Z5468 u86 86),Z2224,Z2224⟩,⟨Z2849,(R Z6936 u98 98),Z2849,Z2849⟩⟩,⟨⟨Z777,Z3745,Z777,Z777⟩,⟨Z1524,Z5033,Z1524,Z1524⟩,⟨Z2389,Z5711,Z2389,Z2389⟩,⟨(R u57 Z2953 57),(R Z7111 u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3208,(R Z7300 u108 108),(R u1 Z44 1)⟩,⟨Z1016,Z4100,Z1016,Z1016⟩,⟨Z1765,(R Z5169 u78 78),Z1765,Z1765⟩,⟨Z2626,Z6080,Z2626,Z2626⟩⟩,⟨⟨Z480,Z3314,(R (R Z7540 u40 40) u104 104),Z480⟩,⟨(R u8 Z1220 8),(R Z4352 u86 86),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1958,Z5366,Z1958,Z1958⟩,⟨(R u101 Z2734 101),(R (R Z6572 u40 40) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z678,Z3570,(R Z7765 u98 98),Z678⟩,⟨(R u27 Z1403 27),Z4620,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2240,(R Z5493 u86 86),Z2240,Z2240⟩,⟨Z2870,(R Z6982 u98 98),Z2870,Z2870⟩⟩,⟨⟨Z809,Z3778,Z809,Z809⟩,⟨(R u27 Z1559 27),(R Z5074 u78 78),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2431,Z5758,Z2431,Z2431⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7145 u40 40) u104 104) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3259,(R (R Z7371 u40 40) u104 104),(R u8 (R u4 Z158 4) 8)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R Z4160 u78 78),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨Z1818,(R Z5189 u78 78),Z1818,Z1818⟩,⟨Z2654,Z6252,Z2654,Z2654⟩⟩,⟨⟨(R u27 Z518 27),Z3372,(R Z7648 u98 98),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4424,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2093 121),Z5401,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2776,(R Z6636 u108 108),Z2776,Z2776⟩⟩,⟨⟨Z695,Z3614,(R (R (R Z7800 u40 40) u104 104) u108 108),Z695⟩,⟨(R Z1473 u21 21),Z4676,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2307 101),Z5570,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2903,(R (R Z7013 u40 40) u104 104),Z2903,Z2903⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z3816,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1597 91),(R (R Z5091 u78 78) u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2461 u40 40),Z5783,(R Z2461 u40 40),(R Z2461 u40 40)⟩,⟨(R Z3101 u108 108),Z7168,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨Z300,Z3276,(R (R Z7436 u40 40) u104 104),Z300⟩,⟨Z1173,Z4240,Z1173,Z1173⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z5282,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2673,(R Z6364 u98 98),Z2673,Z2673⟩⟩,⟨⟨(R u4 Z580 4),Z3420,(R Z7688 u98 98),(R u4 Z580 4)⟩,⟨Z1355,Z4488,Z1355,Z1355⟩,⟨(R Z2166 u108 108),(R Z5437 u86 86),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2810,Z6905,Z2810,Z2810⟩⟩,⟨⟨Z757,Z3651,(R (R Z7816 u40 40) u104 104),Z757⟩,⟨Z1507,(R Z4908 u78 78),Z1507,Z1507⟩,⟨Z2351,Z5674,Z2351,Z2351⟩,⟨(R u121 Z2937 121),(R (R Z7060 u40 40) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z913,Z3860,Z913,Z913⟩,⟨Z1636,(R Z5114 u78 78),Z1636,Z1636⟩,⟨Z2541,Z5848,Z2541,Z2541⟩,⟨Z3155,Z7203,Z3155,Z3155⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3172,Z7212,(R u1 Z9 1)⟩,⟨Z929,Z3866,Z929,Z929⟩,⟨Z1644,(R Z5127 u78 78),Z1644,Z1644⟩,⟨Z2558,Z5853,Z2558,Z2558⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3281,(R Z7449 u98 98),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1178 85),Z4260,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1879 37),(R Z5315 u86 86),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2678,(R Z6456 u98 98),Z2678,Z2678⟩⟩,⟨⟨Z603,Z3443,(R Z7695 u98 98),Z603⟩,⟨(R u27 Z1365 27),Z4512,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2175,(R Z5447 u86 86),Z2175,Z2175⟩,⟨Z2819,Z6913,Z2819,Z2819⟩⟩,⟨⟨Z764,Z3668,(R Z7826 u108 108),Z764⟩,⟨Z1512,(R Z4957 u86 86),Z1512,Z1512⟩,⟨Z2358,Z5679,Z2358,Z2358⟩,⟨(R u121 Z2942 121),(R (R Z7074 u40 40) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3197,(R (R Z7266 u40 40) u104 104),(R u65 Z33 65)⟩,⟨(R u91 Z977 91),(R Z4052 u78 78),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5153 u78 78),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2590 u98 98),Z6048,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u65 Z437 65),Z3302,Z7506,(R u65 Z437 65)⟩,⟨Z1203,Z4308,Z1203,Z1203⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5351,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2694,(R (R (R Z6540 u40 40) u98 98) u104 104),Z2694,Z2694⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z3536,(R (R (R Z7742 u40 40) u98 98) u104 104),(R (R Z665 u69 69) u78 78)⟩,⟨(R u91 Z1391 91),Z4576,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2229,(R Z5474 u86 86),Z2229,Z2229⟩,⟨Z2855,Z6947,Z2855,Z2855⟩⟩,⟨⟨Z784,Z3752,Z784,Z784⟩,⟨Z1533,(R (R Z5058 u78 78) u86 86),Z1533,Z1533⟩,⟨Z2406,Z5736,Z2406,Z2406⟩,⟨(R u121 Z2974 121),(R (R Z7120 u40 40) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3220,(R (R Z7335 u40 40) u104 104),(R (R Z87 u68 68) u98 98)⟩,⟨Z1030,Z4120,Z1030,Z1030⟩,⟨Z1796,(R Z5176 u78 78),Z1796,Z1796⟩,⟨Z2642,Z6100,Z2642,Z2642⟩⟩,⟨⟨Z485,Z3326,(R (R Z7545 u40 40) u104 104),Z485⟩,⟨Z1236,Z4372,Z1236,Z1236⟩,⟨(R u37 Z1973 37),Z5376,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6608 u40 40) u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z683,Z3578,(R (R Z7772 u40 40) u104 104),Z683⟩,⟨(R u91 Z1424 91),Z4636,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2247,(R Z5499 u86 86),Z2247,Z2247⟩,⟨(R Z2884 u40 40),(R (R (R Z6993 u40 40) u98 98) u104 104),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z3787,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u27 Z1570 27),(R Z5079 u78 78),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2436,Z5767,Z2436,Z2436⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7150 u40 40) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3265,(R (R Z7376 u40 40) u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1109,(R Z4180 u78 78),Z1109,Z1109⟩,⟨(R u4 Z1827 4),Z5199,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2659,Z6280,Z2659,Z2659⟩⟩,⟨⟨(R u91 Z548 91),Z3380,(R (R Z7661 u40 40) u104 104),(R u91 Z548 91)⟩,⟨Z1324,Z4444,Z1324,Z1324⟩,⟨Z2112,Z5406,Z2112,Z2112⟩,⟨Z2784,Z6664,Z2784,Z2784⟩⟩,⟨⟨Z733,Z3632,(R (R Z7805 u40 40) u104 104),Z733⟩,⟨Z1483,Z4696,Z1483,Z1483⟩,⟨(R u101 Z2317 101),Z5604,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z2910 u104 104),Z7024,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z894,Z3823,Z894,Z894⟩,⟨Z1622,(R (R Z5097 u78 78) u86 86),Z1622,Z1622⟩,⟨(R (R Z2482 u104 104) u108 108),Z5796,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u57 Z3111 57),(R Z7178 u98 98),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3178,(R Z7231 u108 108),(R u1 Z16 1)⟩,⟨Z933,Z3875,Z933,Z933⟩,⟨Z1649,(R Z5132 u78 78),Z1649,Z1649⟩,⟨Z2563,Z5860,Z2563,Z2563⟩⟩,⟨⟨(R u8 Z355 8),Z3285,(R (R Z7462 u40 40) u104 104),(R u8 Z355 8)⟩,⟨Z1183,Z4268,Z1183,Z1183⟩,⟨(R u37 Z1885 37),(R Z5321 u86 86),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2682,Z6476,Z2682,Z2682⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3460,(R (R Z7706 u40 40) u104 104),(R (R Z615 u68 68) u108 108)⟩,⟨(R u91 Z1378 91),Z4528,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2207,(R Z5454 u86 86),Z2207,Z2207⟩,⟨Z2829,Z6921,Z2829,Z2829⟩⟩,⟨⟨Z770,Z3718,Z770,Z770⟩,⟨Z1516,Z5012,Z1516,Z1516⟩,⟨(R Z2377 u78 78),Z5698,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z2946,Z7084,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3201,(R (R Z7270 u40 40) u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨Z985,Z4076,Z985,Z985⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5157 u78 78),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2594,(R Z6064 u98 98),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z450 65),Z3306,Z7519,(R u65 Z450 65)⟩,⟨(R u8 Z1209 8),(R Z4324 u86 86),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z1912 37),Z5357,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2698,(R Z6552 u98 98),Z2698,Z2698⟩⟩,⟨⟨(R Z670 u69 69),Z3542,(R (R (R Z7746 u40 40) u98 98) u104 104),(R Z670 u69 69)⟩,⟨(R u27 Z1395 27),Z4592,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2233,(R Z5479 u86 86),Z2233,Z2233⟩,⟨Z2859,Z6953,Z2859,Z2859⟩⟩,⟨⟨Z789,Z3757,Z789,Z789⟩,⟨(R Z1549 u78 78),(R Z5066 u78 78),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2415,Z5749,Z2415,Z2415⟩,⟨(R u121 Z2978 121),(R (R (R Z7129 u40 40) u98 98) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3240,Z7347,(R u1 Z101 1)⟩,⟨(R Z1038 u68 68),(R Z4136 u78 78),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1801,(R Z5181 u78 78),Z1801,Z1801⟩,⟨Z2647,Z6152,Z2647,Z2647⟩⟩,⟨⟨(R Z506 u78 78),Z3341,(R Z7633 u98 98),(R Z506 u78 78)⟩,⟨(R (R Z1250 u72 72) u86 86),Z4392,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R u101 Z1997 101),Z5382,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2762,(R (R Z6616 u40 40) u104 104),Z2762,Z2762⟩⟩,⟨⟨Z687,Z3593,(R Z7776 u108 108),Z687⟩,⟨(R u91 Z1428 91),Z4652,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2281 37),(R Z5506 u86 86),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2889,(R Z6998 u98 98),Z2889,Z2889⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z3794,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u91 Z1584 91),(R Z5084 u78 78),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2442,Z5773,Z2442,Z2442⟩,⟨Z3074,(R Z7154 u108 108),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3269,Z7385,(R u8 Z261 8)⟩,⟨Z1113,Z4204,Z1113,Z1113⟩,⟨(R u4 Z1834 4),(R Z5215 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2663,(R (R Z6318 u40 40) u104 104),Z2663,Z2663⟩⟩,⟨⟨(R u91 Z557 91),Z3388,(R (R Z7665 u40 40) u104 104),(R u91 Z557 91)⟩,⟨Z1344,Z4460,Z1344,Z1344⟩,⟨Z2132,Z5410,Z2132,Z2132⟩,⟨(R Z2801 u86 86),Z6885,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z748,Z3639,(R (R Z7809 u40 40) u104 104),Z748⟩,⟨Z1500,Z4711,Z1500,Z1500⟩,⟨Z2339,Z5616,Z2339,Z2339⟩,⟨(R u57 Z2929 57),Z7042,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z904,Z3830,Z904,Z904⟩,⟨Z1628,(R (R Z5101 u78 78) u86 86),Z1628,Z1628⟩,⟨(R u57 Z2490 57),Z5820,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u121 Z3136 121),Z7184,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3186,Z7242,(R u65 Z21 65)⟩,⟨(R u27 Z941 27),Z3880,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1653,(R Z5136 u78 78),Z1653,Z1653⟩,⟨Z2568,Z5870,Z2568,Z2568⟩⟩,⟨⟨(R u8 Z361 8),Z3293,(R (R Z7466 u40 40) u104 104),(R u8 Z361 8)⟩,⟨(R u85 Z1188 85),Z4284,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1891 101),(R Z5325 u86 86),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2686,(R (R Z6504 u40 40) u104 104),Z2686,Z2686⟩⟩,⟨⟨Z621,Z3491,(R (R Z7710 u40 40) u104 104),Z621⟩,⟨(R u91 Z1382 91),Z4544,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2220 u108 108),(R Z5465 u86 86),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2841,Z6927,Z2841,Z2841⟩⟩,⟨⟨Z774,Z3727,Z774,Z774⟩,⟨Z1520,Z5018,Z1520,Z1520⟩,⟨(R Z2381 u78 78),Z5705,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u57 Z2950 57),Z7091,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3205,Z7280,(R u1 Z41 1)⟩,⟨(R u4 Z1005 4),Z4088,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1735,(R Z5162 u78 78),Z1735,Z1735⟩,⟨Z2618,(R (R Z6071 u40 40) u104 104),Z2618,Z2618⟩⟩,⟨⟨Z472,Z3311,(R (R Z7531 u40 40) u104 104),Z472⟩,⟨(R u8 Z1217 8),(R Z4340 u86 86),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u101 Z1939 101),Z5361,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 Z2714 37),(R Z6560 u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z675,Z3566,(R Z7755 u98 98),Z675⟩,⟨(R u27 Z1399 27),Z4608,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2237,(R Z5490 u86 86),Z2237,Z2237⟩,⟨Z2864,(R Z6975 u108 108),Z2864,Z2864⟩⟩,⟨⟨(R u8 Z795 8),Z3763,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1553,(R Z5071 u78 78),Z1553,Z1553⟩,⟨Z2427,Z5755,Z2427,Z2427⟩,⟨(R u121 Z2982 121),(R (R Z7137 u40 40) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3251,(R Z7358 u98 98),(R u65 Z129 65)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R Z4152 u78 78),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨Z1814,(R Z5186 u78 78),Z1814,Z1814⟩,⟨Z2651,(R Z6194 u98 98),Z2651,Z2651⟩⟩,⟨⟨(R Z510 u78 78),Z3355,(R (R (R Z7644 u40 40) u98 98) u104 104),(R Z510 u78 78)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4412,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2009 u104 104),Z5390,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2771,(R (R Z6624 u40 40) u104 104),Z2771,Z2771⟩⟩,⟨⟨Z691,Z3602,(R (R (R Z7797 u40 40) u104 104) u108 108),Z691⟩,⟨Z1450,Z4668,Z1450,Z1450⟩,⟨(R u37 Z2290 37),Z5548,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2896,(R (R Z7010 u40 40) u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z3811,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1591 91),(R (R Z5088 u78 78) u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2451,Z5778,Z2451,Z2451⟩,⟨Z3096,Z7162,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z3273,(R Z7424 u98 98),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨Z1154,Z4220,Z1154,Z1154⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5249,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2667,Z6328,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z574 4),Z3415,(R Z7670 u108 108),(R u4 Z574 4)⟩,⟨Z1352,Z4476,Z1352,Z1352⟩,⟨Z2162,(R Z5421 u86 86),Z2162,Z2162⟩,⟨(R Z2805 u86 86),Z6901,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z753,Z3645,(R (R Z7813 u40 40) u104 104),Z753⟩,⟨Z1504,Z4724,Z1504,Z1504⟩,⟨Z2347,Z5659,Z2347,Z2347⟩,⟨(R u121 Z2933 121),Z7049,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z908,Z3854,Z908,Z908⟩,⟨Z1632,(R Z5109 u78 78),Z1632,Z1632⟩,⟨(R u121 Z2525 121),Z5845,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u121 Z3143 121),(R (R Z7194 u40 40) u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3193,(R Z7253 u98 98),(R u65 Z26 65)⟩,⟨(R u91 Z967 91),Z3884,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1657,(R Z5148 u78 78),Z1657,Z1657⟩,⟨Z2580,Z6036,Z2580,Z2580⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3298,Z7476,(R u8 (R u4 Z370 4) 8)⟩,⟨Z1194,Z4300,Z1194,Z1194⟩,⟨(R u101 Z1896 101),Z5341,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2690,(R Z6536 u98 98),Z2690,Z2690⟩⟩,⟨⟨Z643,Z3509,(R (R (R Z7733 u40 40) u98 98) u104 104),Z643⟩,⟨(R u91 Z1387 91),Z4560,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2225,(R Z5469 u86 86),Z2225,Z2225⟩,⟨Z2850,Z6937,Z2850,Z2850⟩⟩,⟨⟨Z778,Z3746,Z778,Z778⟩,⟨Z1525,Z5039,Z1525,Z1525⟩,⟨Z2392,Z5713,Z2392,Z2392⟩,⟨(R u57 Z2954 57),Z7112,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3209,Z7301,(R u1 Z45 1)⟩,⟨Z1019,Z4104,Z1019,Z1019⟩,⟨Z1773,(R Z5171 u78 78),Z1773,Z1773⟩,⟨Z2627,Z6084,Z2627,Z2627⟩⟩,⟨⟨Z481,Z3315,(R (R Z7541 u40 40) u104 104),Z481⟩,⟨(R u8 Z1221 8),(R Z4356 u86 86),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u37 Z1969 37),Z5370,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6596,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z679,Z3572,(R Z7767 u98 98),Z679⟩,⟨(R u27 Z1404 27),Z4621,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2241,(R Z5494 u86 86),Z2241,Z2241⟩,⟨Z2872,(R (R Z6984 u40 40) u104 104),Z2872,Z2872⟩⟩,⟨⟨Z810,Z3780,Z810,Z810⟩,⟨(R u27 Z1560 27),(R Z5075 u78 78),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2432,Z5759,Z2432,Z2432⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7146 u40 40) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3260,(R (R Z7372 u40 40) u104 104),(R u8 (R u4 Z159 4) 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4164 u78 78),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1820,(R Z5190 u78 78),Z1820,Z1820⟩,⟨Z2655,(R Z6254 u98 98),Z2655,Z2655⟩⟩,⟨⟨(R u27 Z522 27),Z3373,(R Z7649 u98 98),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4428,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2096 121),Z5402,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2777,(R Z6640 u108 108),Z2777,Z2777⟩⟩,⟨⟨Z697,Z3615,(R (R (R Z7801 u40 40) u104 104) u108 108),Z697⟩,⟨(R u85 Z1475 85),Z4680,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2310 101),Z5571,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z2906 u104 104),(R (R Z7014 u40 40) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z883,Z3817,Z883,Z883⟩,⟨(R u91 Z1598 91),(R (R Z5092 u78 78) u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2464,Z5784,Z2464,Z2464⟩,⟨(R Z3102 u108 108),Z7169,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3277,Z7438,(R u8 Z308 8)⟩,⟨(R Z1174 u21 21),Z4244,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1873 37),Z5296,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2674,Z6365,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z583 4),Z3432,(R (R (R Z7689 u40 40) u98 98) u104 104),(R u4 Z583 4)⟩,⟨Z1356,Z4492,Z1356,Z1356⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z5441 u86 86),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2811,Z6906,Z2811,Z2811⟩⟩,⟨⟨Z758,Z3661,(R (R Z7817 u40 40) u104 104),Z758⟩,⟨Z1508,(R Z4912 u78 78),Z1508,Z1508⟩,⟨Z2352,Z5675,Z2352,Z2352⟩,⟨(R u121 Z2938 121),(R Z7061 u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z918,Z3861,Z918,Z918⟩,⟨Z1640,(R Z5115 u78 78),Z1640,Z1640⟩,⟨Z2548,Z5849,Z2548,Z2548⟩,⟨Z3158,(R Z7205 u98 98),Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3173,Z7213,(R u1 Z10 1)⟩,⟨(R Z930 u86 86),Z3868,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1646,(R Z5128 u78 78),Z1646,Z1646⟩,⟨Z2559,Z5854,Z2559,Z2559⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3282,(R Z7450 u98 98),(R (R Z350 u69 69) u72 72)⟩,⟨Z1180,Z4261,Z1180,Z1180⟩,⟨(R u37 Z1880 37),(R Z5316 u86 86),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2679,(R (R Z6462 u40 40) u104 104),Z2679,Z2679⟩⟩,⟨⟨(R Z612 u68 68),Z3445,(R Z7696 u98 98),(R Z612 u68 68)⟩,⟨(R u27 Z1372 27),Z4516,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2193,(R Z5448 u86 86),Z2193,Z2193⟩,⟨Z2821,Z6914,Z2821,Z2821⟩⟩,⟨⟨Z765,Z3670,Z7836,Z765⟩,⟨Z1513,(R Z4963 u86 86),Z1513,Z1513⟩,⟨Z2367,Z5691,Z2367,Z2367⟩,⟨(R u121 Z2943 121),(R Z7075 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3198,(R (R Z7267 u40 40) u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z979 91),Z4060,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5154 u78 78),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2591 u98 98),Z6056,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u65 Z441 65),Z3303,Z7509,(R u65 Z441 65)⟩,⟨(R u8 Z1204 8),Z4312,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1905,Z5352,Z1905,Z1905⟩,⟨Z2695,(R (R Z6542 u98 98) u108 108),Z2695,Z2695⟩⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z3538,(R (R (R Z7743 u40 40) u98 98) u104 104),(R (R Z666 u69 69) u78 78)⟩,⟨(R u91 Z1392 91),Z4580,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2230,(R Z5475 u86 86),Z2230,Z2230⟩,⟨Z2856,Z6948,Z2856,Z2856⟩⟩,⟨⟨(R u8 Z785 8),Z3753,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1539,(R Z5061 u78 78),Z1539,Z1539⟩,⟨Z2407,Z5737,Z2407,Z2407⟩,⟨(R u121 Z2975 121),Z7122,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨Z88,Z3225,Z7337,Z88⟩,⟨Z1033,(R Z4124 u78 78),Z1033,Z1033⟩,⟨Z1798,(R Z5177 u78 78),Z1798,Z1798⟩,⟨Z2644,Z6116,Z2644,Z2644⟩⟩,⟨⟨Z488,Z3327,(R Z7549 u108 108),Z488⟩,⟨Z1245,Z4380,Z1245,Z1245⟩,⟨(R u37 Z1974 37),Z5377,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6610 u40 40) u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z684,Z3579,(R (R Z7773 u40 40) u104 104),Z684⟩,⟨(R u91 Z1425 91),Z4640,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2249,(R Z5500 u86 86),Z2249,Z2249⟩,⟨(R Z2885 u40 40),(R (R Z6994 u98 98) u108 108),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R Z826 u78 78),Z3789,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u27 Z1571 27),(R Z5081 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2438,Z5768,Z2438,Z2438⟩,⟨Z3052,(R (R Z7151 u40 40) u104 104),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3266,(R Z7377 u108 108),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1110,(R Z4184 u78 78),Z1110,Z1110⟩,⟨(R u4 Z1828 4),(R Z5212 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2660,Z6296,Z2660,Z2660⟩⟩,⟨⟨(R u91 Z550 91),Z3382,(R (R Z7662 u40 40) u104 104),(R u91 Z550 91)⟩,⟨Z1329,Z4448,Z1329,Z1329⟩,⟨Z2117,Z5407,Z2117,Z2117⟩,⟨Z2790,Z6668,Z2790,Z2790⟩⟩,⟨⟨Z737,Z3633,(R (R Z7806 u40 40) u104 104),Z737⟩,⟨(R u85 Z1487 85),Z4700,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2320 101),Z5606,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z2911 u104 104),Z7026,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z896,Z3824,Z896,Z896⟩,⟨Z1623,(R (R Z5098 u78 78) u86 86),Z1623,Z1623⟩,⟨(R Z2485 u104 104),Z5800,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R u57 Z3112 57),Z7179,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3180,Z7232,(R u1 Z17 1)⟩,⟨(R Z934 u86 86),Z3876,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1650,(R Z5133 u78 78),Z1650,Z1650⟩,⟨Z2564,Z5861,Z2564,Z2564⟩⟩,⟨⟨(R u8 Z356 8),Z3288,(R (R Z7463 u40 40) u104 104),(R u8 Z356 8)⟩,⟨Z1184,Z4272,Z1184,Z1184⟩,⟨(R u37 Z1888 37),(R Z5322 u86 86),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2683,Z6488,Z2683,Z2683⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3463,(R (R Z7707 u40 40) u104 104),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1379 91),Z4532,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2211,(R Z5458 u86 86),Z2211,Z2211⟩,⟨Z2830,(R Z6922 u98 98),Z2830,Z2830⟩⟩,⟨⟨Z771,Z3719,Z771,Z771⟩,⟨Z1517,Z5013,Z1517,Z1517⟩,⟨(R Z2378 u78 78),Z5699,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u57 Z2947 57),(R Z7085 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3202,(R Z7272 u108 108),(R u4 (R u1 Z38 1) 4)⟩,⟨Z989,Z4080,Z989,Z989⟩,⟨Z1726,(R Z5158 u78 78),Z1726,Z1726⟩,⟨Z2595,Z6068,Z2595,Z2595⟩⟩,⟨⟨Z455,Z3308,(R (R (R Z7523 u40 40) u98 98) u104 104),Z455⟩,⟨(R u8 Z1211 8),(R Z4328 u86 86),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z1913 37),Z5358,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2699,(R Z6554 u98 98),Z2699,Z2699⟩⟩,⟨⟨Z672,Z3546,(R (R (R Z7747 u40 40) u98 98) u104 104),Z672⟩,⟨(R u27 Z1396 27),Z4596,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2234,(R Z5481 u86 86),Z2234,Z2234⟩,⟨Z2860,Z6956,Z2860,Z2860⟩⟩,⟨⟨(R u8 Z791 8),Z3758,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R (R Z1550 u78 78) u86 86),(R Z5067 u78 78),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨Z2417,Z5750,Z2417,Z2417⟩,⟨(R u121 Z2979 121),(R Z7131 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3245,Z7350,(R u65 Z125 65)⟩,⟨(R Z1039 u68 68),(R Z4140 u78 78),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1808,(R Z5183 u78 78),Z1808,Z1808⟩,⟨Z2648,Z6154,Z2648,Z2648⟩⟩,⟨⟨(R Z507 u78 78),Z3351,(R (R Z7635 u40 40) u104 104),(R Z507 u78 78)⟩,⟨(R (R Z1251 u72 72) u86 86),Z4396,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u101 Z1998 101),Z5383,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2764,(R (R Z6618 u40 40) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z688,Z3595,(R Z7778 u108 108),Z688⟩,⟨(R u91 Z1429 91),Z4656,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2284 37),(R Z5507 u86 86),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2890,(R (R Z7001 u40 40) u104 104),Z2890,Z2890⟩⟩,⟨⟨Z830,Z3799,Z830,Z830⟩,⟨(R u91 Z1585 91),(R Z5085 u78 78),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2445,Z5774,Z2445,Z2445⟩,⟨Z3075,(R Z7157 u108 108),Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z272,Z3270,Z7399,Z272⟩,⟨Z1114,Z4208,Z1114,Z1114⟩,⟨(R u4 Z1838 4),(R Z5219 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2664,(R (R Z6319 u40 40) u104 104),Z2664,Z2664⟩⟩,⟨⟨(R u91 Z558 91),Z3390,(R (R Z7666 u40 40) u104 104),(R u91 Z558 91)⟩,⟨Z1345,Z4464,Z1345,Z1345⟩,⟨Z2135,Z5412,Z2135,Z2135⟩,⟨(R Z2802 u86 86),(R Z6891 u98 98),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z749,Z3641,(R (R Z7810 u40 40) u104 104),Z749⟩,⟨Z1501,Z4712,Z1501,Z1501⟩,⟨Z2341,Z5624,Z2341,Z2341⟩,⟨(R u121 Z2930 121),(R Z7043 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z905,Z3833,Z905,Z905⟩,⟨Z1629,(R Z5103 u78 78),Z1629,Z1629⟩,⟨(R u121 Z2516 121),Z5821,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u121 Z3137 121),Z7188,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3187,(R (R (R Z7249 u40 40) u98 98) u104 104),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),Z3881,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1654,(R Z5137 u78 78),Z1654,Z1654⟩,⟨Z2571,Z5871,Z2571,Z2571⟩⟩,⟨⟨(R u8 (R u4 Z364 4) 8),Z3294,(R (R Z7467 u40 40) u104 104),(R u8 (R u4 Z364 4) 8)⟩,⟨(R u85 Z1189 85),Z4288,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1892 101),(R Z5326 u86 86),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2687,Z6512,Z2687,Z2687⟩⟩,⟨⟨Z622,Z3495,(R (R Z7711 u40 40) u104 104),Z622⟩,⟨(R u91 Z1383 91),Z4548,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2221 u108 108),(R Z5466 u86 86),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2845,Z6934,Z2845,Z2845⟩⟩,⟨⟨Z775,Z3742,Z775,Z775⟩,⟨Z1521,Z5022,Z1521,Z1521⟩,⟨Z2382,Z5708,Z2382,Z2382⟩,⟨(R u57 Z2951 57),Z7092,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3206,Z7296,(R u1 Z42 1)⟩,⟨(R u4 Z1008 4),Z4092,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1736,(R Z5163 u78 78),Z1736,Z1736⟩,⟨Z2621,(R (R Z6072 u40 40) u104 104),Z2621,Z2621⟩⟩,⟨⟨Z475,Z3312,Z7537,Z475⟩,⟨(R u8 Z1218 8),(R Z4344 u86 86),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z1940 101),Z5362,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 Z2729 101),(R Z6564 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z676,Z3568,(R Z7756 u98 98),Z676⟩,⟨(R u27 Z1400 27),Z4612,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2238,(R Z5491 u86 86),Z2238,Z2238⟩,⟨Z2866,Z6976,Z2866,Z2866⟩⟩,⟨⟨Z796,Z3775,Z796,Z796⟩,⟨(R u27 Z1554 27),(R Z5072 u78 78),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2429,Z5756,Z2429,Z2429⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7139,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3257,(R (R Z7362 u40 40) u104 104),(R u65 Z130 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R Z4155 u78 78),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨Z1815,(R Z5187 u78 78),Z1815,Z1815⟩,⟨Z2652,(R Z6196 u98 98),Z2652,Z2652⟩⟩,⟨⟨(R Z511 u78 78),Z3357,(R (R Z7645 u98 98) u108 108),(R Z511 u78 78)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4416,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2067 57),Z5394,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2774,(R (R Z6626 u40 40) u104 104),Z2774,Z2774⟩⟩,⟨⟨Z692,Z3603,(R (R (R Z7798 u40 40) u104 104) u108 108),Z692⟩,⟨(R Z1469 u21 21),Z4669,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2291 37),Z5552,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2898,(R (R Z7011 u40 40) u104 104),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z866 65),Z3813,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1592 91),(R (R Z5089 u78 78) u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2458,Z5779,Z2458,Z2458⟩,⟨(R Z3099 u108 108),Z7163,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86),Z3274,(R (R Z7426 u40 40) u104 104),(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86)⟩,⟨(R Z1169 u21 21),Z4228,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),Z5271,(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2670,Z6332,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z576 4),Z3417,Z7675,(R u4 Z576 4)⟩,⟨Z1353,Z4480,Z1353,Z1353⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5431 u86 86),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2806,Z6902,Z2806,Z2806⟩⟩,⟨⟨Z754,Z3647,(R (R Z7814 u40 40) u104 104),Z754⟩,⟨Z1505,Z4728,Z1505,Z1505⟩,⟨Z2348,Z5661,Z2348,Z2348⟩,⟨(R u121 Z2934 121),Z7051,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z909,Z3858,Z909,Z909⟩,⟨Z1634,(R Z5112 u78 78),Z1634,Z1634⟩,⟨(R u121 Z2529 121),Z5846,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u121 Z3144 121),Z7196,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3194,(R (R Z7257 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u91 Z970 91),Z3886,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1658,(R Z5150 u78 78),Z1658,Z1658⟩,⟨Z2582,Z6038,Z2582,Z2582⟩⟩,⟨⟨Z406,Z3299,(R Z7502 u98 98),Z406⟩,⟨Z1199,Z4301,Z1199,Z1199⟩,⟨(R u101 Z1898 101),Z5345,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2691,(R (R (R Z6537 u40 40) u98 98) u104 104),Z2691,Z2691⟩⟩,⟨⟨Z644,Z3510,(R (R Z7734 u98 98) u108 108),Z644⟩,⟨(R u91 Z1388 91),Z4564,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2226,(R Z5470 u86 86),Z2226,Z2226⟩,⟨Z2852,(R (R Z6938 u40 40) u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u8 Z779 8),Z3747,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1526,Z5052,Z1526,Z1526⟩,⟨Z2401,Z5716,Z2401,Z2401⟩,⟨(R u57 Z2955 57),Z7113,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3210,Z7311,(R u65 Z66 65)⟩,⟨Z1022,Z4108,Z1022,Z1022⟩,⟨Z1786,(R Z5172 u78 78),Z1786,Z1786⟩,⟨Z2630,Z6088,Z2630,Z2630⟩⟩,⟨⟨Z482,Z3316,(R (R Z7542 u40 40) u104 104),Z482⟩,⟨Z1223,(R Z4360 u86 86),Z1223,Z1223⟩,⟨(R u37 Z1970 37),Z5372,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2738 101),(R (R (R Z6602 u40 40) u104 104) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z680,Z3574,(R (R (R Z7769 u40 40) u104 104) u108 108),Z680⟩,⟨(R u91 Z1421 91),Z4624,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2242,(R Z5495 u86 86),Z2242,Z2242⟩,⟨Z2874,(R Z6985 u108 108),Z2874,Z2874⟩⟩,⟨⟨Z813,Z3783,Z813,Z813⟩,⟨(R u27 Z1564 27),(R Z5076 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2433,Z5761,Z2433,Z2433⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7147 u40 40) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3262,(R (R Z7373 u40 40) u104 104),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1106,(R Z4168 u78 78),Z1106,Z1106⟩,⟨Z1821,(R Z5191 u78 78),Z1821,Z1821⟩,⟨Z2656,(R (R Z6262 u40 40) u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u27 Z531 27),Z3375,(R Z7651 u98 98),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4432,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2100 121),Z5403,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2778,(R Z6648 u108 108),Z2778,Z2778⟩⟩,⟨⟨Z724,Z3616,(R (R (R Z7802 u40 40) u104 104) u108 108),Z724⟩,⟨Z1476,Z4684,Z1476,Z1476⟩,⟨(R u101 Z2311 101),Z5574,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2907,(R (R Z7015 u40 40) u104 104),Z2907,Z2907⟩⟩,⟨⟨Z884,Z3820,Z884,Z884⟩,⟨Z1606,(R (R Z5093 u78 78) u86 86),Z1606,Z1606⟩,⟨Z2465,Z5785,Z2465,Z2465⟩,⟨(R Z3103 u108 108),Z7172,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨Z326,Z3278,(R (R (R Z7445 u40 40) u98 98) u104 104),Z326⟩,⟨(R u85 Z1175 85),Z4248,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1875 37),Z5297,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2675,(R (R Z6370 u40 40) u104 104),Z2675,Z2675⟩⟩,⟨⟨(R u4 Z585 4),Z3433,(R Z7691 u98 98),(R u4 Z585 4)⟩,⟨Z1357,Z4500,Z1357,Z1357⟩,⟨(R Z2168 u98 98),(R Z5443 u86 86),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2813,(R Z6907 u98 98),Z2813,Z2813⟩⟩,⟨⟨Z759,Z3663,(R Z7819 u108 108),Z759⟩,⟨Z1509,(R Z4914 u78 78),Z1509,Z1509⟩,⟨Z2353,Z5676,Z2353,Z2353⟩,⟨(R u121 Z2939 121),Z7062,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z923,Z3862,Z923,Z923⟩,⟨Z1641,(R Z5116 u78 78),Z1641,Z1641⟩,⟨Z2553,Z5850,Z2553,Z2553⟩,⟨Z3160,(R (R Z7207 u40 40) u104 104),Z3160,Z3160⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39226 ok39226)
