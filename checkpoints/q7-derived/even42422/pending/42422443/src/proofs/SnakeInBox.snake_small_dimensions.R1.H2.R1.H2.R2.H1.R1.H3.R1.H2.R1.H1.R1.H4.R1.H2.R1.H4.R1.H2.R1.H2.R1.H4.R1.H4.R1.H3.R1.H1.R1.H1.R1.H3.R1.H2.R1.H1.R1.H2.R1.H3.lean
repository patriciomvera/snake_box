import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s11878 : Store4 := (node (node (node (node (node (lf 155655) (lf 15906611405) (lf 3342661) (lf 14898937868)) (node (lf 51129237020685) (lf 70925010329633) (lf 138554572406908) (lf 15972810820)) (node (lf 59926672416781) (lf 13503584176538449985582) (lf 87968916733984) (lf 59926672416781)) (node (lf 3959791645) (lf 1153060609606910172) (lf 11811553288) (lf 3959791645))) (node (node (lf 9961593097067773902854) (lf 16040714383) (lf 3514795) (lf 120952453627924)) (node (lf 122608365609119) (lf 1876069) (lf 1144046257351671838) (lf 15570108496)) (node (lf 16040452239) (lf 141303419314353) (lf 14898937907) (lf 16040452239)) (node (lf 12953575611) (lf 70927023841345) (lf 120952453726216) (lf 12953575611))) (node (node (lf 10182981059645553156114) (lf 6376087579) (lf 3416479) (lf 990879885126303776)) (node (lf 88521357631633) (lf 9076870068535266394278) (lf 1135039060378615872) (lf 88521357631633)) (node (lf 483379) (lf 1040503) (lf 129749619933192) (lf 483379)) (node (lf 141300197630113) (lf 3178765) (lf 1062971565098647560) (lf 141300197630113))) (node (node (lf 1286173) (lf 53332690034719) (lf 1134992877669023772) (lf 8191345257408394657840)) (node (lf 126455515512999) (lf 1925347) (lf 1466376) (lf 126455515512999)) (node (lf 1564823) (lf 17114816747) (lf 120952453234696) (lf 1564823)) (node (lf 5436399625) (lf 3440927) (lf 87965493886988) (lf 5436399625)))) (node (node (node (lf 2617368583) (lf 6376005711) (lf 3178833) (lf 720654010268516366)) (node (lf 1302559) (lf 70925010214945) (lf 6346436651858344083484) (lf 1153049056546455620)) (node (lf 1941677) (lf 140203773452463) (lf 1044923081459916832) (lf 1941677)) (node (lf 8389140533) (lf 115457138711704186634616894) (lf 129749620391944) (lf 8389140533))) (node (node (lf 113260302041231) (lf 51132995510293) (lf 3342701) (lf 87971265249306)) (node (lf 122606218043535) (lf 15638241507) (lf 1080987067414741036) (lf 999920069864292432)) (node (lf 35737416622121) (lf 1007667) (lf 1153042459476590643) (lf 35737416622121)) (node (lf 12819325103) (lf 141304359002361) (lf 14764703752) (lf 12819325103))) (node (node (lf 10330428900450345598984) (lf 14832853147) (lf 16107307019) (lf 1071944679626932256)) (node (lf 123708011454609) (lf 136905372803303) (lf 1144046261780856928) (lf 123708011454609)) (node (lf 1532083) (lf 2023655) (lf 720654007852449800) (lf 1532083)) (node (lf 1153027620231053472) (lf 3293453) (lf 1153049056546455560) (lf 1153027620231053472))) (node (node (lf 1946378261) (lf 105785658228184424664121374) (lf 131952670801960) (lf 990900775847247940)) (node (lf 15637749927) (lf 1639378441399517228) (lf 9529876494) (lf 15637749927)) (node (lf 12953526453) (lf 2072701) (lf 10334978056) (lf 12953526453)) (node (lf 7046995977) (lf 3326241) (lf 557068) (lf 7046995977)))) (node (node (node (lf 106507) (lf 7449862223) (lf 3375445) (lf 1044913185855406094)) (node (lf 52228882915343) (lf 141302345490593) (lf 9371720694350722990108) (lf 120959567364166)) (node (lf 61026184060943) (lf 9372022478413690945710) (lf 1044931877552939056) (lf 61026184060943)) (node (lf 8389042221) (lf 9445881521099734106334) (lf 13288128520) (lf 8389042221))) (node (node (lf 97317584773263) (lf 1761367) (lf 3482023) (lf 990876586591420442)) (node (lf 8191210140627843072142) (lf 16443580645) (lf 1080969475765305396) (lf 140752253354076)) (node (lf 106114751783081) (lf 2007251) (lf 87963077804040) (lf 106114751783081)) (node (lf 17114325151) (lf 9482770506746634698944) (lf 15972810760) (lf 17114325151))) (node (node (lf 1269787) (lf 12839366271999406669852) (lf 774702708455473176) (lf 130852622024736)) (node (lf 15369412777) (lf 1117024664621465768) (lf 3422715912) (lf 15369412777)) (node (lf 516147) (lf 141303956185273) (lf 1044913185854963720) (lf 516147)) (node (lf 126458200178887) (lf 3244303) (lf 78070694395916) (lf 126458200178887))) (node (node (lf 6241361947) (lf 8265145767599913156766) (lf 1135001673762045996) (lf 655428)) (node (lf 12483674284) (lf 8855504637150434525356) (lf 127550328561684) (lf 12483674284)) (node (lf 16711622825) (lf 8389501021) (lf 1062934181702746120) (lf 16711622825)) (node (lf 876635) (lf 3211569) (lf 140746078846988) (lf 876635)))) (node (node (node (lf 147337511018506) (lf 16040714439) (lf 3342685) (lf 84666958954516)) (node (lf 88521357615247) (lf 140752589668512) (lf 1144046257217454108) (lf 140750776959046)) (node (lf 16040468655) (lf 141303419363505) (lf 1466448) (lf 16040468655)) (node (lf 11658900736126495326236) (lf 9408965512754617893054) (lf 1062958370958917640) (lf 11658900736126495326236))) (node (node (lf 11812470929) (lf 1794139) (lf 3506553) (lf 999883785980477466)) (node (lf 10625756950164884652056) (lf 128108608643271) (lf 1080987068354265146) (lf 10625756950164884652056)) (node (lf 8855301943827497320616) (lf 16712114357) (lf 98312) (lf 8855301943827497320616)) (node (lf 8657575985) (lf 3227907) (lf 1062970465587003400) (lf 8657575985))) (node (node (lf 102815008792731) (lf 9298167940976811344076) (lf 774704907478728732) (lf 11811815472)) (node (lf 3154452519) (lf 16040960235) (lf 108859637678088) (lf 3154452519)) (node (lf 1564857) (lf 8523849851) (lf 84664140333064) (lf 1564857)) (node (lf 5436399685) (lf 3375385) (lf 720660604922314764) (lf 5436399685))) (node (node (lf 2214830093) (lf 70925010329693) (lf 131953878761530) (lf 14764703812)) (node (lf 15704998062) (lf 1957999) (lf 990876586591281178) (lf 15704998062)) (node (lf 1126004372998078618) (lf 141304224719069) (lf 990879885126008840) (lf 1126004372998078618)) (node (lf 1794255) (lf 3277117) (lf 122052099571724) (lf 1794255))))) (node (node (node (node (lf 9518817198302440800262) (lf 15839494349) (lf 3162443) (lf 15972810764)) (node (lf 6241361933) (lf 70925010313297) (lf 139654084034686) (lf 17180917828)) (node (lf 7315234829) (lf 13503584176538181550126) (lf 87966299349024) (lf 7315234829)) (node (lf 8389091373) (lf 1153060609204256988) (lf 5369266184) (lf 8389091373))) (node (node (lf 9961593105863866925062) (lf 184724396580942) (lf 3408231) (lf 130849266237460)) (node (lf 87421577519247) (lf 59930162520133) (lf 1080987067146305576) (lf 15838576720)) (node (lf 8781505959783715618958) (lf 1153054011731837104) (lf 15839158380) (lf 8781505959783715618958)) (node (lf 12953575599) (lf 70927023808577) (lf 122052099571720) (lf 12953575599))) (node (node (lf 10671562903) (lf 14967087323) (lf 3359103) (lf 999887084515262496)) (node (lf 106113677910161) (lf 1908841) (lf 1144046259633373248) (lf 106113677910161)) (node (lf 417827) (lf 974951) (lf 130849265778696) (lf 417827)) (node (lf 869299194036617376) (lf 3195149) (lf 1071978764487606280) (lf 869299194036617376))) (node (node (lf 18143888236557) (lf 69825498701855) (lf 774706006990356510) (lf 8781650074967428808752)) (node (lf 57727649128457) (lf 2056427) (lf 974856) (lf 57727649128457)) (node (lf 9076653869361316282518) (lf 17114816731) (lf 84666958954504) (lf 9076653869361316282518)) (node (lf 7047012361) (lf 3178785) (lf 990879885126008844) (lf 7047012361)))) (node (node (node (lf 4764852231) (lf 7449747535) (lf 3211601) (lf 9530015758)) (node (lf 18144022454287) (lf 12987084341976450695200) (lf 1080956280014962716) (lf 1153052355081388100)) (node (lf 15906250925) (lf 9372026984762366017742) (lf 96762392371248) (lf 15906250925)) (node (lf 4362444829) (lf 141304358985967) (lf 130849266237448) (lf 4362444829))) (node (node (lf 113261375783055) (lf 12544308438262509879316) (lf 3211631) (lf 8117288053041151606810)) (node (lf 122608365592719) (lf 15906676963) (lf 9298167914032467279916) (lf 1071977664975962192)) (node (lf 35737416605737) (lf 679987) (lf 78066265194504) (lf 35737416605737)) (node (lf 12819325087) (lf 141304359002337) (lf 14898937864) (lf 12819325087))) (node (node (lf 101165808427158) (lf 14967070875) (lf 16107307075) (lf 108862389141536)) (node (lf 8264866511433774596240) (lf 136904835899561) (lf 1135043461646352504) (lf 8264866511433774596240)) (node (lf 16443187381) (lf 2023639) (lf 891790796242665480) (lf 16443187381)) (node (lf 1153027619828400288) (lf 3326221) (lf 1071986461069115400) (lf 1153027619828400288))) (node (node (lf 51129237069845) (lf 105785658228184424395685918) (lf 810742500590780460) (lf 999907975236206660)) (node (lf 15637815465) (lf 13429788191944845590572) (lf 96760446189588) (lf 15637815465)) (node (lf 16711622837) (lf 70926889492573) (lf 990876586591076360) (lf 16711622837)) (node (lf 7047094281) (lf 3375401) (lf 122052099473420) (lf 7047094281)))) (node (node (node (lf 122891) (lf 6375989263) (lf 3178845) (lf 1152999578522910734)) (node (lf 86440483642843358226989070) (lf 141302345474209) (lf 1080959578549895196) (lf 122059079008326)) (node (lf 11142112670088899641358) (lf 132507192107241) (lf 135802974158916) (lf 11142112670088899641358)) (node (lf 8389042205) (lf 9445881521099734106302) (lf 990900775847247880) (lf 8389042205))) (node (node (lf 10738606222) (lf 122609976631495) (lf 3391859) (lf 1071941381092048922)) (node (lf 1318945) (lf 16443613413) (lf 9298167918430513791028) (lf 130856782774366)) (node (lf 97318524493969) (lf 9224480056518695862450) (lf 4563501064) (lf 97318524493969)) (node (lf 1581121) (lf 9482770504547611443392) (lf 17180917768) (lf 1581121))) (node (node (lf 85231410240267290920763402) (lf 12839492374438441861148) (lf 864774701003046936) (lf 8781641058972081029152)) (node (lf 1876137) (lf 1117024664621449384) (lf 87964353036296) (lf 1876137)) (node (lf 417831) (lf 1153058410315284712) (lf 1062927584632881160) (lf 417831)) (node (lf 14362984647) (lf 3293455) (lf 4563566604) (lf 14362984647))) (node (node (lf 18143888187405) (lf 9371954918371161129118) (lf 131953073455150) (lf 120952453726276)) (node (lf 15704899756) (lf 9298240007368015970476) (lf 140746078707732) (lf 15704899756)) (node (lf 1531963) (lf 114852675792889672658419804) (lf 1071941381091704840) (lf 1531963)) (node (lf 12175328519692063621130) (lf 3309873) (lf 13288128524) (lf 12175328519692063621130)))) (node (node (node (lf 1206988891270258698) (lf 13893165199) (lf 3162463) (lf 87965493886996)) (node (lf 122606352326811) (lf 6913040483) (lf 6346436652957855711262) (lf 8707854103567829532742)) (node (lf 131403519221903) (lf 141303419347177) (lf 974928) (lf 131403519221903)) (node (lf 11658900732827557789724) (lf 2105473) (lf 1071965570347876360) (lf 11658900732827557789724))) (node (node (lf 1812111379) (lf 6376104027) (lf 3187075) (lf 8191345245313766752282)) (node (lf 10625756967207516225564) (lf 131407277777095) (lf 1080987068756918336) (lf 10625756967207516225564)) (node (lf 8855234388183685070992) (lf 16980549861) (lf 120952453169160) (lf 8855234388183685070992)) (node (lf 8657575969) (lf 3358983) (lf 1071977664975962120) (lf 8657575969))) (node (node (lf 120409073901723) (lf 9298167940976811278492) (lf 810733704497758236) (lf 999895880608383024)) (node (lf 6912548903) (lf 15906726115) (lf 5369126920) (lf 6912548903)) (node (lf 1515687) (lf 8389615707) (lf 4563566600) (lf 1515687)) (node (lf 7047012421) (lf 3162395) (lf 84666958954508) (lf 7047012421))) (node (node (lf 51129505521677) (lf 53332690051105) (lf 1135009370343440442) (lf 14898937924)) (node (lf 1417261) (lf 13503584176538450182222) (lf 1044919782925033498) (lf 1417261)) (node (lf 4362559517) (lf 141304224653533) (lf 999887084514967560) (lf 4362559517)) (node (lf 1925327) (lf 3309885) (lf 130849266335756) (lf 1925327))))) (node (node (node (node (lf 1006706695) (lf 1695823) (lf 3195211) (lf 999920069864292364)) (node (lf 121506840682651) (lf 53332555735073) (lf 1144046256949018648) (lf 999920069864292420)) (node (lf 1450157) (lf 110621361574202983892762670) (lf 10737836064) (lf 1450157)) (node (lf 8389091357) (lf 2089087) (lf 557064) (lf 8389091357))) (node (node (lf 9961593105864873598986) (lf 119861130461395) (lf 3457383) (lf 655380)) (node (lf 105014032031887) (lf 64328745918533) (lf 8264952087519248678956) (lf 15972810832)) (node (lf 1450033) (lf 1153054011731804336) (lf 15972810803) (lf 1450033)) (node (lf 12953575583) (lf 70926889590849) (lf 130849266335752) (lf 12953575583))) (node (node (lf 14429708439) (lf 14832853203) (lf 3383707) (lf 1044923081460056096)) (node (lf 106113677893777) (lf 57731273498665) (lf 1117024664016584800) (lf 106113677893777)) (node (lf 417811) (lf 2040055) (lf 140746078388232) (lf 417811)) (node (lf 1153027620231119024) (lf 3244301) (lf 1153043558988234760) (lf 1153027620231119024))) (node (node (lf 2214830107) (lf 105785658228184424664186958) (lf 1008893187614048286) (lf 108857020432452)) (node (lf 10920940896786848227366) (lf 1941613) (lf 120952453488648) (lf 10920940896786848227366)) (node (lf 1515577) (lf 17114816699) (lf 891797393312530440) (lf 1515577)) (node (lf 7047094341) (lf 3211553) (lf 11811553292) (lf 7047094341)))) (node (node (node (lf 79187223900077411688054791) (lf 5436465167) (lf 3293521) (lf 990869989521653774)) (node (lf 52229017165851) (lf 141302345490653) (lf 6420241642551826022428) (lf 13288210502)) (node (lf 1433647) (lf 8855513644349823500462) (lf 11811577904) (lf 1433647)) (node (lf 8389140525) (lf 141304358887647) (lf 140746078846984) (lf 8389140525))) (node (node (lf 927837191354318991) (lf 14765695186) (lf 3285391) (lf 891797393312874522)) (node (lf 8191075032088930599054) (lf 134706081112293) (lf 1144046258291195948) (lf 1153049056546455632)) (node (lf 1369121227842879528) (lf 111830139851395718072385586) (lf 1342275592) (lf 1369121227842879528)) (node (lf 17114325179) (lf 141304359002305) (lf 15570108424) (lf 17114325179))) (node (node (lf 10738671766) (lf 1810525) (lf 131951864864796) (lf 10738073632)) (node (lf 8265006124671624773776) (lf 9150666052579048063144) (lf 1144050660901109880) (lf 8265006124671624773776)) (node (lf 134152768102578) (lf 13872496543863466164280) (lf 9529573384) (lf 134152768102578)) (node (lf 565315) (lf 3162383) (lf 1153052355081388040) (lf 565315))) (node (node (lf 1946378253) (lf 140202833862815) (lf 837764098355052588) (lf 1071965570347876420)) (node (lf 15637881001) (lf 9298240007368016167116) (lf 417812) (lf 15637881001)) (node (lf 12953526441) (lf 8658067565) (lf 999883785980035080) (lf 12953526441)) (node (lf 745551) (lf 3506473) (lf 129749620391948) (lf 745551)))) (node (node (node (lf 221195) (lf 7449731087) (lf 3195229) (lf 9530114062)) (node (lf 86441664369572614550798358) (lf 140752589668572) (lf 1080969474154692636) (lf 127556637229126)) (node (lf 12819243183) (lf 141303419363561) (lf 1466436) (lf 12819243183)) (node (lf 8388976669) (lf 9445881521099733975230) (lf 999907975236206600) (lf 8388976669))) (node (node (lf 11812348046) (lf 118211661586583) (lf 3252619) (lf 1153006175592677402)) (node (lf 53330676293663) (lf 1892455) (lf 1144046258828066868) (lf 140752387571806)) (node (lf 106114751783057) (lf 16980582645) (lf 108856348868616) (lf 106114751783057)) (node (lf 4362592305) (lf 9482761497348356702400) (lf 999920069864292360) (lf 4362592305))) (node (node (lf 85232590831888008332066826) (lf 12839492372788973043740) (lf 131951597060120) (lf 11811717168)) (node (lf 15369412781) (lf 1925227) (lf 96760446189576) (lf 15369412781)) (node (lf 417815) (lf 1153058410315284664) (lf 1071934784021839880) (lf 417815)) (node (lf 15436726471) (lf 3326223) (lf 5368872972) (lf 15436726471))) (node (node (lf 2214830101) (lf 1843297) (lf 131953476108340) (lf 127550328799300)) (node (lf 128655344124076) (lf 9298226494919463764140) (lf 792718200235491354) (lf 128655344124076)) (node (lf 12819325083) (lf 139105067180253) (lf 87965493886984) (lf 12819325083)) (node (lf 1695949) (lf 3424567) (lf 655372) (lf 1695949)))) (node (node (node (lf 1206988891270258698) (lf 16040845519) (lf 3318163) (lf 87966299193364)) (node (lf 105014166282383) (lf 15504023779) (lf 9150359766565317345310) (lf 14764703824)) (node (lf 11745419407) (lf 132507057856689) (lf 2023504) (lf 11745419407)) (node (lf 8523341871) (lf 70927023841401) (lf 1153030364848504840) (lf 8523341871))) (node (node (lf 29139004497941) (lf 6241869851) (lf 3219847) (lf 87966299488288)) (node (lf 10625756967207516209176) (lf 128108608413863) (lf 9298167925027583557696) (lf 10625756967207516209176)) (node (lf 8855301943827497320592) (lf 16980549813) (lf 122052099014664) (lf 8855301943827497320592)) (node (lf 141300197744817) (lf 3424519) (lf 1153042459476590600) (lf 141300197744817))) (node (node (lf 119857371906203) (lf 1826911) (lf 837755302262030364) (lf 130853695766576)) (node (lf 11745435815) (lf 1941739) (lf 12013142024) (lf 11745435815)) (node (lf 1515671) (lf 17114833147) (lf 5368872968) (lf 1515671)) (node (lf 4765294601) (lf 3195163) (lf 990876586591076364) (lf 4765294601))) (node (node (lf 6241394717) (lf 70925010329681) (lf 131954281414720) (lf 15570108484)) (node (lf 3288702989) (lf 13503584176538450182190) (lf 1153006175592538138) (lf 3288702989)) (node (lf 8389140539) (lf 139104664527069) (lf 1062937480237678600) (lf 8389140539)) (node (lf 1925339) (lf 3350935) (lf 140746078945292) (lf 1925339))))) (node (node (node (node (lf 1543626759) (lf 5436465223) (lf 3342667) (lf 1071978764487606284)) (node (lf 120957017759898) (lf 70925010313249) (lf 1080950782456741916) (lf 1071978764487606340)) (node (lf 15906250925) (lf 140203907735727) (lf 990879885126164512) (lf 15906250925)) (node (lf 4362510381) (lf 70927023726687) (lf 122052099473416) (lf 4362510381))) (node (node (lf 96217938927759) (lf 1744981) (lf 3309933) (lf 130849266335764)) (node (lf 122606218076303) (lf 130307766132963) (lf 8265006130714777223212) (lf 17180917840)) (node (lf 26941189365801) (lf 958515) (lf 1044956066809086003) (lf 26941189365801)) (node (lf 17114341567) (lf 14167680482238421270592) (lf 140746078945288) (lf 17114341567))) (node (node (lf 18143619751945) (lf 16846135515) (lf 3309953) (lf 1062937480237973536)) (node (lf 123708011454621) (lf 136904835916005) (lf 1135039062526099552) (lf 123708011454621)) (node (lf 1482931) (lf 2089207) (lf 693632409685573640) (lf 1482931)) (node (lf 1153027620231119008) (lf 3260685) (lf 1062977062656868360) (lf 1153027620231119008))) (node (node (lf 15944730714125) (lf 105784551419033653416149022) (lf 1134993977180651550) (lf 13288128580)) (node (lf 10920940896786378440712) (lf 1639370194860933164) (lf 127550328561672) (lf 10920940896786378440712)) (node (lf 4362543145) (lf 16846119099) (lf 84667764260872) (lf 4362543145)) (node (lf 5436383241) (lf 3277089) (lf 108856349327372) (lf 5436383241)))) (node (node (node (lf 2751668233) (lf 5302181903) (lf 3342673) (lf 999877188910612494)) (node (lf 52229017165839) (lf 123710025212065) (lf 1080958479038251036) (lf 990900775847329862)) (node (lf 61026184060967) (lf 9372026984762365821102) (lf 990888681219186736) (lf 61026184060967)) (node (lf 3557138461) (lf 141304358756543) (lf 108857020432392) (lf 3557138461))) (node (node (lf 113261375897743) (lf 16376365269) (lf 3309935) (lf 10335322138)) (node (lf 8191210140627843104910) (lf 15906709733) (lf 8265006135112823734324) (lf 122060555403356)) (node (lf 1369129474381430828) (lf 2056437) (lf 84664140267528) (lf 1369129474381430828)) (node (lf 17114325167) (lf 9482770506747171569856) (lf 15838576648) (lf 17114325167))) (node (node (lf 12349341849) (lf 68725987057755) (lf 711652313672171544) (lf 122056528871456)) (node (lf 1417385) (lf 1080992019110461608) (lf 1144052859924365436) (lf 1417385)) (node (lf 466995) (lf 141303956283625) (lf 999877188910170120) (lf 466995)) (node (lf 1459221260487139394) (lf 3211535) (lf 78069889089548) (lf 1459221260487139394))) (node (node (lf 51129237069837) (lf 122610245099679) (lf 131952939237420) (lf 1153030364848504900)) (node (lf 12550791341) (lf 9298240007368016167084) (lf 120952453488660) (lf 12550791341)) (node (lf 12953526425) (lf 8658067549) (lf 1044919782924828680) (lf 12953526425)) (node (lf 876623) (lf 3359023) (lf 130849266237452) (lf 876623)))) (node (node (node (lf 147336437276682) (lf 14966972615) (lf 3277149) (lf 8781650056275731136526)) (node (lf 86441664369572614550765582) (lf 1153045214564941984) (lf 1080987066340999196) (lf 129755660517446)) (node (lf 11879702671) (lf 132507192074417) (lf 655411) (lf 11879702671)) (node (lf 11658630516849915559964) (lf 9445881518900173848766) (lf 1044943972181000200) (lf 11658630516849915559964))) (node (node (lf 96767761850510) (lf 122609976533143) (lf 3449251) (lf 10335420442)) (node (lf 10625612834976808796184) (lf 108203214755541699262988326) (lf 1080969476167958586) (lf 10625612834976808796184)) (node (lf 7084346957107568115856) (lf 16712114405) (lf 5368807432) (lf 7084346957107568115856)) (node (lf 4362477601) (lf 3162371) (lf 1044956066809085960) (lf 4362477601))) (node (node (lf 85232590957988797898440714) (lf 139103322218653) (lf 711654512695427100) (lf 999895880608284720)) (node (lf 125356406571176) (lf 7449976939) (lf 108856349188104) (lf 125356406571176)) (node (lf 93696104730989123072213014) (lf 1121531563521933496) (lf 1152999578522468360) (lf 93696104730989123072213014)) (node (lf 126458200178887) (lf 3227925) (lf 122052099080204) (lf 126458200178887))) (node (node (lf 51129505521685) (lf 53332690051153) (lf 1135006071808557108) (lf 140746078945348)) (node (lf 15704998060) (lf 9298240007367613317292) (lf 84667764465690) (lf 15704998060)) (node (lf 16845856923) (lf 141304224719085) (lf 10737680392) (lf 16845856923)) (node (lf 1925325) (lf 3473719) (lf 120952453726220) (lf 1925325)))) (node (node (node (lf 1171471) (lf 14966972559) (lf 3375457) (lf 557076)) (node (lf 122606352326799) (lf 128658297356515) (lf 1080969474288910366) (lf 14898937936)) (node (lf 12819226767) (lf 141303419347121) (lf 14764703795) (lf 12819226767)) (node (lf 8523341855) (lf 70927023841377) (lf 655368) (lf 8523341855))) (node (node (lf 10182836931263069331474) (lf 6376087635) (lf 3391869) (lf 10737975328)) (node (lf 88521357631641) (lf 131407143526599) (lf 1117024661869101120) (lf 88521357631641)) (node (lf 434227) (lf 991351) (lf 127550328242184) (lf 434227)) (node (lf 141300197695665) (lf 3490055) (lf 1044957166320730120) (lf 141300197695665))) (node (node (lf 981886983952629915) (lf 69825498701915) (lf 131951865495580) (lf 140749300564016)) (node (lf 15503581351) (lf 1958123) (lf 16576544776) (lf 15503581351)) (node (lf 1564839) (lf 16980598971) (lf 163848) (lf 1564839)) (node (lf 7047094343) (lf 3408159) (lf 999883785980035084) (lf 7047094343))) (node (node (lf 1946329101) (lf 53332689952801) (lf 131956428898400) (lf 15838576708)) (node (lf 7315267629) (lf 13503516619794991923246) (lf 87965494042656) (lf 7315267629)) (node (lf 8389091381) (lf 1153060609606975708) (lf 1071944679626637320) (lf 8389091381)) (node (lf 128657491869900) (lf 3227973) (lf 14764703756) (lf 128657491869900))))))
set_option maxRecDepth 524288 in
private def p11878 : Prog := (q (q (ReplayFast.packedGroup 6 0x1a1e10582090d0d1cbe1b882d70d890ade06d829b85360ada396c20b044509ee03e827b04761b8a395c10103dd1bde15781f68497094c37b8418844b092c11982248e530d341e0472780da0d32392c6a30e4709b433f472180c6005a1bcc21b03a5074610c81d084db079c2d741b184da06c4165434f86f20d3a346c6970d1a079c333469783ba078433846658d2e07742d741df83be19942c144318812088a1a6c3db079a084c1a642a7821203da122c2a70489107e218841e8e3f0834012466583d2078c332434786920d1c185471d80da00720efc1e503be199a35fc2d704160ee220ec0050d7e0f02135c089046209aa1f7c10105d1015620e805484a3020417b86c704a107ce11d820903e50fae1f783ea8d8b1b1400e403b847a00ea38dc44304450bde040801685df01bc00b414d85960e440ac832f029907de17781f705ed1c660ec81dd0b3d0b0606f82c08ddb160401885768dbf0b7c379442d843600aa02cc05902f10e561ae8394880708ec216424788061bb208ac10503fa092412380f301ee045436f407b80f6005a38bc00307891c561ea840e8dfb110c00b46bb85ce1aec00c46c3813e00b235ec09f0df90d96088802486a7085436142f186ca06b41a9424384020bc20e1c2d705cd047612184ca815708441dc40a9823a070a052c0a90156058a051c0a501450086109808f004110fe01086bd002d0dfe1bf843e899b088426647138526096a368c2210da10c9610083248e230c7c387c37b05e51c361e58406864b0bc417a837b06491c2e1098424861b0b6410c831306191c2615c829e8e0f091c12486de8e0b0434381c2dd020e03ca090c121039514de03385368e030ddc1994355805603040174337835a0d941aa4157866e055a223c215088d1bfe16c831305e11bf610f82728df7045c0e546f9847a015a200c4010def0f2c00b46f5863a0abc17846db821a072a222c1a90dbd0ff618a83fd071a111201dc03b00d60152367c36702f11afe1e680208a6f00ec02a41d185760742223c0050d8511160fe830a88830434379443f8452073a21ec23d0076015a21dc2df04320c3615d830c886f0014010443582020062016c031023608840164425800a008a210c21b005d083e088820e869b02441a6841d8002008220dc2d702220c02014c21b0051101600283c1079a008a1ffc01507fd100e08286f487fb0874367434d802a109215bc343056d073e0e681ce867f0cfc1a6438986820e22029c01500a5015e00a805680ab005402a402580260092010c0130041005e0088016803b004400e43fb84421b6a1fbc2190a6d0a3610e828c876f10dc1db4399886e0e621eac3fd07a907ce21e81f2872f10841cb432d88820cb21fac441087d0036222800c87df11141f743bf883a111a1dec41d07f5000e21a8002877310ec1dc439388760e4a1ddc43b083507ce20281f28773100c0f9415787ee055a1dbc3f502ad00361dd800c87330ef40064397877e0032001c3b900050e4e1db8002841f083c00986be853b0d2414e4391868e0e421aac34707310d4e1a38392868b0d141a942cb868e0e5a0a6c34506a9051e0a3814c85830d2416041cb8212072a027c2cb009d1bd60188117013200b40fd80f28d8300c410d86c08de7041407941ff843207fa122c24704891bc60bb8332885f107421746ef820a035a376c105022e03c407981fb05c605e401646eb870e0c02374c35f01ed1b9e15a82ce8dcb0b5c18046e386e2094a35cc0ed02c5028e0518162848b0914199463b810e11621eec43d07b90d3e1a783b4878710f41e1462b82921ae2038c62b0c0a01c42ef462b80da020c31d436386c60e522f1c3f1025d070e08f8162835706940e180b082f305240d581788bbb178c03c806500fa17722f1c5e30bb3020c03885d88bc7178c036862a8dc30a1c12946df829205e20e1c15d03851b760db812e886706e40cc40cd86a20eca065c0cd019605bc0e2432d88660cb220ac4150815010602083d7886a0f5a36dc121061d1b6620783e987fa0fa2367c2910d9d10b613c825287f310b41fc43cb87fa0f2a36bc12101f10f9e21683e6882b10f420a430f85be0c3a36ac2df03fd0a36121838d051a09ca07cc2df01f11b4e1f9840c83df07bc36646d18062046c01543ff80c612fc01d83fe8d9f0e3413946cd8d8a006200dc3710206020c17486bb00351b1635d82e881c7038c366453785760752266c12100550fce20e83f28997080436244bf802201cc00b4427883a109a1cac3470729101e20381f288870f2c1fe840e8863111422144258482024402a43ff80aa0e0e1ed83c086ff0f2c1fe8400867706bc1864161868e0d741c840af86760dfa056c0ad02c202ba1c0c3c3087a0f921abc33d06fd0cde2188424866314dc29981d90a69072e16e80f282e30e0c1978380809f0d1419b8170809b013c0ae804c8393072c0ac81c8837f12fc26583a1099906f60df81bd02c508be21a83fe82bf057c0e2422d845a0cc4117417182e20d5a14ec0df053a0b02366c0190d9704b41f8c3c3087a0fc2364c11906191b1e1e38417885a105a362c2dd03fd1b0e08880228033004400c40238026008a360c11700551a660ee86988173011c05c46bf8016008a35ec3c1079b10ec1e643db88760f6a35dc427083a0f2235cc1ad06ca05e235bc221005d) (q (ReplayFast.packedGroup 6 0xc2408182fc8613079c30a42fd85fa0bd434642fd80320f041e681c1064203ac17e430585aa110421242fd83ce1a9410a8425021a041409c42f584320aec18b42ef856a0c12164c36b0dc10a961a0834305f50a6e1b685b280cf019c00b415185ae1aea024c0490cb2043e0f385808093043c351810f061201220a7c62b0dad01260a7810102a2043c00881cd0b3e1a9400c82d707920f040f4842707e610bc35083ef0172086c0ea829b0d3e0124055863700ba1a7214dc2b506d20c1c086812f05fa06cc1c283a10d4e0a441d8819785920eba0a8c10f029e1934351843507920fcc05c8039032e10b2087c14105860a6c0a781cd03ce07641778725020205442d8810f0b56082c10d81d5056a0a2a0a8c43507860f0400881cd043e027c2d8810f0842082c35f810d0472054214dc14f02821c9414d82a30436075415a843503ce0f2421785b1064e043401c842c854707640f3859085370b0c0ec81e705e9017e042805e812f0214124809685170b5c008801907920f041e1842f0d7e102c17d825f044508fe1c4841f0515043e21a83c308160f2421784270782040426c84d700220734028859b04460b5c35f81c305d20d6c15282a30656165412f823f0dca0bec196810f08460a6a195c239043e027c0a8810d060d0ca63658434864f082c39e430981720fdc01f404984220122183c21f013e00ba180c30706120b3217ac5ad05df0fdc2c842678462022439f41a383460712129c0470c49069e0d382ca833708240cd414584620512115c2770af5081e16b82e8832f04340cb419b85ae01220cbc0ff0db9055610d80e282a7079c27040b98d1a1c642c74015802a08f405c86bf081103a607486b882a30b5c205842b0e5a0c041c28738829f050c2fa4145811a0904133405f8492017a024c0150091050e0f385388283079c09fc1e50b5903d60dd80ba81cf01e403f861c80df01bc363823d00de094a071c3490696075a04bc09900bd024e041865280af01b403f855880a3082c103859a809f09dc14185c4801707d4005404984820ee201fc6a103d2167a011c31d0ded003616e811701e9000e084800309d2145c02b80b300460a8427a8003065605540a7814502a605441938143027e0734008850d03ce07940ec80fd00320f041e2839307ae08bc1cc8397001a073c1f083ed08720f6420880e7067e0124027809702820934036803f0455013e05980510132024c24d804f0939025e0a082ef07f9015e01184f5012e13d402b81e501fa00641e483bd01c5015e0f2805682830abc27d40e3883a0abc2844057855e1442011c02300ae038a079c0f7088a03ca071c20105ba0bd40e582a706ea111202bc02300ae017604282490132017204bc50b071e140a02bc4f50a1a03f400c83c9077a1074282404184fe1cc2011c4ed0a0e13d4275805705de01041f8836f09fa0c6c01140418082026407e83f106d20dbc26a84f3005e0c6c08684d101c613c202bc0b3000605540a2832902a20c9c0a0813f05ca03f400c83c907820ef41ed84ef09f201b402980570336065c12081b9012e0dcc1fa83de89df03f400c83c9077a050409f809909de01fc0cd819706d206e426a8529005e0c6c272810d01c6149a276c4f509da13da275c4eb0082143a28fc40b0e65141e27a81f706d2090c283804109d60fc60a0813f01fa020c1f84507828204fc28780fd00320f241de819b00fe13ba27bc50f0a0e0e3e07e841d071e006227ac0030df613a226dc71b002d13560fa81fb05e910f610886ea87fb0abc29343f985420da40fb43d182061cba1bec21d07f9006e008801a81430a4405042e182061c72123c031048d0b1608586f4856f0b1415b406b80d610f2153c2dd054d0816170829e801707ec179400386fa136c1fc800b039a004c0a281430396043400180fd00320f041e88392800713d426a8249000a132c102800286fb042416e84db04020fe400f82af03960a9c37f82f503520df4091815b01d2139e0a380d689b70fe427681cd002605140a1850f01fa00641e08393000a13921fcc1cb07a6043429283f9042a073400183d1800a139c0f284da804713dc0f284fa8007004c0a2814300060f4401143f9820e1d0c10083f8801701b400b83c1069a002c29084ed0e8a147a005c013039a1b3c002800b09ad1d1610b811c84b70924042825a8e8713b428f47418346048a39fc23b04cd1cf616b82fe89db0104276471780f60f0c36fc40b0171107607e841c85df01bc1778383028a050437c46cf828a050c38b801686770cec1854041828a04fc17b822900810dfe1bf82f68d930a0c1114041810201041e2441d828204fc03c81b7032d090e16e824287f30b7437a431785be0c5c364405b80b61b3a055c23b01550f4e08c86de835f06bc16543b7841a107400b41c7842a0f4a004c00700120eda0d2c1a5038d05ae0b5814687e300740cd838f87f20f1a139c12f07e20072050c38f014209ca369c6d3025d1cee0dc836f074d1ce613a827282cf04b40b3812e8bdb03f42f6473781fa020c00e40e1857a038205cc285044501de03b80b8833306e40cc4735881a1cd421781f105f50f4e1e98022882b105412943d387a610bc180419986de0662363c6c700391cd610d840d081210bc1dd826904ca0224118802f03ae043415a83028e6709dc398c2090445) (ReplayFast.packedGroup 6 0xed41c5870084f317dc13c85f887af07ac0f2858c87a317240f38688831306241e884b3030e12f21e8c191031a12ba0c4c4a509560624253422b850a08aa132c08f00f203d2118c23104c901561f283e307ba0f3402a43c580da1ca400b41a5816206921d9c06d07650ee604184da8767083413e834d086103d614080f48763042416781f68123023c04841998106066213cc2790bf90ebe1d583948753020c2b043a580fe187a1b6c36d08650e8e0be825480cf022411e8066848b0914121414f829e0fea0f9c1f30a3d0e8613e85b2873b0214065428985120d6a1ccc23b04ee1054399439780921532110c2210da9091612284ca872706dc0dd865e871f029c2c3438986de17220ecc1d90c950e0e14184da8633177431d4119863204621c0c26306de0a0c20a40f781e603da19fc2dd067d07660ec863e86ff020c371403b8112029c01d862886eb03f400c4373847a0ffa183c715060d0dae13f84da83271bf40fd418f8326063c238424f8022093c35f43678b8e0dc42db42a985521c220fdc20b03f50116059804483df040c0f74037809200da048c0910c510d961b7836d0b72077434d416383ce164a034c1a102c500be017807f00d2176a017c61900da174a015c02b018600ba0afc15b02bd068e0d1867305121902007c00f0b1502ae055867086c70abc1a4c0b701b10ca607e865e82d30404088832882c705a40e240df8692037c0b1435986d60a0c1ac436185b20c4c185412187a604821adc20d05a10d66395815c86a3131426383a509750d3e149832107690d2e104827d02bb1c6c21a40b182ba0564058433d867a051a0e1c101038610a41e58434826b04d4381430f80f60f0c18741f5820e07d4265433f859e0bca15ec23303ad093e12782bc830b0e7c0c2433987520e520b5c33902d50a1e0df816105e5098e10586c8847f0b5c10a840683bf101400c40e581ca14620d1c283050e18f20cec1a30172077a0c2c35904c6067c11f4179833a05e20c1c45908ba060c2304181830a11ec0c08470830b06540c2846c865b02dc33a803f816e00fa169c2af05a50cae03f8620862f03fc2f6430f841a1b7a183c08f055906fe1b0839081bb037409140f386ce03ca0d1c0b90cf905b60d181bf02da130a010c0210e2a0102182c42d060e00e20d1c38503450a7e100829e82cb085420d40ed85560592051c0ed0145008e085802285fb084439a42ef8702005a175c099006200a2171c10d08750b6e16b821105fd0afe08382dd04021c3a0b2c2bf02c90b0e185833b06c50af616b83ee856305cc15342ad842a0d920d1c1bf034605b61d1816c83470e74260416d874a133a098c13102da068a0e7c401039d019e29b838300cd0a7e1bd871283a7012401a41bd809a113a08cc21d023106760ce86b104ee1a9a0cec27904fa1a720bcc6b50d3e0a0c357416585b60a7a090c1210091054e10d81d4829708342124149821603ac15780d6827f148c089c149054d03c608280f08097012c03b40e582a6145205bc0b703ce01ca070c58703ca16fa02cc0a70149012e04480a4808b0164022804b016f04fc2c2404b80960164022807383d619f2025c1e700b1011602c80730b0a157c13885390436055410582d7097e0f241e181d303aa10bc20582b5057a010411181fb064e0bec13a810d070a108402284e1040e16cc0de804a80e7016434681e70c3e17a4023821b02aa082c16b84bf00e60f241e383c3085e0f9c2058041044607ec13a81d5056a0af419382fb021a0e142108089016e06cc28a86830cf6012e190804b0765016602c80d9807e19c202cc59f00b2040c2fa40a382960ac406b405981d6039417c8125022e1bcc08280f105c61a34210817902920b0c00f81550842038402c80a701460cdc0b280d881cb039c03a85d481b31224246849101b2067408983eb01c90916156824485d31c6410f86970b05087e0ec81e10b09047610f811c801b041c006406380c6005c1e1840b008107ee144822283eb07ec0fa871085cf0a6426442d18e360062167c6e901e5013e02785b504fa16f2163c10705e50ae61b784028537082c30b4119871a046418740a5822e1082025c3510149010e021804a85231a940f385b084e31c6412cc68d0b21081e34f81e70b55028612380a083b71a642d940b98172081c0ed8590840f16b405cc1e903ba1a52050c3d30142081c2cf40a1840e040c050861501721a9a103c1e70b62079c08180a100320f24213829b040d081615482b9040908be11b81d6844f041423741ef85ae0db403f86c481730db400c81ef07920f0421383cd060a0ba2050c0b9014200fa05cc0a1028102ae34e82290c49028608182fd0142070419080eb0526153405580b904e2169410a82d7069e041409c810d00320f241e28115084e10bc117829106a2139c15082c705d6073c0ea8369044e07d412c429187660b441c282ee84e30fdc05c40ab83820f4c081820d064200641e48427085e03ac2d8810505ae04e4173810d05421b9c17f40a1820603ac17e8321002207341e9831700320f0419584df0b4213742d282d7042a0ee40558239047a168c2b38291013615741bf82a105a60b3c1a880b9042e0af413880a1046e058a195c0190786102c1e48427078200440e685b105ae1afc39682e9049e16a218bc2fd0a990c2604183d085fb))) (q (q (ReplayFast.packedGroup 6 0x74c2fa8293020200641e083cd0b3e004c385810d01ad004e00282d7002604440e3825f08fd035e346843b0d49024e049872481ab0c1c39640d3843e199a064c1e70a99004e0e68013088d02be0248614812702bc03480930192082410f80d302b902be33882710127024c101806901aa074c06b80af03ce14ea057c449039a07cc16a8277016e02bc23f8219057607fc18581f907560dc424040d78412079c04f815c81ab17a403480930cf2082413b815c8127036403480d50bea10d41e483c107e610bc1e6859f0c2a024c10982e308490356024867081a709dc34840c9843e17ca062c27f0aed02f61bc8267084102be2ff860305ae07ca04fc2770b51027604186c706fd025e129859e8127145c28d8615007a1a92038c10d06aa1132034c2070cf500f608082d7022208540e1816906a6059410782ad02ce0bfc06d82b7000e067c0ab401387aa004a005c03d0d3e00f4005806900f201d42eb4069807a002c07486b303261802005c00b0c9e00f601e800b00d201c406b839b07260e1c14080e905320372038c6fb01d200f403480710016024c1c381bb05020e6c06e8107040203a41438097011e1744073849904ae0312049c1bb050217ec03c85a5002e0f1c1f380bd008e189a038c0690502002c1cd8297012601a401e869d00e208441c38281047601f415c841308320eec1e58269011e1bec03e80170ba101c614080e90d5617ec11d807d06de092a034c00b0c9a00f6005803d00d201c41cd80e9070e0a6413e839b025501a6074803d0bde0274174820904fa01a42f3409d81d2002c01e85ef070e09f41cd85cf0bc2023c0dd80dd012e069c0d8849e812f12840d284c280e303a4038409383920e4c25d407183ce150a037c079032501a6111821b070e082413e840901aa0bf41dd810d056a108413581d6807b00f40058069070e0804104827d073603a4111840b0786006407d828705cd01a6104827d01d2194411180790df9013e132807905dd00f613e800b073603a414b803d070e132406e833702c212e40be84c6807b002c104827d01d2024c26d400b807a1a7c005804f00d200f4124821f0996086c3494069813e013e01e800b009e1aa42fc80830df6196c07e801d07920ef41588198809f002c027803d01d201a403781e70a7901be074800b007a013c034806f03ce16d2037c28306de020c06940698bd61a1403486570e6e110c04b406985d6161c0f0866a809f00f4005804f0c7217e4354836f07361bec32d80fd02f201ba027c03d001603a40278605009e181c03885df047a0e02027c39b00e201a407e801d0786102c04b86b30e5a079c02740978d0e1b24342406980d2025c37d8660812f082c06340698df6198a01ec1130192080408580af024a02741c3800b073603a4042809705e212640dc84c300d206840e284b502de048c242803d0ba9048e07480fd021204d2089c0c9013f080404f40c9815e02740dc80c902160e1c1cd80e904f20a5406e40c9821602bc1c3839b01d203241658337034e0e440b08159065e051c08940c981fa042425640af813a002c37d8658813b002c1cd80e9015e032416581af013a108413840d5843609f41088387081a102417e842f07760ad421e81d703e208c2057c123073603a4057820101920cdc0df81a702c20a1c17680d502250326091810b04fa0e1c2648483019206e426140af824609f40858211070e002c1cd80e9015e0b2c0d7809d0842087c33486c9081a0efc39d40af815e042a091c1330246179209ac287095904ce0858387042209f411184db081610341e183bf003206540c583a68257037426481b302c205341a8410b81ae042c074827d041204ac301413187860dd2095c0fd05a1049e041839882471bec005410b801603a437d865c81db03f4076400b8736002a076c5e30031037626481a70975035e07486a481a3041c12240c785060ee2057c39b04fa0e1c14a84c88017031c074800b054e04240e581a901ba048c0ad80d1054e0d7c08480af067a035a069c24b03da0e0a063c0c7021603461b18242818f042c00582a703960d7c1ab80af01ae04c4099818708dd002e0f4800b0402031616e810905e5002e0ce810903ee034c07480c7034e002c0af80350e82049c32f80c5030201a40c7400b83ee0aac00580e9018e075416081350275031e08481f70566031c09580d101d904ae1a28179052a0d4409540c783ee034c07481f7027206bc159834502da0642062c0c5018e060a0fcc1f90585066607e8198846b03fc1b6422f85ba0ec20fec07f0751027e084833e8077027c01d409380f2024a079c1fd01e503de0fe80f6838308241454015841600520bfc17f064906260e0834e8027004c11f40e981d20ba412c41638d1e058c334412b8256197a0bfc0e90339044e0dc817e81db0a540bc818881d30d241eb811304320aec1b0835d06260b6419d8347055e03b411a822f01d20b3419a82bd066508d6189821905b20aec19d8361068e0abc18680ed072a0ebc19c83ad06020e2c074823503ad0f5e1a4831303d3042437b412b897612a409584a283230ed435685a703d219da093c46908de049c239418388fe120c1cf8480830306040c14187830e11f20c7c191031e11dc0ca846a8323116c22c819108c1061e0c3847482ff12dc258817f09810ed61eb83d08717) (ReplayFast.packedGroup 6 0x36406a802d085a16bc14880450dd9004e06a85a9002600ec06c80d5005a0f4c00a4031804a02ec08681b3027900562bb80150062150c18785548063012c29c40158242005437d8117003e087c039807b0046029403380a70b8601142e04023818a01142cc4015822e14c40ec8083014a029c03e401381aa00ec06c802d002a008c0438013003700cc0568457008615ec2b6808b0a9d004e37d8203022e087c0f28013044208e405c801b02c60fdc2db401b843e08ac00d83f7006214d200dc01b0a7d02e633283f70b8d004e00f802300e6004c2bc80950b75004e00f807300fa004c04ac0c1008a018c2e0407d8a6207642bd8067002d008e03e857900ca15aa00ac03b01b2035401680870bba079401180950066005408c817108c20d9c17a836503b500560e68291002a15a204ac02d03ca036406a801f012a0cc429f83f700e50256016820301b2035400b8095078e0a4420b8119044208e42bb87250b520b242d94095839a030400ac5770e4a00542d4402383ca177404386fb0066025416e8107059e008c23083890b6d025618f845e810b027c148403b805a035406c803b01c202e40a180dd010a092414f803f012a16ca070c0d901aa00b4073802d028600b406a80d9007602e40f28247022a03842b885c1078a154a070c20105ba07d416280e10ade15441d98190817300b406c80b901aa039e0508538817303542d7803b01b200b4100874505ba0b1405c40dd81421c9201dc02d01b200ec39280a10285025618e800a807700b406a80d9028616a407485b103fa005c1e1840b04c600fc04a803a81b7005c1e38417039e0fe412a40d981aa160206bc38d062a0c2a04cc201013103560f3802d805a1952068c2dd03960a740bf40cf82120a9c26580f702ea1c1a016c02d0b0902fe10f8598813f15dc0c985b280e714ac05f854280b7027c2da402d87a600b40728073019e02da006c21b014a003402d84ca819f034c3408679019e087c06b821b063a0342067c0cf0cfe011431f40cf8d82034a04cc37b063e0262039c02d01aa1a0403980330bd2036418e80db0c1a182410080790326033a06dc5e90066036410f867904b218fc03c83b7011e1d1433d40d98cfe18fc0818079020a064c23783210d05035605b802d0d0219e406c80d4819f033c30940d9863a036400582bf0d05036610f87450ccd035633c85e90cfe03ac16b861f020607bc0a886cd0d060a841b4818902d61bba010c3c9085e008419340cf86f60262016c02d0ca901f603e85d8818b087c2cd40c3843e1642060c629008a15c205fc541008a14c2009c5430b96004c2e140bd81d216c2048c2850aed010e0488042813b09dc2d5409985ba0b1a04ac31f0b6501de1bb81f68037040c00d406784ee08241e083bb017900c6081809c805b17a401680310b0a020c00b83c1079a019c03b831d007501de0f586110e0a052a033c3090cfd00c61e98680805b00b4018804b850a082c1dc403b81d60b4c0b58148806300b412386fb0612191a016c02d050a00c42ad858b05ee03a408d83c70d6e162420b808904f60e3c03b4031805a0f4c03d83c707ce0a1410f8623009619b2016c02d00621b442ba40318236020c10f801707820f6c1dd8031041209dc05e868c806300c40ec86c30cd500c608d86d10842186c01d8642805b087c3118649006200b4033407785ee0f1c1f3837300ee158a033c21f0cda18cc0338028805b0bac04c802d0cd900261cd8315001d001e0038001036a00241f08095047a0e8c37c401b803607c404e40b1813610d2017c209005d026e1e480d90781024e0dc80ec80ff03f403f827280bf0a3c04d805f02ea0e72038c10d077a03e40b98234806f083421f402f841a0a6a013c08306550076041806d0c61003e0078655001e043c007865880270dc4093400f802619fc0348013018a003c00e4021856a054a00ec039062e008400e821f0bc2179c02081b7006e10b200ec44b004e00741e1840b008207640a984cd056a0704324402788de009c216810d01de11e400c83c907e605ec097402780f20762010c0270bc214cc01085ce804f006406a83c9078209fc1f9842f079a140427f81d90aea182401e814b03d61924086843b0c89003e05880c500d2004c18b80db001e17c431a821f086a01b433783c904360ed4217815307ee0ad434581c100e20b6a007c0130bd2024c06d801301620314034821f062e053c0138061003a0f241e083f3085e00bc22580c1005210b40a980bf021a0ad422a812d064e003a060c62d033619b2017c0c10cce054c21082b5021a0c9c3404027829e00441498317005e10d422f848f0782037424380c3004e12542498129019e122a06ec497089a098435f868081b702c402e80928163004c0498069016200d4042845f074a17a206cc3f3085e0f3401e40d782aa144a06ac20902b902c62f4862f0162182a064c27f0c7d0316009867081631c9c1e082e08027004c39240af84fe0352021c549011a151a009c0690026010c05781428043001401040af841205740f380c48087010c009809780920322021c01303a6024c03480ff028600640f383c10e4e15a4042845f00fe157a01bc10d0da5004e35180af00d2004c01b80d7009202c401b864d035606dc04b804308a5035e326808f012e06f2009c6a7009218540348093007e)) (q (ReplayFast.packedGroup 6 0x8ec08480010036020412880db063605e2010c11d001e0d2400480e500420b7408482a70396047c0b9801b05ee0f0434683db06f2054c154806b046608dc06f802501461bc2013c01d007e003c0ee83f704b1000600080aa804b000431b40218002147200ec0010ce1006e000862480330004352401780021a9a009c0010a2d0046000851a801f00042cf400d80021852004c0010d39001e0008658800b000432640038bea0006000858503d6000433e800101a600042f48007000200b4001843502020f0c2058009000a10d41e083cd02020034340863f0c16083421b82890e2e0224341828d0cf100260018001005a0494003803505ca003c008800900060004016806906961a0a008c001005a000c0068680801f003421a83c1079a0f241de8101024a085c34082bb0c1608341ad8437029609d4044810d05be03e41be831102e606b434180cb00c208d2006c43507820f34223860a800f00340008006801b0034000802d0006049401c842d021a17a40108434801b00042f4800305ae082c17c821b000200b41728125086a04040ae86cd0792008413a8369085e04340a9830500560ad417d8385073e003c0cb8322800b0034002835a801b1824020860e800f0fdc3404003843e001c0018590800f1a34001c00300021612002c0c90cf5000e05b8001005a000c33f85e901d21a04002835302620f3a001c3f70e46000c00d80010c15000e00180010bd20004016837500020f0c20586810e5a000433c827700d1000e09f87230002000c10586808007085c000802d024a038c2f480030072003400880070c19003615781090bba08bc18c84db0636068c1944003840a0abc1538109001a05dc0138679045a136c14182250d06000c199400d803a18ac07984db04ea1af430540078e2e1822001c31b00ed00060a080030026000415d82708003001c00980010032005c0f382df001a050c2bb85b302020a22003c0070007004c00081250006002400b820d03ce009411183a100d1001e13880130576000c000812503a6006400381e705be003402f81430b6610d402b809300e20f22012c0010032079c012400d843a035a003c001002e003400c820d03ce00a429d800702b900a600b820d03ce050c38b8576801b00a40008019002e08340f38143001a0572014c1e70b52004c00c80030406079c06181e5043a00040f38143065a0d6415d81d10b661b54137837c804b102c1e184350a71004e0f380130b61005e0018001024a025a009c14300060004092804903ce004c105801902020b5c21a815d07920f041f9842f079a0a942a6811101360ab409780b509a5004e000801303ce14e412680b30416005c012810105ae10d40ae86cd07920f0421783cd02ca06141564025800616ba00bc003024a0e5a009c1e70a7200040f3800304160494024854d0222073407e801706b60f241e0842707e610bc1e680130032093c272803c803309b4001c0030545001e04885a8800703a40f385b1000e000c00081e70e8a00640348577015e153200cc01b000f079c29c820b0006079c2bb87170b51000e00181e70179000e0f385390006000400387450402079c034854d01fa04441ad8019012609d41e085b30e4e0dec12d8568800f006c001c1430416079c0fe84db001a000401281e7002e0f1c20b83c107b60f341e483f303fa000c059825d01fa15342af85a909c604441a982ad045203b40b38006804b079c10581fd09b60034000820b01fa00641e1840b044609d41e4842f07e6054c15a837902aa04940f382e5027e02dc18282370b52043405480c7060604bc2d9838503660c6c066401783fa005a011c2dd019e042426a805d059d006e10d80ce80270d041a183028023029c014400d813a016a000c01100260004124803b01b20354016800d043e14d40ec80c500de16740f28597064207d401180bf0066040c113400d805a035406c803b0026000401b8577001a00c4019802f003614f40f2827f011e010429f8409081e0f341f4871f021a041407581370366009405d401b805a035401b80d90076004c0008577001a00c40198079003500be017852b0a9e01e41b54031852200560228724801b0924006810703ea00cc02180310a8614f42a2808f004a0052018c043005e00c42e1804f0b9900c603c8017078e0f9c1e083cd00de07942e283d104fe023c01840438a5615540378556806f0004009803b01b20354016857700b21d140198025003716bc29c85b1013e0794081801b0659009603c80750a5900560fd86d901e90006000801187a60362000c011043e00ec06c80d5002a076402885650a6a152c036872101160f0401b83cd07b600040128053021a05cc0784015805a035406c803b0026004400a80330286015c0f28725065a0214081801b8642089a00ac745020e00bc0568033002a14bc298853d0a560194120808d04fe006c02a846508c602ec12b818d08cd005602b8017078200540258573008615b2018c31d0061012e0318068802b1524314834d0af500460168121005a035406c803b0026005410f801103b2159429a80630b29004600f81cd001a01cc00880950ae6170c390820904fe0f041dd814506f10046008857f0c5215f42bd820b05ae090438682e0808709fc105805709b5005610f80130076036406a8117023a005401181d8802b) (ReplayFast.packedGroup 3 0x1380010006006c0138009003e001400980110032002c39280b1000e040c00780470066013408284508017002400284bf07820f340138019042a1b6c212800e80130d240078009001a001c005868c801b003410a800f022203f40ef400b803a0284392831d01321d140058016801300740068215001e002417b83c1079a111c2128007021a02840e58724801b009c00c4001801a000400c8021000a005437d80008043091c000c00300020b94024801c800300043928007000a072c086801b036e01fa000c725001e00040118109055e034419681e302a60962000c349003a1c9401080690012))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11878 : (runProg 5 (evenMask 217) (s11878,get4 s11878 0) p11878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h8 h30 h36 h38 h44 h56 h66 h82 h85 h94 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s11878 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u101 Z1939 101),Z3641,(R (R (R Z7017 u44 44) u70 70) u108 108)⟩,⟨Z689,Z2445,(R (R Z4899 u8 8) u56 56),(R (R (R Z7752 u44 44) u98 98) u108 108)⟩,⟨Z1111,(R Z2830 u56 56),(R Z6311 u98 98),Z1111⟩,⟨(R u30 Z1508 30),(R Z3208 u94 94),(R (R (R Z6822 u44 44) u68 68) u108 108),(R u30 Z1508 30)⟩⟩,⟨⟨(R Z322 u8 8),(R u101 Z2000 101),Z3763,(R (R Z7251 u74 74) u98 98)⟩,⟨Z760,Z2541,(R Z5309 u56 56),(R (R (R Z7799 u44 44) u104 104) u108 108)⟩,⟨(R u85 Z1190 85),Z2903,(R (R Z6633 u44 44) u108 108),(R u85 Z1190 85)⟩,⟨(R u91 Z1580 91),Z3268,(R (R Z6857 u68 68) u104 104),(R u91 Z1580 91)⟩⟩,⟨⟨(R Z484 u2 2),(R u37 Z2291 37),Z3875,(R Z7447 u98 98)⟩,⟨Z805,Z2642,(R Z5748 u56 56),Z805⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z3012 27) 57),(R (R Z6728 u68 68) u70 70),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z1652,Z3372,(R Z6875 u68 68),Z1652⟩⟩,⟨⟨Z671,Z2386,(R Z4766 u8 8),Z7673⟩,⟨(R (R Z985 u67 67) u81 81),(R u101 (R u85 Z2745 85) 101),(R (R (R Z6002 u44 44) u68 68) u108 108),(R (R Z985 u67 67) u81 81)⟩,⟨(R u91 Z1388 91),(R u121 Z3142 121),(R (R Z6758 u68 68) u74 74),(R u91 Z1388 91)⟩,⟨(R u36 Z1825 36),Z3463,(R (R Z6936 u70 70) u98 98),(R u36 Z1825 36)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u37 Z1960 37),Z3689,(R Z7072 u98 98)⟩,⟨Z724,Z2455,Z5073,(R Z7765 u98 98)⟩,⟨(R u85 (R u82 Z1128 82) 85),Z2850,Z6333,(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u30 Z1513 30),Z3234,(R (R Z6845 u68 68) u98 98),(R u30 Z1513 30)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z2135,Z3817,(R (R Z7300 u44 44) u108 108)⟩,⟨Z768,(R u82 Z2571 82),(R Z5490 u56 56),(R Z7803 u104 104)⟩,⟨Z1206,(R u57 Z2925 57),Z6669,Z1206⟩,⟨(R u91 Z1590 91),Z3291,(R (R (R Z6863 u44 44) u68 68) u108 108),(R u91 Z1590 91)⟩⟩,⟨⟨(R Z590 u44 44),(R u101 Z2311 101),(R (R Z4033 u8 8) u56 56),(R Z7451 u98 98)⟩,⟨Z823,Z2678,(R Z5849 u56 56),Z823⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z3040 91) 121),(R Z6733 u68 68),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z1656 u94 94),Z3378,(R Z6880 u68 68),(R Z1656 u94 94)⟩⟩,⟨⟨(R u30 Z677 30),Z2406,(R (R Z4795 u8 8) u56 56),(R Z7735 u98 98)⟩,⟨(R u82 Z1019 82),(R (R Z2777 u38 38) u56 56),(R (R Z6141 u44 44) u108 108),(R u82 Z1019 82)⟩,⟨(R u91 Z1421 91),Z3158,(R (R (R Z6772 u44 44) u68 68) u108 108),(R u91 Z1421 91)⟩,⟨(R u36 Z1834 36),Z3475,(R (R (R (R Z6994 u44 44) u70 70) u98 98) u108 108),(R u36 Z1834 36)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R u37 Z1972 37),Z3707,(R Z7133 u98 98)⟩,⟨Z739,Z2471,Z5101,(R (R Z7776 u44 44) u108 108)⟩,⟨Z1158,Z2858,Z6477,Z1158⟩,⟨(R u30 Z1518 30),Z3258,(R (R (R Z6849 u44 44) u68 68) u108 108),(R u30 Z1518 30)⟩⟩,⟨⟨Z387,Z2170,Z3830,(R Z7356 u98 98)⟩,⟨Z775,(R u82 Z2582 82),(R Z5604 u56 56),(R (R Z7822 u44 44) u108 108)⟩,⟨Z1232,(R u121 Z2933 121),(R (R Z6716 u68 68) u70 70),Z1232⟩,⟨(R u91 Z1598 91),Z3314,(R (R (R Z6867 u44 44) u68 68) u108 108),(R u91 Z1598 91)⟩⟩,⟨⟨Z618,(R Z2351 u38 38),(R Z4736 u8 8),(R (R Z7472 u44 44) u108 108)⟩,⟨(R u82 Z924 82),(R Z2698 u100 100),(R (R Z5961 u68 68) u74 74),(R u82 Z924 82)⟩,⟨(R u27 Z1367 27),Z3096,(R Z6744 u68 68),(R u27 Z1367 27)⟩,⟨(R (R Z1812 u97 97) u100 100),Z3385,(R (R Z6893 u70 70) u104 104),(R (R Z1812 u97 97) u100 100)⟩⟩,⟨⟨(R u30 Z681 30),Z2430,(R Z4811 u8 8),(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z2802,(R Z6217 u74 74),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u91 Z1429 91),(R u30 Z3178 30),(R Z6776 u68 68),(R u91 Z1429 91)⟩,⟨(R u37 Z1885 37),Z3546,(R (R Z7000 u70 70) u98 98),(R u37 Z1885 37)⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),(R u101 Z1996 101),Z3749,(R (R Z7178 u74 74) u98 98)⟩,⟨Z752,(R (R Z2486 u104 104) u108 108),(R Z5189 u56 56),(R (R Z7781 u44 44) u108 108)⟩,⟨(R u85 Z1178 85),Z2894,(R (R (R Z6602 u44 44) u104 104) u108 108),(R u85 Z1178 85)⟩,⟨(R u30 Z1524 30),Z3263,(R Z6853 u68 68),(R u30 Z1524 30)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u70 70) u104 104),Z2276,Z3863,(R Z7372 u104 104)⟩,⟨(R Z799 u8 8),Z2623,(R Z5689 u56 56),(R Z799 u8 8)⟩,⟨Z1249,(R u121 Z2976 121),(R (R (R (R Z6724 u44 44) u68 68) u70 70) u108 108),Z1249⟩,⟨(R u30 Z1621 30),Z3321,(R Z6871 u68 68),(R u30 Z1621 30)⟩⟩,⟨⟨Z647,Z2376,(R Z4753 u8 8),(R (R (R Z7660 u44 44) u104 104) u108 108)⟩,⟨(R u27 Z941 27),(R u101 Z2729 101),(R Z5995 u68 68),(R u27 Z941 27)⟩,⟨(R u91 Z1379 91),(R u57 Z3106 57),(R (R Z6748 u68 68) u74 74),(R u91 Z1379 91)⟩,⟨(R u36 Z1819 36),Z3432,(R Z6917 u70 70),(R u36 Z1819 36)⟩⟩,⟨⟨(R u30 Z685 30),Z2438,(R (R Z4845 u8 8) u56 56),(R (R (R Z7748 u44 44) u98 98) u108 108)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z2806,Z6269,(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R Z1496 u94 94),Z3196,(R Z6787 u68 68),(R Z1496 u94 94)⟩,⟨(R u101 Z1895 101),Z3602,(R (R Z7011 u70 70) u104 104),(R u101 Z1895 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z1957 u70 70) u98 98) u104 104),Z3661,(R (R (R Z7020 u44 44) u70 70) u108 108)⟩,⟨(R u30 Z691 30),Z2449,(R (R Z4900 u8 8) u56 56),(R (R (R Z7753 u44 44) u98 98) u108 108)⟩,⟨(R u30 Z1115 30),(R Z2831 u56 56),(R Z6317 u104 104),(R u30 Z1115 30)⟩,⟨(R u30 Z1509 30),(R Z3210 u94 94),(R (R (R Z6840 u68 68) u98 98) u104 104),(R u30 Z1509 30)⟩⟩,⟨⟨(R Z323 u8 8),(R (R (R Z2035 u8 8) u38 38) u56 56),Z3786,(R (R Z7255 u74 74) u98 98)⟩,⟨Z761,Z2547,(R Z5399 u56 56),(R (R (R Z7800 u44 44) u104 104) u108 108)⟩,⟨Z1199,(R Z2909 u104 104),(R (R Z6642 u44 44) u108 108),Z1199⟩,⟨(R u91 Z1584 91),Z3271,(R (R Z6858 u68 68) u104 104),(R u91 Z1584 91)⟩⟩,⟨⟨(R u91 Z544 91),(R u101 Z2304 101),Z3880,(R Z7448 u98 98)⟩,⟨Z811,Z2647,(R Z5749 u56 56),Z811⟩,⟨(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z3014 27) 57),(R (R Z6729 u68 68) u70 70),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z1653 u94 94),Z3373,(R Z6876 u68 68),(R Z1653 u94 94)⟩⟩,⟨⟨Z673,Z2392,(R Z4769 u8 8),Z7680⟩,⟨Z1008,(R u101 (R u85 Z2746 85) 101),(R (R (R Z6003 u44 44) u68 68) u108 108),Z1008⟩,⟨(R u91 Z1393 91),(R u121 Z3143 121),(R (R Z6769 u68 68) u98 98),(R u91 Z1393 91)⟩,⟨(R u36 Z1828 36),Z3469,(R Z6940 u70 70),(R u36 Z1828 36)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u37 Z1961 37),Z3690,(R (R (R Z7130 u44 44) u98 98) u108 108)⟩,⟨Z726,(R Z2458 u44 44),(R Z5084 u56 56),(R Z7768 u98 98)⟩,⟨(R u82 Z1134 82),Z2853,(R Z6461 u104 104),(R u82 Z1134 82)⟩,⟨(R u30 Z1514 30),Z3239,(R (R Z6846 u68 68) u98 98),(R u30 Z1514 30)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z2140 u44 44),Z3820,Z7301⟩,⟨Z770,(R u82 Z2574 82),Z5492,(R Z7806 u104 104)⟩,⟨Z1212,(R u57 Z2928 57),(R (R Z6713 u68 68) u70 70),Z1212⟩,⟨(R u91 Z1591 91),Z3293,(R (R (R Z6864 u44 44) u68 68) u108 108),(R u91 Z1591 91)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R u101 Z2317 101),(R (R Z4035 u8 8) u56 56),(R (R Z7454 u44 44) u108 108)⟩,⟨Z825,Z2688,(R Z5869 u56 56),Z825⟩,⟨(R u82 Z1348 82),(R u121 (R u91 Z3041 91) 121),(R Z6739 u68 68),(R u82 Z1348 82)⟩,⟨(R Z1658 u94 94),Z3380,(R Z6881 u68 68),(R Z1658 u94 94)⟩⟩,⟨⟨Z678,Z2407,(R Z4800 u8 8),(R Z7736 u98 98)⟩,⟨(R u82 Z1028 82),(R Z2778 u38 38),(R Z6185 u74 74),(R u82 Z1028 82)⟩,⟨(R u91 Z1424 91),Z3172,(R Z6773 u68 68),(R u91 Z1424 91)⟩,⟨(R u36 Z1837 36),Z3508,(R (R Z6996 u70 70) u98 98),(R u36 Z1837 36)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R u37 Z1973 37),Z3742,(R Z7136 u98 98)⟩,⟨Z745,Z2477,(R Z5111 u56 56),(R (R Z7777 u44 44) u108 108)⟩,⟨(R Z1169 u21 21),Z2886,(R Z6536 u98 98),(R Z1169 u21 21)⟩,⟨(R u30 Z1519 30),Z3259,(R Z6850 u68 68),(R u30 Z1519 30)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z2207,Z3835,(R Z7360 u98 98)⟩,⟨Z777,(R u82 Z2585 82),Z5636,(R (R Z7825 u44 44) u108 108)⟩,⟨Z1233,(R u121 Z2945 121),(R (R (R Z6721 u68 68) u70 70) u98 98),Z1233⟩,⟨Z1606,Z3315,(R (R (R Z6868 u44 44) u68 68) u108 108),Z1606⟩⟩,⟨⟨Z639,(R Z2353 u38 38),(R Z4740 u8 8),Z7477⟩,⟨(R u82 (R u66 Z925 66) 82),(R Z2699 u100 100),(R Z5969 u68 68),(R u82 (R u66 Z925 66) 82)⟩,⟨(R u27 Z1368 27),(R Z3099 u108 108),(R Z6745 u68 68),(R u27 Z1368 27)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z3388,(R (R (R Z6907 u70 70) u74 74) u98 98),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩⟩,⟨⟨Z682,Z2432,(R (R Z4822 u8 8) u56 56),(R (R Z7742 u98 98) u104 104)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z2803,(R Z6229 u74 74),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1447,Z3179,(R Z6777 u68 68),Z1447⟩,⟨(R (R u37 Z1888 37) u38 38),Z3550,(R (R (R Z7002 u44 44) u70 70) u108 108),(R (R u37 Z1888 37) u38 38)⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R u101 Z1997 101),Z3750,(R (R Z7192 u74 74) u98 98)⟩,⟨Z754,(R u57 Z2490 57),Z5193,Z7784⟩,⟨Z1184,Z2896,(R (R (R Z6603 u44 44) u104 104) u108 108),Z1184⟩,⟨(R u30 Z1525 30),Z3264,(R Z6854 u68 68),(R u30 Z1525 30)⟩⟩,⟨⟨(R u1 Z411 1),(R u37 Z2278 37),Z3866,Z7383⟩,⟨(R Z801 u8 8),Z2626,(R Z5734 u56 56),(R Z801 u8 8)⟩,⟨Z1250,(R u121 Z2977 121),(R (R Z6725 u68 68) u70 70),Z1250⟩,⟨(R u30 Z1622 30),Z3340,(R Z6872 u68 68),(R u30 Z1622 30)⟩⟩,⟨⟨Z660,Z2379,(R Z4755 u8 8),(R Z7662 u104 104)⟩,⟨(R u27 Z945 27),(R u101 Z2732 101),(R (R Z5997 u68 68) u104 104),(R u27 Z945 27)⟩,⟨(R u91 Z1380 91),(R u57 Z3111 57),(R (R (R Z6754 u68 68) u74 74) u98 98),(R u91 Z1380 91)⟩,⟨(R u36 Z1821 36),Z3441,(R (R Z6922 u70 70) u98 98),(R u36 Z1821 36)⟩⟩,⟨⟨Z686,Z2439,(R Z4847 u8 8),(R (R (R Z7749 u44 44) u98 98) u108 108)⟩,⟨Z1095,(R Z2827 u56 56),Z6277,Z1095⟩,⟨(R u30 Z1503 30),Z3198,(R Z6788 u68 68),(R u30 Z1503 30)⟩,⟨(R u101 Z1896 101),Z3603,(R (R Z7014 u70 70) u104 104),(R u101 Z1896 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1958,Z3663,(R Z7022 u70 70)⟩,⟨Z701,Z2450,(R Z5053 u56 56),(R Z7754 u98 98)⟩,⟨(R u85 (R u82 Z1122 82) 85),Z2832,(R (R Z6321 u44 44) u108 108),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u30 Z1510 30),Z3211,(R (R (R (R Z6841 u44 44) u68 68) u98 98) u108 108),(R u30 Z1510 30)⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z2112 u73 73) u97 97),Z3789,(R (R (R (R Z7265 u44 44) u74 74) u104 104) u108 108)⟩,⟨Z764,Z2558,Z5436,(R (R (R Z7801 u44 44) u104 104) u108 108)⟩,⟨Z1201,(R Z2910 u104 104),(R (R Z6645 u44 44) u108 108),Z1201⟩,⟨(R u91 Z1585 91),Z3277,(R (R Z6861 u68 68) u104 104),(R u91 Z1585 91)⟩⟩,⟨⟨(R u91 Z557 91),(R u101 Z2307 101),Z3881,(R Z7449 u98 98)⟩,⟨Z817,Z2651,(R Z5847 u56 56),Z817⟩,⟨(R u57 (R u27 Z1270 27) 57),(R u121 (R u91 Z3029 91) 121),(R (R Z6730 u68 68) u70 70),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z1654 u94 94),Z3375,(R Z6877 u68 68),(R Z1654 u94 94)⟩⟩,⟨⟨(R u30 Z674 30),Z2403,(R Z4777 u8 8),(R (R Z7733 u98 98) u104 104)⟩,⟨(R Z1011 u18 18),Z2753,(R Z6005 u68 68),(R Z1011 u18 18)⟩,⟨Z1394,(R u121 Z3144 121),(R Z6770 u68 68),Z1394⟩,⟨(R u36 Z1830 36),Z3470,(R (R (R Z6975 u44 44) u70 70) u108 108),(R u36 Z1830 36)⟩⟩⟩,⟨⟨⟨Z113,(R u37 Z1962 37),Z3694,(R Z7131 u98 98)⟩,⟨Z728,Z2464,Z5088,(R (R (R Z7769 u44 44) u104 104) u108 108)⟩,⟨Z1148,Z2855,(R (R Z6465 u44 44) u108 108),Z1148⟩,⟨(R u30 Z1515 30),Z3245,(R (R Z6847 u68 68) u98 98),(R u30 Z1515 30)⟩⟩,⟨⟨(R Z350 u69 69),(R (R (R Z2165 u74 74) u98 98) u108 108),Z3823,(R Z7353 u98 98)⟩,⟨Z772,Z2578,(R Z5505 u56 56),(R Z7814 u104 104)⟩,⟨(R (R Z1224 u8 8) u56 56),(R u57 Z2929 57),(R (R (R Z6714 u68 68) u70 70) u74 74),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u91 Z1592 91),Z3294,(R (R (R Z6865 u44 44) u68 68) u108 108),(R u91 Z1592 91)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),Z2329,(R Z4175 u56 56),(R (R (R Z7461 u44 44) u104 104) u108 108)⟩,⟨Z827,Z2695,(R Z5870 u56 56),Z827⟩,⟨(R (R Z1356 u74 74) u94 94),(R Z3076 u44 44),(R (R (R Z6741 u44 44) u68 68) u108 108),(R (R Z1356 u74 74) u94 94)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3382,(R Z6883 u68 68),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u30 Z679 30),Z2418,(R Z4801 u8 8),(R Z7739 u98 98)⟩,⟨(R u82 Z1030 82),Z2800,(R (R (R Z6205 u44 44) u74 74) u108 108),(R u82 Z1030 82)⟩,⟨(R u91 Z1425 91),(R u30 Z3173 30),(R Z6774 u68 68),(R u91 Z1425 91)⟩,⟨(R u37 Z1879 37),Z3514,(R (R Z6998 u70 70) u98 98),(R u37 Z1879 37)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R u37 Z1974 37),Z3743,(R (R (R Z7145 u44 44) u104 104) u108 108)⟩,⟨Z747,(R (R Z2482 u104 104) u108 108),(R Z5144 u56 56),(R (R Z7778 u44 44) u108 108)⟩,⟨(R u85 Z1176 85),Z2890,(R (R (R Z6542 u44 44) u98 98) u108 108),(R u85 Z1176 85)⟩,⟨(R u30 Z1520 30),Z3260,(R Z6851 u68 68),(R u30 Z1520 30)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u70 70) u104 104),Z2211,Z3854,(R Z7361 u98 98)⟩,⟨Z787,Z2594,(R Z5649 u56 56),(R (R Z7826 u44 44) u108 108)⟩,⟨Z1235,(R u121 Z2973 121),(R (R Z6722 u68 68) u70 70),Z1235⟩,⟨(R u30 Z1608 30),Z3316,(R Z6869 u68 68),(R u30 Z1608 30)⟩⟩,⟨⟨Z640,(R Z2354 u38 38),(R (R Z4747 u8 8) u56 56),(R (R (R Z7645 u44 44) u98 98) u108 108)⟩,⟨(R u82 Z927 82),Z2700,(R Z5981 u68 68),(R u82 Z927 82)⟩,⟨(R u27 Z1369 27),(R Z3101 u108 108),(R Z6746 u68 68),(R u27 Z1369 27)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z3390,(R (R (R Z6909 u70 70) u74 74) u104 104),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩⟩,⟨⟨(R u30 Z683 30),Z2435,(R (R Z4834 u8 8) u56 56),(R (R Z7744 u98 98) u104 104)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z2804,Z6245,(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u85 Z1487 85),Z3192,(R (R Z6783 u68 68) u98 98),(R u85 Z1487 85)⟩,⟨(R u101 Z1889 101),Z3575,(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R u101 Z1998 101),Z3756,(R (R Z7194 u74 74) u104 104)⟩,⟨Z758,(R u121 Z2516 121),Z5219,(R (R (R Z7797 u44 44) u104 104) u108 108)⟩,⟨(R u85 Z1186 85),Z2898,(R (R (R Z6604 u44 44) u104 104) u108 108),(R u85 Z1186 85)⟩,⟨(R u27 Z1571 27),Z3265,(R Z6855 u68 68),(R u27 Z1571 27)⟩⟩,⟨⟨Z471,(R u37 Z2285 37),Z3868,(R (R Z7445 u98 98) u104 104)⟩,⟨(R Z803 u8 8),Z2630,Z5736,(R Z803 u8 8)⟩,⟨Z1251,(R u121 Z2979 121),(R (R Z6726 u68 68) u70 70),Z1251⟩,⟨Z1641,Z3343,(R Z6873 u68 68),Z1641⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z2382,(R Z4756 u8 8),(R (R Z7671 u44 44) u108 108)⟩,⟨(R u91 Z967 91),(R u101 (R u85 Z2736 85) 101),(R (R Z5998 u68 68) u104 104),(R u91 Z967 91)⟩,⟨(R u91 Z1381 91),(R u121 Z3132 121),(R (R (R Z6756 u68 68) u74 74) u104 104),(R u91 Z1381 91)⟩,⟨(R u36 Z1822 36),Z3443,(R Z6926 u70 70),(R u36 Z1822 36)⟩⟩,⟨⟨(R u30 Z687 30),Z2443,(R (R Z4855 u8 8) u56 56),(R (R (R Z7750 u44 44) u98 98) u108 108)⟩,⟨(R u30 Z1109 30),(R Z2828 u56 56),Z6289,(R u30 Z1109 30)⟩,⟨(R u30 Z1504 30),Z3201,(R Z6790 u68 68),(R u30 Z1504 30)⟩,⟨(R u101 Z1901 101),Z3613,(R (R Z7015 u70 70) u104 104),(R u101 Z1901 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u37 Z1959 37),Z3670,(R Z7029 u70 70)⟩,⟨(R (R Z721 u70 70) u94 94),Z2451,(R Z5069 u56 56),(R Z7761 u98 98)⟩,⟨(R u85 Z1125 85),Z2841,Z6325,(R u85 Z1125 85)⟩,⟨(R u30 Z1511 30),Z3219,(R (R Z6843 u68 68) u98 98),(R u30 Z1511 30)⟩⟩,⟨⟨Z334,Z2117,Z3816,(R (R Z7270 u74 74) u104 104)⟩,⟨Z765,Z2568,Z5457,(R (R (R Z7802 u44 44) u104 104) u108 108)⟩,⟨Z1202,(R u57 Z2918 57),Z6657,Z1202⟩,⟨(R u91 Z1586 91),(R Z3288 u56 56),(R (R Z6862 u68 68) u104 104),(R u91 Z1586 91)⟩⟩,⟨⟨Z576,(R u101 Z2310 101),Z3891,(R Z7450 u98 98)⟩,⟨Z819,Z2675,(R Z5848 u56 56),Z819⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z3038 91) 121),(R Z6732 u68 68),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z1655 u94 94),Z3376,(R Z6878 u68 68),(R Z1655 u94 94)⟩⟩,⟨⟨Z676,Z2404,(R Z4782 u8 8),(R (R (R Z7734 u44 44) u98 98) u108 108)⟩,⟨(R Z1013 u18 18),(R (R Z2776 u38 38) u56 56),(R Z6013 u68 68),(R Z1013 u18 18)⟩,⟨(R u27 Z1399 27),(R u121 Z3150 121),(R (R Z6771 u68 68) u104 104),(R u27 Z1399 27)⟩,⟨(R u36 Z1831 36),Z3472,(R (R Z6992 u70 70) u98 98),(R u36 Z1831 36)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R u37 Z1971 37),Z3696,(R Z7132 u98 98)⟩,⟨Z733,Z2465,(R Z5098 u56 56),(R Z7770 u104 104)⟩,⟨Z1155,Z2856,Z6469,Z1155⟩,⟨(R u30 Z1517 30),Z3247,(R (R Z6848 u68 68) u104 104),(R u30 Z1517 30)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R (R Z2169 u74 74) u98 98) u108 108),Z3824,(R (R (R Z7355 u44 44) u98 98) u108 108)⟩,⟨Z774,(R u82 Z2580 82),Z5601,(R (R Z7818 u44 44) u108 108)⟩,⟨(R (R Z1225 u8 8) u56 56),(R u121 Z2931 121),(R (R Z6715 u68 68) u70 70),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u91 Z1597 91),Z3313,(R (R (R Z6866 u44 44) u68 68) u108 108),(R u91 Z1597 91)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),Z2332,(R Z4734 u8 8),(R (R Z7469 u44 44) u108 108)⟩,⟨(R u82 (R u66 Z921 66) 82),(R Z2696 u100 100),(R Z5871 u56 56),(R u82 (R u66 Z921 66) 82)⟩,⟨(R u27 Z1362 27),Z3089,(R Z6743 u68 68),(R u27 Z1362 27)⟩,⟨(R (R Z1737 u2 2) u38 38),Z3384,(R (R Z6891 u70 70) u98 98),(R (R Z1737 u2 2) u38 38)⟩⟩,⟨⟨Z680,Z2421,(R (R Z4809 u8 8) u56 56),(R Z7740 u98 98)⟩,⟨(R u85 Z1070 85),Z2801,(R Z6209 u74 74),(R u85 Z1070 85)⟩,⟨(R u91 Z1426 91),(R u30 Z3174 30),(R Z6775 u68 68),(R u91 Z1426 91)⟩,⟨(R u37 Z1880 37),Z3536,(R (R Z6999 u70 70) u98 98),(R u37 Z1880 37)⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),(R u101 Z1995 101),Z3746,Z7165⟩,⟨Z749,(R Z2485 u104 104),(R Z5174 u56 56),(R (R Z7779 u44 44) u108 108)⟩,⟨(R u85 Z1177 85),Z2892,(R (R (R Z6601 u44 44) u104 104) u108 108),(R u85 Z1177 85)⟩,⟨(R u30 Z1521 30),Z3262,(R Z6852 u68 68),(R u30 Z1521 30)⟩⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z2214,Z3861,(R (R (R Z7370 u44 44) u104 104) u108 108)⟩,⟨(R Z798 u8 8),Z2618,(R Z5659 u56 56),(R Z798 u8 8)⟩,⟨Z1248,(R u121 Z2974 121),(R (R (R Z6723 u68 68) u70 70) u104 104),Z1248⟩,⟨(R u30 Z1620 30),Z3317,(R Z6870 u68 68),(R u30 Z1620 30)⟩⟩,⟨⟨Z643,Z2371,(R Z4751 u8 8),(R Z7647 u98 98)⟩,⟨(R u82 (R Z931 u81 81) 82),(R u37 Z2703 37),(R Z5993 u68 68),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u27 Z1377 27),(R Z3102 u108 108),(R Z6747 u68 68),(R u27 Z1377 27)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3415,(R (R Z6912 u70 70) u74 74),(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨Z684,Z2437,(R Z4836 u8 8),(R (R Z7747 u98 98) u104 104)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z2805,(R Z6261 u104 104),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u85 Z1493 85),Z3195,(R (R (R Z6786 u44 44) u68 68) u108 108),(R u85 Z1493 85)⟩,⟨(R u101 Z1892 101),Z3577,(R (R Z7010 u70 70) u104 104),(R u101 Z1892 101)⟩⟩⟩,⟨⟨⟨Z300,(R u101 Z1999 101),Z3758,(R (R (R (R Z7250 u44 44) u74 74) u98 98) u108 108)⟩,⟨Z759,(R (R Z2537 u81 81) u97 97),(R Z5264 u56 56),(R (R (R Z7798 u44 44) u104 104) u108 108)⟩,⟨(R u85 Z1188 85),Z2900,(R (R Z6629 u44 44) u108 108),(R u85 Z1188 85)⟩,⟨(R u27 Z1572 27),Z3267,(R (R (R (R Z6856 u44 44) u68 68) u104 104) u108 108),(R u27 Z1572 27)⟩⟩,⟨⟨(R Z480 u2 2),(R u37 Z2287 37),Z3874,(R (R (R Z7446 u44 44) u98 98) u108 108)⟩,⟨Z804,Z2632,(R Z5747 u56 56),Z804⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z3003 27) 57),(R (R Z6727 u68 68) u70 70),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z1650,Z3347,(R Z6874 u68 68),Z1650⟩⟩,⟨⟨(R Z668 u69 69),Z2385,(R (R Z4764 u8 8) u56 56),(R (R Z7672 u44 44) u108 108)⟩,⟨(R u91 Z980 91),(R u101 (R u85 Z2742 85) 101),(R (R Z6000 u68 68) u104 104),(R u91 Z980 91)⟩,⟨(R u91 Z1387 91),(R u121 Z3138 121),(R (R (R (R Z6757 u44 44) u68 68) u74 74) u108 108),(R u91 Z1387 91)⟩,⟨(R u36 Z1824 36),Z3462,(R Z6927 u70 70),(R u36 Z1824 36)⟩⟩,⟨⟨(R u30 Z688 30),Z2444,(R (R Z4885 u8 8) u56 56),(R (R (R Z7751 u44 44) u98 98) u108 108)⟩,⟨(R u30 Z1110 30),(R Z2829 u56 56),(R Z6309 u98 98),(R u30 Z1110 30)⟩,⟨(R u30 Z1507 30),(R Z3207 u94 94),(R Z6791 u68 68),(R u30 Z1507 30)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3635,(R (R (R Z7016 u44 44) u70 70) u108 108),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11878 ok11878)
