import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s28048 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (node (lf 7315365933) (lf 8855473070163815612446) (lf 7315365933) (lf 7315365933)) (node (lf 181426532859970) (lf 13154312260) (lf 181426532859970) (lf 181426532859970)) (node (lf 70926084186193) (lf 9445669823322025230406) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 148437156880390) (lf 1144009971319988270) (lf 148437156880390) (lf 148437156880390)) (node (lf 11363716799950966136882) (lf 8412526040109193527340) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9076798001593970114710) (lf 81372987424776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2089207)) (node (node (lf 1269787) (lf 105564793733166) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 8855274923874838855732) (lf 68723839311931) (lf 68723839311931)) (node (lf 1144037465621446814) (lf 140747421515796) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70927023808625)) (node (node (lf 15369314467) (lf 136355548954736) (lf 15369314467) (lf 15369314467)) (node (lf 12953575613) (lf 9150593976835685220424) (lf 12953575613) (lf 12953575613)) (node (lf 7584129065) (lf 8781532962685419290638) (lf 7584129065) (lf 7584129065)) (lf 3244315))) (node (node (node (lf 1335443) (lf 3539297) (lf 1335443) (lf 1335443)) (node (lf 97318524477583) (lf 7379508369780556333096) (lf 97318524477583) (lf 97318524477583)) (node (lf 184725470445649) (lf 14899142750) (lf 184725470445649) (lf 184725470445649)) (lf 141303419117745)) (node (node (lf 29139004497941) (lf 94568469331996) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564851) (lf 9298023798844391161900) (lf 1564851) (lf 1564851)) (node (lf 16711950489) (lf 7305577260705321746440) (lf 16711950489) (lf 16711950489)) (lf 2072701)) (node (node (lf 51129237069845) (lf 125356808634426) (lf 51129237069845) (lf 51129237069845)) (node (lf 95509714830349899919687724) (lf 9372026952319524274228) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 17248821469) (lf 122057602613296) (lf 17248821469) (lf 17248821469)) (lf 116061638501487749844697152)) (node (node (lf 1026919682631024772) (lf 8855473066865280729112) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1613893) (lf 9298194964217533874272) (lf 1613893) (lf 1613893)) (node (lf 909419) (lf 8117459186528457113620) (lf 909419) (lf 909419)) (lf 3244337))) (node (node (node (lf 2617368583) (lf 3424627) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446959) (lf 8855337967672552390696) (lf 62126769446959) (lf 62126769446959)) (node (lf 46734814781461) (lf 891811142040076302) (lf 46734814781461) (lf 46734814781461)) (lf 2023603)) (node (node (lf 7822230220957885309060) (lf 123155906297886) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120705081) (lf 9298239971626505338924) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 8117504215927661133832) (lf 1810525) (lf 1810525)) (lf 141304224719037)) (node (node (lf 34636696870927) (lf 117661166649416) (lf 34636696870927) (lf 34636696870927)) (node (lf 9298010295745849426076) (lf 9150611983537613340730) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7852564549) (lf 129755526299716) (lf 7852564549) (lf 7852564549)) (lf 9482770506746634698944)) (node (node (lf 1384489) (lf 7084324429206577840156) (lf 1384489) (lf 1384489)) (node (lf 12027664485213765386246) (lf 9372081028500401651824) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1135039063399366828) (lf 7674728336952530599984) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3375425))) (node (node (node (lf 79791760605869319544422404) (lf 3359103) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 132504104607917) (lf 8855473075661373751336) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295802005) (lf 1071964475467087940) (lf 14295802005) (lf 14295802005)) (lf 7852433461)) (node (node (lf 1261038683667218440) (lf 136350717116456) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4094124059) (lf 9298059828740921819182) (lf 4094124059) (lf 4094124059)) (node (lf 138553499295900) (lf 114358739402766) (lf 138553499295900) (lf 138553499295900)) (lf 115457138711704186634747966)) (node (node (lf 15100797085) (lf 139652339056726) (lf 15100797085) (lf 15100797085)) (node (lf 12819325087) (lf 9298194946625347829824) (lf 12819325087) (lf 12819325087)) (node (lf 1108016365720846534) (lf 130856648556636) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3162383)) (node (node (lf 7181033517) (lf 9371954881531346681884) (lf 7181033517) (lf 7181033517)) (node (lf 4899512329) (lf 16577052686) (lf 4899512329) (lf 4899512329)) (node (lf 17114718383) (lf 7674737355146901635140) (lf 17114718383) (lf 17114718383)) (lf 3457353)))) (node (node (node (node (lf 155655) (lf 3539287) (lf 155655) (lf 155655)) (node (lf 130304812916909) (lf 7084324435803647606824) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712271) (lf 13288529990) (lf 1712271) (lf 1712271)) (node (lf 8657969201) (lf 9445732873716808532038) (lf 8657969201) (lf 8657969201))) (node (node (lf 1204243) (lf 1080973869248479299) (lf 1204243) (lf 1204243)) (node (lf 12416622741) (lf 7379535393577343860780) (lf 12416622741) (lf 12416622741)) (node (lf 15101255881) (lf 107761266884616) (lf 15101255881) (lf 15101255881)) (lf 8658034745)) (node (node (lf 10404368998033204142098) (lf 138550143057966) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33539064438813) (lf 8265006135112823734324) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329681) (lf 108861986488346) (lf 70925010329681) (lf 70925010329681)) (lf 70927023743041)) (node (node (lf 11611218053) (lf 139654620758136) (lf 11611218053) (lf 11611218053)) (node (lf 12953559225) (lf 9150611991234194735176) (lf 12953559225) (lf 12953559225)) (node (lf 8121098313) (lf 8117504219226196017166) (lf 8121098313) (lf 8121098313)) (lf 3408159))) (node (node (node (lf 4630585349) (lf 3244397) (lf 4630585349) (lf 4630585349)) (node (lf 855780697969049742) (lf 8855274917277769089064) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131956429430984) (lf 15838666860) (lf 131956429430984) (lf 131956429430984)) (lf 1153054011597390000)) (node (node (lf 83417800140907063963435012) (lf 116558702215196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564823) (lf 8412616112101741101100) (lf 1564823) (lf 1564823)) (node (lf 1117015867253227672) (lf 8781316786604770230280) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70926889361469)) (node (node (lf 12684861595) (lf 138550948364346) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021045) (lf 8855301948771138011194) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821457) (lf 107764756545596) (lf 17248821457) (lf 17248821457)) (lf 141304358969585)) (node (node (lf 6912548903) (lf 8264852999531353325596) (lf 6912548903) (lf 6912548903)) (node (lf 11953940559313576148996) (lf 9298276029010826690656) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 59930565189677) (lf 8781587009179482718228) (lf 59930565189677) (lf 59930565189677)) (lf 3391797))) (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446953) (lf 8486466136592473571368) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327135043605) (lf 1153019920428040206) (lf 64327135043605) (lf 64327135043605)) (lf 1859795)) (node (node (lf 10671562903) (lf 138549069316126) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 9297969756748374245422) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 8781641045777941495816) (lf 53332555767837) (lf 53332555767837)) (lf 139104664527069)) (node (node (lf 10551960982613777399830) (lf 131954818023496) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 8265042170506912530496) (lf 4362592303) (lf 4362592303)) (node (lf 134706081079493) (lf 120959567364166) (lf 134706081079493) (lf 134706081079493)) (lf 3195139)) (node (node (lf 3825541129) (lf 8412499009715336232988) (lf 3825541129) (lf 3825541129)) (node (lf 127007083520135) (lf 9127780360) (lf 127007083520135) (lf 127007083520135)) (node (lf 1957999) (lf 7674737344151785357360) (lf 1957999) (lf 1957999)) (lf 3547567))) (node (node (node (lf 110511187370119) (lf 3309953) (lf 110511187370119) (lf 110511187370119)) (node (lf 1080961229026328744) (lf 9372026945722454507560) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9003002017000365523092) (lf 1071965574978715718) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712114357)) (node (node (lf 10268893321) (lf 98967589650476) (lf 10268893321) (lf 10268893321)) (node (lf 105016045559963) (lf 8855446057362144362542) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701915) (lf 130851414065166) (lf 69825498701915) (lf 69825498701915)) (lf 141304358887647)) (node (node (lf 15101075613) (lf 136354475212896) (lf 15101075613) (lf 15101075613)) (node (lf 17114325151) (lf 9298276011418640646208) (lf 17114325151) (lf 17114325151)) (node (lf 7584145509) (lf 140752387571806) (lf 7584145509) (lf 7584145509)) (lf 3293455)) (node (node (lf 3959808035) (lf 8855473069064303984668) (lf 3959808035) (lf 3959808035)) (node (lf 110514274869385) (lf 12013748250) (lf 110514274869385) (lf 110514274869385)) (node (lf 70926084202605) (lf 9445624786226239815748) (lf 70926084202605) (lf 70926084202605)) (lf 3244363)))) (node (node (node (node (lf 548883) (lf 3293533) (lf 548883) (lf 548883)) (node (lf 4228259887) (lf 8264916056523206393896) (lf 4228259887) (lf 4228259887)) (node (lf 1958111) (lf 13959618640) (lf 1958111) (lf 1958111)) (node (lf 132507192107217) (lf 9445804936808404729936) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161191059) (lf 1144037459110920259) (lf 14161191059) (lf 14161191059)) (node (lf 466967) (lf 8855274919476792344620) (lf 466967) (lf 466967)) (node (lf 15101239497) (lf 122054918258696) (lf 15101239497) (lf 15101239497)) (lf 8523849851)) (node (node (lf 102815008792731) (lf 109963242962996) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221977629) (lf 9298023803242437673012) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585337444088905808) (lf 129752707727386) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 70926889590849)) (node (node (lf 15369314437) (lf 8855220865286147522584) (lf 15369314437) (lf 15369314437)) (node (lf 12953526449) (lf 9150666034429723279432) (lf 12953526449) (lf 12953526449)) (node (lf 13282196226605658701896) (lf 7305703368091958116372) (lf 13282196226605658701896) (lf 13282196226605658701896)) (lf 3162411))) (node (node (node (lf 13221568645) (lf 3211631) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959783715618958) (lf 8486367057400671240232) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107619411) (lf 15972884590) (lf 6107619411) (lf 6107619411)) (lf 2023669)) (node (node (lf 99516339658901) (lf 131951865233436) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361316282518) (lf 8265105209906579554348) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376104027) (lf 7231970428395444469768) (lf 6376104027) (lf 6376104027)) (lf 114852675792889672658288700)) (node (node (lf 121508719730843) (lf 117660629778496) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472877) (lf 8486403096093294919738) (lf 139101174472877) (lf 139101174472877)) (node (lf 6913040483) (lf 122058407919676) (lf 6913040483) (lf 6913040483)) (lf 141304224751841)) (node (node (lf 11342766215) (lf 7379454319987958022172) (lf 11342766215) (lf 11342766215)) (node (lf 116561655931012) (lf 9150621013826612281444) (lf 116561655931012) (lf 116561655931012)) (node (lf 13429734148749317144620) (lf 8781442897289941483546) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 11216124835161333678120) (lf 8486511172588747358248) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14295916741) (lf 891811144321777712) (lf 14295916741) (lf 14295916741)) (lf 2007157)) (node (node (lf 14429708439) (lf 102265856147496) (lf 14429708439) (lf 14429708439)) (node (lf 12953526441) (lf 8486367060699206123566) (lf 12953526441) (lf 12953526441)) (node (lf 12839366271999406669852) (lf 9445732839631948070920) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445872513900345131228)) (node (node (lf 14966579355) (lf 123159530176596) (lf 14966579355) (lf 14966579355)) (node (lf 4228243487) (lf 9298059838636526469184) (lf 4228243487) (lf 4228243487)) (node (lf 1099008066820260036) (lf 140750776959046) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3416479)) (node (node (lf 97318121824393) (lf 9150422815860589019164) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453701) (lf 846775145363636232) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503584177088541573222) (lf 8117504237917893689392) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3260741))) (node (node (node (lf 756688309476966532) (lf 15033172035) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 434227) (lf 7379481350381815316524) (lf 434227) (lf 434227)) (node (lf 12618104422856248672326) (lf 1153035865829670992) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16443547861)) (node (node (lf 1253525) (lf 116559775957036) (lf 1253525) (lf 1253525)) (node (lf 1126004373065261234) (lf 9371981913024715604014) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825498701855) (lf 103364025614356) (lf 69825498701855) (lf 69825498701855)) (lf 9445881521099733975230)) (node (node (lf 1008911880251736216) (lf 131956697071716) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 70922862567481) (lf 8486457146985404858440) (lf 70922862567481) (lf 70922862567481)) (node (lf 8121098343) (lf 7305577264003856629774) (lf 8121098343) (lf 8121098343)) (lf 3375385)) (node (node (lf 1342104577880981538) (lf 7822176178857304195102) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14027399365) (lf 11812134960) (lf 14027399365) (lf 14027399365)) (node (lf 7584211025) (lf 8781587035567761784900) (lf 7584211025) (lf 7584211025)) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 3154436111) (lf 8264925063722461151272) (lf 3154436111) (lf 3154436111)) (node (lf 1712209) (lf 14764925020) (lf 1712209) (lf 1712209)) (lf 132507191877809)) (node (node (lf 7748434236364146507923) (lf 123155503644696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564857) (lf 8265006130714777223212) (lf 1564857) (lf 1564857)) (node (lf 14295834777) (lf 5460875831733246869512) (lf 14295834777) (lf 14295834777)) (lf 17114833147)) (node (node (lf 102265051635858) (lf 139650057355316) (lf 102265051635858) (lf 102265051635858)) (node (lf 68723839311901) (lf 8855337974269622157364) (lf 68723839311901) (lf 68723839311901)) (node (lf 17248821471) (lf 107763951239216) (lf 17248821471) (lf 17248821471)) (lf 70926621089857)) (node (node (lf 810742502202294404) (lf 8855337958876459368472) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 565315) (lf 8855464092651374805076) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 8117450179329202356244) (lf 7449976939) (lf 7449976939)) (lf 3309867))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (node (lf 35737416622125) (lf 7822320299542938452008) (lf 35737416622125) (lf 35737416622125)) (node (lf 117661972979858) (lf 806241099852414990) (lf 117661972979858) (lf 117661972979858)) (lf 2007219)) (node (node (lf 7822122132367603810436) (lf 92369580261406) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825639449) (lf 9371954890327439704108) (lf 3825639449) (lf 3825639449)) (node (lf 8255168603) (lf 9445615746041636225032) (lf 8255168603) (lf 8255168603)) (lf 139105067180253)) (node (node (lf 121508719730837) (lf 131954281152576) (lf 121508719730837) (lf 121508719730837)) (node (lf 7084401006900703232156) (lf 8486457139288823463994) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1876069) (lf 108864805060676) (lf 1876069) (lf 1876069)) (lf 141303956250817)) (node (node (lf 11745419399) (lf 9150341751067296202780) (lf 11745419399) (lf 11745419399)) (node (lf 1630279) (lf 9150666050922397696102) (lf 1630279) (lf 1630279)) (node (lf 132507057823917) (lf 8117504225823265783834) (lf 132507057823917) (lf 132507057823917)) (lf 3440955))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 132503030849705) (lf 9371954888128416448552) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832804037) (lf 891816092325429308) (lf 14832804037) (lf 14832804037)) (lf 8389566565)) (node (node (lf 13745439023113) (lf 123156577386536) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622825) (lf 8412616113201252728878) (lf 16711622825) (lf 16711622825)) (node (lf 139103053717661) (lf 96766553096206) (lf 139103053717661) (lf 139103053717661)) (lf 9335178535360133824700)) (node (node (lf 14966579343) (lf 126458199326806) (lf 14966579343) (lf 14966579343)) (node (lf 12953575599) (lf 9371954901322555981888) (lf 12953575599) (lf 12953575599)) (node (lf 7449927719) (lf 130855843250256) (lf 7449927719) (lf 7449927719)) (lf 3178761)) (node (node (lf 101716705222793) (lf 8855337961075482624028) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120453641) (lf 1153019920025387016) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735783) (lf 8707854091473201627184) (lf 140203907735783) (lf 140203907735783)) (lf 3211591))) (node (node (node (lf 900812294652502150) (lf 1008901980485607470) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1466531) (lf 9371729710346070769708) (lf 1466531) (lf 1466531)) (node (lf 14967038163) (lf 1112519965682810988) (lf 14967038163) (lf 14967038163)) (lf 1040503)) (node (node (lf 12416393353) (lf 131952938975276) (lf 12416393353) (lf 12416393353)) (node (lf 1548349) (lf 7379535397975390371892) (lf 1548349) (lf 1548349)) (node (lf 69825364418591) (lf 120956211920916) (lf 69825364418591) (lf 69825364418591)) (lf 70927023841401)) (node (node (lf 1368227) (lf 131956831289446) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705601584) (lf 9371909869724328706120) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 8121016361) (lf 7674638246268285353998) (lf 8121016361) (lf 8121016361)) (lf 3490073)) (node (node (lf 1342130966965370914) (lf 9371720695450234617886) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 936859236700815496) (lf 12617441340) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856716849) (lf 9445723865418042146884) (lf 62129856716849) (lf 62129856716849)) (lf 3293521))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 155653) (lf 155653)) (node (lf 59927477755949) (lf 9372026940224896368670) (lf 59927477755949) (lf 59927477755949)) (node (lf 1712327) (lf 16577495108) (lf 1712327) (lf 1712327)) (node (lf 70926084186161) (lf 8191345269503022563398) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 148437157003279) (lf 900825483422752832) (lf 148437157003279) (lf 148437157003279)) (node (lf 93091568025198314593337364) (lf 8855247897879028072492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150857) (lf 84671522357256) (lf 14430150857) (lf 14430150857)) (lf 2023655)) (node (node (lf 32437673631771) (lf 123156980039726) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064504365) (lf 9297996781644673400884) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 96767358402586) (lf 1843297) (lf 1843297)) (lf 70927023808609)) (node (node (lf 12148121763) (lf 138554572243056) (lf 12148121763) (lf 12148121763)) (node (lf 12953575601) (lf 9371954905720602493000) (lf 12953575601) (lf 12953575601)) (node (lf 8121000009) (lf 8117459183229922230286) (lf 8121000009) (lf 8121000009)) (lf 3277083))) (node (node (node (lf 89070240841860) (lf 3309929) (lf 89070240841860) (lf 89070240841860)) (node (lf 131403519221927) (lf 8486313014205142695976) (lf 131403519221927) (lf 131403519221927)) (node (lf 1513271053890756680) (lf 16577708126) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 1153054011731837136)) (node (node (lf 46731190542357) (lf 102265050841116) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466535) (lf 9371810775139363586092) (lf 1466535) (lf 1466535)) (node (lf 16711753881) (lf 7674512142180183867400) (lf 16711753881) (lf 16711753881)) (lf 68727732019293)) (node (node (lf 51131384569883) (lf 126456320278586) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187765) (lf 7896071256936496496698) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843421) (lf 129754184122416) (lf 1843421) (lf 1843421)) (lf 141304359002361)) (node (node (lf 1026919682631073924) (lf 9298239960631389061144) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 55531042054213) (lf 9150666047623862812768) (lf 55531042054213) (lf 55531042054213)) (node (lf 876643) (lf 8191246162823429537812) (lf 876643) (lf 876643)) (lf 3309873))) (node (node (node (lf 4764852231) (lf 3506547) (lf 4764852231) (lf 4764852231)) (node (lf 35737416605737) (lf 9150485872852442087464) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327672045637) (lf 936847138313863182) (lf 64327672045637) (lf 64327672045637)) (lf 2056419)) (node (node (lf 2080579607) (lf 126454441230366) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 9372026947921477763116) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057755) (lf 8191291192222633558024) (lf 68725987057755) (lf 68725987057755)) (lf 141304224653533)) (node (node (lf 52228882915343) (lf 123158724870216) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808193998979228) (lf 9298185936127558189114) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307497681093) (lf 130855037943876) (lf 130307497681093) (lf 130307497681093)) (lf 9482770504547611443392)) (node (node (lf 2751782921) (lf 8855211860285916020764) (lf 2751782921) (lf 2751782921)) (node (lf 12027736542807803314182) (lf 9372081032898448162936) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131957302001836) (lf 8117450194722365145136) (lf 131957302001836) (lf 131957302001836)) (lf 3408193))) (node (node (node (lf 9740205152083657170950) (lf 3383707) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 132504104607913) (lf 9150620980841263448104) (lf 132504104607913) (lf 132504104607913)) (node (lf 16443416725) (lf 936857586157355078) (lf 16443416725) (lf 16443416725)) (lf 16980582645)) (node (node (lf 1261038683667202056) (lf 138549740404776) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4228341787) (lf 9371846805035894243374) (lf 4228341787) (lf 4228341787)) (node (lf 138553297895580) (lf 120955809267726) (lf 138553297895580) (lf 138553297895580)) (lf 115457138711704186634616894)) (node (node (lf 12953313433) (lf 125359358771296) (lf 12953313433) (lf 12953313433)) (node (lf 17114325179) (lf 9150666030031676768320) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365720846502) (lf 140752253354076) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211535)) (node (node (lf 3959791651) (lf 8486529180390187106332) (lf 3959791651) (lf 3959791651)) (node (lf 5436416009) (lf 9932529684) (lf 5436416009) (lf 5436416009)) (node (lf 1144046262788341934) (lf 8117459212916736180292) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3490121)))) (node (node (node (node (lf 286727) (lf 3178845) (lf 286727) (lf 286727)) (node (lf 15906349229) (lf 7379472340983537303592) (lf 15906349229) (lf 15906349229)) (node (lf 1827015) (lf 16577511494) (lf 1827015) (lf 1827015)) (node (lf 7583965233) (lf 8191345275000580702288) (lf 7583965233) (lf 7583965233))) (node (node (lf 1812111379) (lf 1080987063388209219) (lf 1812111379) (lf 1812111379)) (node (lf 12685058197) (lf 7822257251347178405932) (lf 12685058197) (lf 12685058197)) (node (lf 16711950551) (lf 108860778528776) (lf 16711950551) (lf 16711950551)) (lf 13872528070710259515448)) (node (node (lf 10404369013426501156891) (lf 139649654702126) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570860077) (lf 8412580087702768582708) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010313297) (lf 114359544709146) (lf 70925010313297) (lf 70925010313297)) (lf 70927023611969)) (node (node (lf 15369347241) (lf 139654889193596) (lf 15369347241) (lf 15369347241)) (node (lf 12953559217) (lf 8855473093253559795784) (lf 12953559217) (lf 12953559217)) (node (lf 8121098281) (lf 8781641049076476379150) (lf 8121098281) (lf 8121098281)) (lf 3440927))) (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176731410598) (lf 9297996775047603634216) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1728595) (lf 16577822828) (lf 1728595) (lf 1728595)) (lf 1007733)) (node (node (lf 83418980732527781374738436) (lf 123155772080156) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2023615) (lf 8486403088396713525292) (lf 2023615) (lf 2023615)) (node (lf 1117010369560772760) (lf 7231916385199915925512) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 68727329366109)) (node (node (lf 14832345243) (lf 139650460008506) (lf 14832345243) (lf 14832345243)) (node (lf 106115557138605) (lf 9298023806540972556346) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843409) (lf 108864268189756) (lf 1843409) (lf 1843409)) (lf 141304358969537)) (node (node (lf 6912598055) (lf 9371657643955939688476) (lf 6912598055) (lf 6912598055)) (node (lf 97926681115941660810297348) (lf 9372063005305799114848) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68727060930661) (lf 8781641052375011262484) (lf 68727060930661) (lf 68727060930661)) (lf 3522869))) (node (node (node (lf 10134560903) (lf 3408249) (lf 10134560903) (lf 10134560903)) (node (lf 11215908654132681343016) (lf 8855401018067335692328) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12544308438262509879316) (lf 936830091722645524) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1859763)) (node (node (lf 10671546515) (lf 139648580960286) (lf 10671546515) (lf 10671546515)) (node (lf 12416622761) (lf 7084387489496965791790) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 9445723832432693313544) (lf 68725987057693) (lf 68725987057693)) (lf 139104664527037)) (node (node (lf 10671579287) (lf 136352864600136) (lf 10671579287) (lf 10671579287)) (node (lf 4362592287) (lf 8412616123096857378880) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 122059079008326) (lf 16443613413) (lf 16443613413)) (lf 3227907)) (node (node (lf 10920724719606218145800) (lf 6862999529118679597084) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 15503909063) (lf 16577003528) (lf 15503909063) (lf 15503909063)) (node (lf 69826572574827) (lf 8117459201921619902512) (lf 69826572574827) (lf 69826572574827)) (lf 3178821))) (node (node (node (lf 110512261111943) (lf 11677491246) (lf 110512261111943) (lf 110512261111943)) (node (lf 1080969475564880044) (lf 9298275998224501112872) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1761367) (lf 1153030368271532102) (lf 1761367) (lf 1761367)) (lf 16980549861)) (node (node (lf 1253527) (lf 102266124582956) (lf 1253527) (lf 1253527)) (node (lf 138001394393243) (lf 8486529190285791756334) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690034719) (lf 140747018862606) (lf 53332690034719) (lf 53332690034719)) (lf 141304358887615)) (node (node (lf 15101075609) (lf 138553498501216) (lf 15101075609) (lf 15101075609)) (node (lf 1581121) (lf 9372062987713613070400) (lf 1581121) (lf 1581121)) (node (lf 8121016421) (lf 130857722298476) (lf 8121016421) (lf 8121016421)) (lf 3326223)) (node (node (lf 7181033507) (lf 9150620974244193681436) (lf 7181033507) (lf 7181033507)) (node (lf 14027399367) (lf 16577151002) (lf 14027399367) (lf 14027399367)) (node (lf 62129856946257) (lf 8117504248913009967172) (lf 62129856946257) (lf 62129856946257)) (lf 3260747)))) (node (node (node (node (lf 548899) (lf 3162463) (lf 548899) (lf 548899)) (node (lf 3288719375) (lf 8486276985408123666472) (lf 3288719375) (lf 3288719375)) (node (lf 1826959) (lf 16577593424) (lf 1826959) (lf 1826959)) (node (lf 132507192107185) (lf 8781650099156684619868) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10403111059) (lf 1135039055815114819) (lf 10403111059) (lf 10403111059)) (node (lf 516119) (lf 9297996777246626889772) (lf 516119) (lf 516119)) (node (lf 16711950549) (lf 129751499767816) (lf 16711950549) (lf 16711950549)) (lf 8389615675)) (node (node (lf 837756402579759250) (lf 123157382692916) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311925) (lf 7822320306140008218676) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101321437) (lf 130852219371546) (lf 15101321437) (lf 15101321437)) (lf 70926889525345)) (node (node (lf 12148121733) (lf 6862999526919656341528) (lf 12148121733) (lf 12148121733)) (node (lf 17248559289) (lf 9298239987019668127816) (lf 17248559289) (lf 17248559289)) (node (lf 13282160192310947151912) (lf 8117360107336654782484) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3195179))) (node (node (node (lf 1220741) (lf 3244399) (lf 1220741) (lf 1220741)) (node (lf 1071961176664227982) (lf 8855301938875533361192) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150867) (lf 16577839214) (lf 14430150867) (lf 14430150867)) (lf 2056437)) (node (node (lf 99516071190661) (lf 136349911810076) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 9371909854331165917228) (lf 1515577) (lf 1515577)) (node (lf 6241869907) (lf 7305793433487435923464) (lf 6241869907) (lf 6241869907)) (lf 114852565098911132447113276)) (node (node (lf 12684861589) (lf 123158187999296) (lf 12684861589) (lf 12684861589)) (node (lf 139101174472861) (lf 8855337977568157040698) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504023779) (lf 129754989428796) (lf 15504023779) (lf 15504023779)) (lf 141304224751809)) (node (node (lf 15503532199) (lf 8412471988117571960860) (lf 15503532199) (lf 15503532199)) (node (lf 125357748953220) (lf 9150666049822886068324) (lf 125357748953220) (lf 125357748953220)) (node (lf 13429788193594314407980) (lf 8117414153830718210074) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3522871))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 11216124835161333661736) (lf 8855446054063609479208) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14295916693) (lf 936847140595564592) (lf 14295916693) (lf 14295916693)) (lf 8389599349)) (node (node (lf 14429642887) (lf 105564391079976) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 8855301942174068244526) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861148) (lf 9445804897225986129928) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445872513900345131196)) (node (node (lf 10671546511) (lf 131955623329876) (lf 10671546511) (lf 10671546511)) (node (lf 8523341871) (lf 8855446067257749012544) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 120960238452816) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 12416589993) (lf 8265006121918684200988) (lf 12416589993) (lf 12416589993)) (node (lf 4899528773) (lf 882803942382665736) (lf 4899528773) (lf 4899528773)) (node (lf 13503521126143666995246) (lf 8191291214212866113584) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3293509))) (node (node (node (lf 900803497552822404) (lf 16107044931) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 483379) (lf 8486285994806401679404) (lf 483379) (lf 483379)) (node (lf 12618104422856248672278) (lf 1062971569863491678) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16443547829)) (node (node (lf 101715094446217) (lf 123156845821996) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150620029082) (lf 9372026949020989390894) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451415) (lf 107762072190996) (lf 69825364451415) (lf 69825364451415)) (lf 9445881518900173848766)) (node (node (lf 123158188507292) (lf 136354743648356) (lf 123158188507292) (lf 123158188507292)) (node (lf 70922862567473) (lf 8855392028460266979400) (lf 70922862567473) (lf 70922862567473)) (node (lf 7584145481) (lf 7674512145478718750734) (lf 7584145481) (lf 7584145481)) (lf 3408153)) (node (node (lf 1342130966160048162) (lf 8855193846986918133790) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 114912455598217) (lf 16577331248) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584210993) (lf 9445669822222513602628) (lf 7584210993) (lf 7584210993)) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 4228243471) (lf 8486285992607378423848) (lf 4228243471) (lf 4228243471)) (node (lf 1513271053890756680) (lf 16577691740) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 141303419347153)) (node (node (lf 1220629) (lf 131951596797976) (lf 1220629) (lf 1220629)) (node (lf 1515687) (lf 8412580083304722071596) (lf 1515687) (lf 1515687)) (node (lf 16711852185) (lf 7674485120582419595272) (lf 16711852185) (lf 16711852185)) (lf 16980598971)) (node (node (lf 102265185853586) (lf 105565599039546) (lf 102265185853586) (lf 102265185853586)) (node (lf 33538661785629) (lf 8855446060660679245876) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843423) (lf 108863462883376) (lf 1843423) (lf 1843423)) (lf 70926620958785)) (node (node (lf 1026919682631073954) (lf 8855401009271242670104) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 581699) (lf 8855473100950141190230) (lf 581699) (lf 581699)) (node (lf 893035) (lf 8191237155624174780436) (lf 893035) (lf 893035)) (lf 3326251))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 62125695688749) (lf 8265042157312772997160) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 846775145766289422) (lf 1744981) (lf 1744981)) (lf 2056439)) (node (node (lf 7822230220957885309074) (lf 102265185058846) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120639541) (lf 8855464070661142249516) (lf 8120639541) (lf 8120639541)) (node (lf 6376087579) (lf 7674737322161552801800) (lf 6376087579) (lf 6376087579)) (lf 139105067180221)) (node (node (lf 990895282651873428) (lf 136352327729216) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9298023808194401697964) (lf 9150539925943575281722) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6778806341) (lf 114362363281476) (lf 6778806341) (lf 6778806341)) (lf 141303419248833)) (node (node (lf 15503581351) (lf 9297915703657241051164) (lf 15503581351) (lf 15503581351)) (node (lf 56630687899719) (lf 9372026979807314968678) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104396091565) (lf 8191291202118238208026) (lf 139104396091565) (lf 139104396091565)) (lf 3522875))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (node (lf 132504104607919) (lf 8486529186987256873000) (lf 132504104607919) (lf 132504104607919)) (node (lf 16443482325) (lf 891820490371940420) (lf 16443482325) (lf 16443482325)) (lf 8389566549)) (node (node (lf 1261021641035644936) (lf 125355600674856) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16711622809) (lf 8486403089496225153070) (lf 16711622809) (lf 16711622809)) (node (lf 138553499295956) (lf 103363622961166) (lf 138553499295956) (lf 138553499295956)) (lf 9445872510601273245884)) (node (node (lf 14966841503) (lf 131955757547606) (lf 14966841503) (lf 14966841503)) (node (lf 12953575583) (lf 8855464081656258527296) (lf 12953575583) (lf 12953575583)) (node (lf 6912794663) (lf 140751448047696) (lf 6912794663) (lf 6912794663)) (lf 3211529)) (node (node (lf 828759099802173576) (lf 8412670146501176623132) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 4899528713) (lf 9529876494) (lf 4899528713) (lf 4899528713)) (node (lf 16175194343) (lf 8781713125362212110384) (lf 16175194343) (lf 16175194343)) (lf 3227975))) (node (node (node (lf 900812294652502148) (lf 1080959575597277230) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1466515) (lf 6862999537914772619308) (lf 1466515) (lf 1466515)) (node (lf 14430134471) (lf 1153051258992459884) (lf 14430134471) (lf 14430134471)) (lf 974951)) (node (node (lf 1253513) (lf 136350985551916) (lf 1253513) (lf 1253513)) (node (lf 35738222026805) (lf 7896044232040197341236) (lf 35738222026805) (lf 35738222026805)) (node (lf 12913288357932669026390) (lf 122055723565076) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 70927023841393)) (node (node (lf 1859747) (lf 136354877866086) (lf 1859747) (lf 1859747)) (node (lf 11806492703664705568816) (lf 8412724213885960978504) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 6912811049) (lf 8117360104038119899150) (lf 6912811049) (lf 6912811049)) (lf 3522841)) (node (node (lf 1417261) (lf 8855220868584682405918) (lf 1417261) (lf 1417261)) (node (lf 745539) (lf 16577429564) (lf 745539) (lf 745539)) (node (lf 8657969261) (lf 8707863109667572662340) (lf 8657969261) (lf 8657969261)) (lf 3342673))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 286725) (lf 286725)) (node (lf 12685025453) (lf 6641602578033813061672) (lf 12685025453) (lf 12685025453)) (node (lf 1827025) (lf 13288128563) (lf 1827025) (lf 1827025)) (node (lf 62129722499121) (lf 8781641079862801956934) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1215997190170861574) (lf 1008911876090257472) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 11363716797751741530132) (lf 9297969755648862617644) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16711868629) (lf 96766150443016) (lf 16711868629) (lf 16711868629)) (lf 2023639)) (node (node (lf 50031738740763) (lf 131953073193006) (lf 50031738740763) (lf 50031738740763)) (node (lf 33539064504349) (lf 9371783757939645825076) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690051153) (lf 103364428267546) (lf 53332690051153) (lf 53332690051153)) (lf 70927023808577)) (node (node (lf 15369412771) (lf 139654083887216) (lf 15369412771) (lf 15369412771)) (node (lf 17248559295) (lf 8486529204579442917448) (lf 17248559295) (lf 17248559295)) (node (lf 8120999977) (lf 8781541969884674048014) (lf 8120999977) (lf 8120999977)) (lf 3293467))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 105015240155279) (lf 8855247895680004816936) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101206729) (lf 15838576691) (lf 15101206729) (lf 15101206729)) (lf 1085498367919390896)) (node (node (lf 46732801155093) (lf 105563585773596) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466519) (lf 7822320301741961707564) (lf 1466519) (lf 1466519)) (node (lf 1117015867253227720) (lf 8117233999950018412552) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70926889492573)) (node (node (lf 51131384569877) (lf 131953878499386) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187741) (lf 8265006138411358617658) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101305041) (lf 130853695766576) (lf 15101305041) (lf 15101305041)) (lf 141304359002353)) (node (node (lf 1368103) (lf 9372026936926361485336) (lf 1368103) (lf 1368103)) (node (lf 11953940565910847266882) (lf 9298240000213807661152) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1007723) (lf 8117504222524730900500) (lf 1007723) (lf 1007723)) (lf 3326257))) (node (node (node (lf 4764917767) (lf 3539315) (lf 4764917767) (lf 4764917767)) (node (lf 62125695672361) (lf 9371846801737359360040) (lf 62125695672361) (lf 62125695672361)) (node (lf 51132995510293) (lf 1062947927880466446) (lf 51132995510293) (lf 51132995510293)) (lf 2056403)) (node (node (lf 5838675991) (lf 131951999451166) (lf 5838675991) (lf 5838675991)) (node (lf 8120639529) (lf 9372062976718496792620) (lf 8120639529) (lf 8120639529)) (node (lf 68725718605909) (lf 9445669789237164769288) (lf 68725718605909) (lf 68725718605909)) (lf 141304224653501)) (node (node (lf 52228882882575) (lf 125357748158536) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564735) (lf 9298194943326812946490) (lf 1564735) (lf 1564735)) (node (lf 15906676963) (lf 140750642741316) (lf 15906676963) (lf 15906676963)) (lf 9482761497348356702400)) (node (node (lf 3825606697) (lf 9150359765465805717532) (lf 3825606697) (lf 3825606697)) (node (lf 14430052551) (lf 9127223304) (lf 14430052551) (lf 14430052551)) (node (lf 138554573168812) (lf 8707746005082144538672) (lf 138554573168812) (lf 138554573168812)) (lf 3440961))) (node (node (node (lf 9740205152083657170948) (lf 3441023) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 864788446912544936) (lf 9371981909726180720680) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 121510330671253) (lf 1112503470458011718) (lf 121510330671253) (lf 121510330671253)) (lf 16712114405)) (node (node (lf 10268893333) (lf 139649252048936) (lf 10268893333) (lf 10268893333)) (node (lf 8254873627) (lf 8486466139891008454702) (lf 8254873627) (lf 8254873627)) (node (lf 1826911) (lf 122055320911886) (lf 1826911) (lf 1826911)) (lf 141304358985967)) (node (node (lf 15101075615) (lf 126458870415456) (lf 15101075615) (lf 15101075615)) (node (lf 12819226783) (lf 9298239982621621616704) (lf 12819226783) (lf 12819226783)) (node (lf 1108012517094375590) (lf 129757271130206) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3244303)) (node (node (lf 7181017123) (lf 8855464061865049227292) (lf 7181017123) (lf 7181017123)) (node (lf 12101424440460528091144) (lf 12013699092) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1974385) (lf 8191246189211708604484) (lf 1974385) (lf 1974385)) (lf 3162443)))) (node (node (node (node (lf 548871) (lf 3195229) (lf 548871) (lf 548871)) (node (lf 129754989985965) (lf 7822194198753371848744) (lf 129754989985965) (lf 129754989985965)) (node (lf 1958087) (lf 13959299123) (lf 1958087) (lf 1958087)) (node (lf 70926083956785) (lf 8781641085360360095824) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10134659219) (lf 1117015860944044099) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 8264979109117012951084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711868617) (lf 114358336749576) (lf 16711868617) (lf 16711868617)) (lf 17249018041)) (node (node (lf 10404369013426366930962) (lf 102266661453876) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723570860061) (lf 8486367063997741006900) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585337444088922204) (lf 120956614574106) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 70926889590897)) (node (node (lf 12148088965) (lf 8855211858086892765208) (lf 12148088965) (lf 12148088965)) (node (lf 141300197728433) (lf 9150620998433449492552) (lf 141300197728433) (lf 141300197728433)) (node (lf 7583899689) (lf 8707863079980758712334) (lf 7583899689) (lf 7583899689)) (lf 3522847))) (node (node (node (lf 10000343173) (lf 3342701) (lf 10000343173) (lf 10000343173)) (node (lf 1071953480082833550) (lf 7379562412976084877352) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5839167571) (lf 15972810803) (lf 5839167571) (lf 5839167571)) (lf 1007699)) (node (node (lf 83418980840616371454885892) (lf 125354795368476) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1368215) (lf 8855337969871575646252) (lf 1368215) (lf 1368215)) (node (lf 1117015867253129368) (lf 7674638242969750470664) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 68726792364093)) (node (node (lf 103914386186389) (lf 109964048269376) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557138589) (lf 9371810782835944980538) (lf 106115557138589) (lf 106115557138589)) (node (lf 2105569) (lf 114361826410556) (lf 2105569) (lf 2105569)) (lf 141304358904001)) (node (node (lf 11342766243) (lf 6346436651858344083484) (lf 11342766243) (lf 11342766243)) (node (lf 11953940565910645915652) (lf 9372081019704308629600) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68726792429613) (lf 8781650059574266019860) (lf 68726792429613) (lf 68726792429613)) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 11216124826914795126824) (lf 9150548923247225389096) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12544308434414017740820) (lf 936830094340128788) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1728691)) (node (node (lf 14429642899) (lf 94569274638376) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 8855274920576303972398) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556701) (lf 8707863076682223829000) (lf 68725718556701) (lf 68725718556701)) (lf 139104664395965)) (node (node (lf 10671579279) (lf 138551887888456) (lf 10671579279) (lf 10671579279)) (node (lf 8523358271) (lf 8486403099391829803072) (lf 8523358271) (lf 8523358271)) (node (lf 15906676933) (lf 129755660517446) (lf 15906676933) (lf 15906676933)) (lf 3318163)) (node (node (lf 11879653543) (lf 7084360458003596869660) (lf 11879653543) (lf 11879653543)) (node (lf 1035945575462789254) (lf 806225706286743560) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 69826572574767) (lf 8191246178216592326704) (lf 69826572574767) (lf 69826572574767)) (lf 3195205))) (node (node (node (lf 92919001325701) (lf 12885450816) (lf 92919001325701) (lf 92919001325701)) (node (lf 1080969475564880040) (lf 9372080988917983051816) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 52232641470535) (lf 1062963873282097232) (lf 52232641470535) (lf 52232641470535)) (lf 16980549845)) (node (node (lf 10268876937) (lf 105564659515436) (lf 10268876937) (lf 10268876937)) (node (lf 138001528610971) (lf 9150611976940543574062) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825498701911) (lf 84672327663636) (lf 69825498701911) (lf 69825498701911)) (lf 9445881521099734106334)) (node (node (lf 105563720745112) (lf 139653010145376) (lf 105563720745112) (lf 105563720745112)) (node (lf 35738356260913) (lf 9372081002112122585152) (lf 35738356260913) (lf 35738356260913)) (node (lf 6913040457) (lf 140753327095916) (lf 6913040457) (lf 6913040457)) (lf 3195157)) (node (node (lf 7181131823) (lf 9150666010240467468316) (lf 7181131823) (lf 7181131823)) (node (lf 114912455614601) (lf 11811577904) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856946225) (lf 8191291225207982391364) (lf 62129856946225) (lf 62129856946225)) (lf 3293515)))) (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7449485359) (lf 8855211866882985787432) (lf 7449485359) (lf 7449485359)) (node (lf 1958031) (lf 14764703795) (lf 1958031) (lf 1958031)) (node (lf 141303419363537) (lf 8781713150650979549278) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161207443) (lf 1144046255204073539) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123072213014) (lf 9371783753541599313964) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101239449) (lf 130851011411976) (lf 15101239449) (lf 15101239449)) (lf 8523833435)) (node (node (lf 86871888846994) (lf 131953475846196) (lf 86871888846994) (lf 86871888846994)) (node (lf 35738221912093) (lf 8265042163909842763828) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345490653) (lf 140747824168986) (lf 141302345490653) (lf 141302345490653)) (lf 70926889525313)) (node (node (lf 15369412781) (lf 9297996766251510611992) (lf 15369412781) (lf 15369412781)) (node (lf 17248559281) (lf 9372026963314640552008) (lf 17248559281) (lf 17248559281)) (node (lf 13282196226605658472488) (lf 7305793440084505690132) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 9150449844055423057960) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 17181335680) (lf 14295916691) (lf 14295916691)) (lf 2007267)) (node (node (lf 117110136316053) (lf 138548935098396) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543157) (lf 8855446056262632734764) (lf 4362543157) (lf 4362543157)) (node (lf 8255152219) (lf 7674728314962298044424) (lf 8255152219) (lf 8255152219)) (lf 141304224768237)) (node (node (lf 14832345237) (lf 125357211287616) (lf 14832345237) (lf 14832345237)) (node (lf 103915996946589) (lf 9298059835337991585850) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504007331) (lf 130854501072956) (lf 15504007331) (lf 15504007331)) (lf 141304224686273)) (node (node (lf 11745419427) (lf 8486258964412544385052) (lf 11745419427) (lf 11745419427)) (node (lf 1026937276696404100) (lf 9298276031209849946212) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13429788193594314358828) (lf 8781496940485470027802) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 132503030849709) (lf 9150593959243499175976) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510330785941) (lf 1062947930162167856) (lf 121510330785941) (lf 121510330785941)) (lf 8121131093)) (node (node (lf 7895918115861830975622) (lf 109962437656616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711688377) (lf 9298023799943902789678) (lf 16711688377) (lf 16711688377)) (node (lf 12839492372788973043740) (lf 81373390077966) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445872513900345000124)) (node (node (lf 14966579351) (lf 138552693194836) (lf 14966579351) (lf 14966579351)) (node (lf 8523341855) (lf 9150593972437638709312) (lf 8523341855) (lf 8523341855)) (node (lf 6913024071) (lf 122059750096976) (lf 6913024071) (lf 6913024071)) (lf 3547567)) (node (node (lf 11879653513) (lf 8855301932278463594524) (lf 11879653513) (lf 11879653513)) (node (lf 40136939708425) (lf 936847137911209992) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584177088541573166) (lf 8781587024572645507120) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3342661))) (node (node (node (lf 900812293645844612) (lf 864786790463569966) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1482931) (lf 8855220876281263800364) (lf 1482931) (lf 1482931)) (node (lf 12618104419007622332438) (lf 1153057309192093790) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16443416757)) (node (node (lf 10268876937) (lf 125355869110316) (lf 10268876937) (lf 10268876937)) (node (lf 1126003273486450842) (lf 9298276001523035996206) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 52232909938719) (lf 108861583835156) (lf 52232909938719) (lf 52232909938719)) (lf 9408965512754617893054)) (node (node (lf 123158188507288) (lf 138553766936676) (lf 123158188507288) (lf 123158188507288)) (node (lf 96718788228421268288241712) (lf 9150539933640156676168) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7584145449) (lf 8781316789903305113614) (lf 7584145449) (lf 7584145449)) (lf 3424537)) (node (node (lf 1342130966965370924) (lf 7895981169550786134046) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 13490495625) (lf 12616958003) (lf 13490495625) (lf 13490495625)) (node (lf 70926084202577) (lf 8191345268403510935620) (lf 70926084202577) (lf 70926084202577)) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 7449600047) (lf 8855220874082240544808) (lf 7449600047) (lf 7449600047)) (node (lf 184724396580936) (lf 14898937907) (lf 184724396580936) (lf 184724396580936)) (lf 141303419347121)) (node (node (lf 46730922074131) (lf 138548666662936) (lf 46730922074131) (lf 46730922074131)) (node (lf 1515671) (lf 8855301941074556616748) (lf 1515671) (lf 1515671)) (node (lf 16711950537) (lf 8117206978352254140424) (lf 16711950537) (lf 16711950537)) (lf 17114816699)) (node (node (lf 1286173) (lf 109963645616186) (lf 1286173) (lf 1286173)) (node (lf 68723570810925) (lf 8855473082258443518004) (lf 68723570810925) (lf 68723570810925)) (node (lf 17248821471) (lf 114361021104176) (lf 17248821471) (lf 17248821471)) (lf 70926084087873)) (node (node (lf 1026915284316078212) (lf 8486511163792654336024) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 680003) (lf 8855464099248444571744) (lf 680003) (lf 680003)) (node (lf 7449960547) (lf 8781532965983954173972) (lf 7449960547) (lf 7449960547)) (lf 3178801))) (node (node (node (lf 4764803079) (lf 3359091) (lf 4764803079) (lf 4764803079)) (node (lf 35737416622121) (lf 8412616109902717845544) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995625029) (lf 1112492471583473678) (lf 51132995625029) (lf 51132995625029)) (lf 2023651)) (node (node (lf 7822230218758660702340) (lf 109961766567966) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543145) (lf 8855473077860397006892) (lf 4362543145) (lf 4362543145)) (node (lf 6107586587) (lf 8117459179931387346952) (lf 6107586587) (lf 6107586587)) (lf 139105067049149)) (node (node (lf 1302559) (lf 138551351017536) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697948) (lf 9298122885732774887482) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7852630117) (lf 120959433146436) (lf 7852630117) (lf 7852630117)) (lf 9482770506747171700960)) (node (node (lf 15503515783) (lf 6641602571436743295004) (lf 15503515783) (lf 15503515783)) (node (lf 56630687883271) (lf 9298276037806919712880) (lf 56630687883271) (lf 56630687883271)) (node (lf 139104127590573) (lf 9445723842328297963546) (lf 139104127590573) (lf 139104127590573)) (lf 3326269))) (node (node (node (lf 9740205143286557491204) (lf 3441021) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 106114751766697) (lf 8855464068462118993960) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832803989) (lf 1112497972765573188) (lf 14832803989) (lf 14832803989)) (lf 8389566517)) (node (node (lf 1261038683667218452) (lf 126455112319016) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9150449853405299277976) (lf 8855337970971087274030) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123160135106716) (lf 107761669537806) (lf 123160135106716) (lf 123160135106716)) (lf 2089087)) (node (node (lf 8191210140077751713934) (lf 136353804124246) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 9298185939426093072448) (lf 17114341567) (lf 17114341567)) (node (lf 61029808365639) (lf 122060555403356) (lf 61029808365639) (lf 61029808365639)) (lf 3227913)) (node (node (lf 3154485283) (lf 8265105201110486532124) (lf 3154485283) (lf 3154485283)) (node (lf 5436416069) (lf 12013649934) (lf 5436416069) (lf 5436416069)) (node (lf 17114734831) (lf 7305793462074738245692) (lf 17114734831) (lf 17114734831)) (lf 3293511))) (node (node (node (lf 1171471) (lf 1116988373153112110) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 7084360466799689891884) (lf 1482805) (lf 1482805)) (node (lf 14430134423) (lf 1153052358504087662) (lf 14430134423) (lf 14430134423)) (lf 974935)) (node (node (lf 1515673) (lf 138550008840236) (lf 1515673) (lf 1515673)) (node (lf 35738222026797) (lf 8264979113515059462196) (lf 35738222026797) (lf 35738222026797)) (node (lf 12913288357932669026334) (lf 129752305074196) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 70927023841377)) (node (node (lf 11611218083) (lf 138553901154406) (lf 11611218083) (lf 11611218083)) (node (lf 11806492703664571351088) (lf 8486511190180933402696) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 8121098341) (lf 7231970431693979353102) (lf 8121098341) (lf 8121098341)) (lf 3162395)) (node (node (lf 4094042157) (lf 9150539910550412492830) (lf 4094042157) (lf 4094042157)) (node (lf 876611) (lf 13153894451) (lf 876611) (lf 876611)) (node (lf 7584194641) (lf 8117504250012521594950) (lf 7584194641) (lf 7584194641)) (lf 3391829))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 548869) (lf 548869)) (node (lf 15906250925) (lf 6862963506918730334248) (lf 15906250925) (lf 15906250925)) (node (lf 1958097) (lf 13289021510) (lf 1958097) (lf 1958097)) (node (lf 8657969233) (lf 9445723866517553774662) (lf 8657969233) (lf 8657969233))) (node (node (lf 95668115988614) (lf 1008916274136809539) (lf 95668115988614) (lf 95668115988614)) (node (lf 12685090997) (lf 7084387488397454164012) (lf 12685090997) (lf 12685090997)) (node (lf 14430150809) (lf 103363220307976) (lf 14430150809) (lf 14430150809)) (lf 2039929)) (node (node (lf 10404224882845128286226) (lf 136351119769646) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723570860085) (lf 7379562419573154644020) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329693) (lf 107762474844186) (lf 70925010329693) (lf 70925010329693)) (lf 70927023743073)) (node (node (lf 12148121769) (lf 138555109113976) (lf 12148121769) (lf 12148121769)) (node (lf 106115557171377) (lf 8855464086054305038408) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778593321) (lf 9445624756539425865742) (lf 6778593321) (lf 6778593321)) (lf 3326235))) (node (node (node (lf 1409359877) (lf 3195245) (lf 1409359877) (lf 1409359877)) (node (lf 131404458762415) (lf 7822257249148155150376) (lf 131404458762415) (lf 131404458762415)) (node (lf 132506252353737) (lf 15839158380) (lf 132506252353737) (lf 132506252353737)) (lf 1153054011731607728)) (node (node (lf 46732801187861) (lf 109961632350236) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564839) (lf 8265042159511796252716) (lf 1564839) (lf 1564839)) (node (lf 1008923978503880856) (lf 8191020976244990836744) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70926889492541)) (node (node (lf 10537361557) (lf 136351925076026) (lf 10537361557) (lf 10537361557)) (node (lf 139101174472891) (lf 8486367067296275890234) (lf 139101174472891) (lf 139101174472891)) (node (lf 17248821469) (lf 140749300564016) (lf 17248821469) (lf 17248821469)) (lf 141304359002305)) (node (node (lf 3154452519) (lf 7895918118056491204636) (lf 3154452519) (lf 3154452519)) (node (lf 11953868501719538221060) (lf 9372026976508780085344) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1941613) (lf 8191291198819703324692) (lf 1941613) (lf 1941613)) (lf 3375413))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446957) (lf 8855392010868080934952) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327672045589) (lf 1071955127135223822) (lf 64327672045589) (lf 64327672045589)) (lf 2056371)) (node (node (lf 5838725143) (lf 136350046027806) (lf 5838725143) (lf 5838725143)) (node (lf 8120639513) (lf 7084360467899201519662) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 8191345235418162102280) (lf 68725987057749) (lf 68725987057749)) (lf 141304224522429)) (node (node (lf 52231030431759) (lf 126457259802696) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362592315) (lf 7822320312737077985344) (lf 4362592315) (lf 4362592315)) (node (lf 15369789637) (lf 114362497499206) (lf 15369789637) (lf 15369789637)) (lf 3162371)) (node (node (lf 3288670217) (lf 7084333436405832597532) (lf 3288670217) (lf 3288670217)) (node (lf 15503794375) (lf 12013600776) (lf 15503794375) (lf 15503794375)) (node (lf 138554371768492) (lf 8781532981377116962864) (lf 138554371768492) (lf 138554371768492)) (lf 3522881))) (node (node (node (lf 92919001325703) (lf 3506559) (lf 92919001325703) (lf 92919001325703)) (node (lf 8855301943827497320616) (lf 9150666016837537234984) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 134704470204565) (lf 1062958375723958342) (lf 134704470204565) (lf 134704470204565)) (lf 16712114389)) (node (node (lf 84122774184073) (lf 95669054717996) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 8486511175887282241582) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690034775) (lf 129751902421006) (lf 53332690034775) (lf 53332690034775)) (lf 141304358985951)) (node (node (lf 12953297049) (lf 131956428636256) (lf 12953297049) (lf 12953297049)) (node (lf 17114325167) (lf 9372026958916594040896) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720617126) (lf 130856782774366) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3260687)) (node (node (lf 7181131821) (lf 9150611967044938924060) (lf 7181131821) (lf 7181131821)) (node (lf 13490512069) (lf 16577101844) (lf 13490512069) (lf 13490512069)) (node (lf 7584211053) (lf 8707755023276515573828) (lf 7584211053) (lf 7584211053)) (lf 3195211)))) (node (node (node (node (lf 286739) (lf 3277149) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 7895981175048344272936) (lf 1433647) (lf 1433647)) (node (lf 1630351) (lf 13960110160) (lf 1630351) (lf 1630351)) (node (lf 141303419363565) (lf 8781650092559614853200) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10403094675) (lf 1135030259721961539) (lf 10403094675) (lf 10403094675)) (node (lf 516153) (lf 8412553061706957799468) (lf 516153) (lf 516153)) (node (lf 14430052505) (lf 120955406614536) (lf 14430052505) (lf 14430052505)) (lf 1153058410315284664)) (node (node (lf 10404369013426501148690) (lf 105565196386356) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738221977645) (lf 8855301945472603127860) (lf 35738221977645) (lf 35738221977645)) (node (lf 1585337444088922192) (lf 122056126218266) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 70926889590881)) (node (node (lf 15369412777) (lf 7379481339386699038744) (lf 15369412777) (lf 15369412777)) (node (lf 17248559293) (lf 9371981927318366765128) (lf 17248559293) (lf 17248559293)) (node (lf 8120770601) (lf 8781343814799604269076) (lf 8120770601) (lf 8120770601)) (lf 3506473))) (node (node (node (lf 1122437) (lf 3162479) (lf 1122437) (lf 1122437)) (node (lf 1071961176731410574) (lf 8265006128515753967656) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6107603027) (lf 15973376110) (lf 6107603027) (lf 6107603027)) (lf 111830139851395718072385586)) (node (node (lf 99516071190675) (lf 126454307012636) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023591) (lf 9150485875051465343020) (lf 2023591) (lf 2023591)) (node (lf 1117015867118911640) (lf 8117360100739585015816) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 114852675792889672658419772)) (node (node (lf 121506572230805) (lf 116561118134336) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472885) (lf 8412616119798322495546) (lf 139101174472885) (lf 139101174472885)) (node (lf 17248821457) (lf 120958896275516) (lf 17248821457) (lf 17248821457)) (lf 141304224751857)) (node (node (lf 11745435815) (lf 6862945485923151052828) (lf 11745435815) (lf 11745435815)) (node (lf 125358554284229) (lf 8855473108646722584676) (lf 125358554284229) (lf 125358554284229)) (node (lf 13429788193594314408036) (lf 7305703371390492999706) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3408183))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 11216124835161333678124) (lf 8412724196293774934056) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14832804051) (lf 882803945067020336) (lf 14832804051) (lf 14832804051)) (lf 9224480056518695862450)) (node (node (lf 10671546503) (lf 95668786282536) (lf 10671546503) (lf 10671546503)) (node (lf 16711622837) (lf 8265006131814288850990) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861204) (lf 8781650052977196253192) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139104127525053)) (node (node (lf 12819095707) (lf 139651399532616) (lf 12819095707) (lf 12819095707)) (node (lf 4228341791) (lf 8855337980866691924032) (lf 4228341791) (lf 4228341791)) (node (lf 16443547845) (lf 130855172161606) (lf 16443547845) (lf 16443547845)) (lf 3326211)) (node (node (lf 11342766217) (lf 7084387479601361141788) (lf 11342766217) (lf 11342766217)) (node (lf 1646665) (lf 806229004821676040) (lf 1646665) (lf 1646665)) (node (lf 69826438291503) (lf 8707755012281399296048) (lf 69826438291503) (lf 69826438291503)) (lf 3227973))) (node (node (node (lf 110512261243017) (lf 13422362691) (lf 110512261243017) (lf 110512261243017)) (node (lf 1080969475564863656) (lf 7084333445201925619756) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 52232641372183) (lf 1071971072536854608) (lf 52232641372183) (lf 52232641372183)) (lf 16980549813)) (node (node (lf 12416393365) (lf 109962706092076) (lf 12416393365) (lf 12416393365)) (node (lf 855787295844221082) (lf 9150620984139798331438) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690001951) (lf 96766955749396) (lf 53332690001951) (lf 53332690001951)) (lf 9445881521099734106302)) (node (node (lf 123155906789528) (lf 126459138850916) (lf 123155906789528) (lf 123155906789528)) (node (lf 35738222010417) (lf 8265096218100487585864) (lf 35738222010417) (lf 35738222010417)) (node (lf 6913040425) (lf 140753461313646) (lf 6913040425) (lf 6913040425)) (lf 3277077)) (node (node (lf 7181131811) (lf 9298239962830412316700) (lf 7181131811) (lf 7181131811)) (node (lf 13490512009) (lf 12013928496) (lf 13490512009) (lf 13490512009)) (node (lf 8657969263) (lf 8707800059272789360708) (lf 8657969263) (lf 8657969263)) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 1106053) (lf 1106053)) (node (lf 61026184060943) (lf 7895990182247599030312) (lf 61026184060943) (lf 61026184060943)) (node (lf 1071978771065127054) (lf 14765416540) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 141303419363505)) (node (node (lf 14161240211) (lf 105563317338136) (lf 14161240211) (lf 14161240211)) (node (lf 1515699) (lf 7379562415175108132908) (lf 1515699) (lf 1515699)) (node (lf 16711852233) (lf 140746616209416) (lf 16711852233) (lf 16711852233)) (lf 8523833403)) (node (node (lf 102265185861787) (lf 138550545711156) (lf 102265185861787) (lf 102265185861787)) (node (lf 68723839311917) (lf 8486403092794760036404) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101321437) (lf 103365904662576) (lf 15101321437) (lf 15101321437)) (lf 70926621089889)) (node (node (lf 15369412741) (lf 8265042148516679974936) (lf 15369412741) (lf 15369412741)) (node (lf 9445602264933595545776) (lf 9372062992111659581512) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13282196226605524254760) (lf 7674728321559367811092) (lf 13282196226605524254760) (lf 13282196226605524254760)) (lf 3260715))) (node (node (node (lf 1613957) (lf 3309935) (lf 1613957) (lf 1613957)) (node (lf 26941189365801) (lf 9371810772940340330536) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 17181892736) (lf 14430134419) (lf 14430134419)) (lf 2007251)) (node (node (lf 6641530511650192507012) (lf 139648446742556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825639465) (lf 9298167914032467279916) (lf 3825639465) (lf 3825639465)) (node (lf 6241869851) (lf 8117450172732132589576) (lf 6241869851) (lf 6241869851)) (lf 141304224768189)) (node (node (lf 14832607389) (lf 126456722931776) (lf 14832607389) (lf 14832607389)) (node (lf 139100905971869) (lf 8412670162993851039802) (lf 139100905971869) (lf 139100905971869)) (node (lf 126459139874978) (lf 140750105870396) (lf 126459139874978) (lf 126459139874978)) (lf 141304224555201)) (node (node (lf 15503515811) (lf 8855193845887406506012) (lf 15503515811) (lf 15503515811)) (node (lf 125358554259588) (lf 9372081021903331885156) (lf 125358554259588) (lf 125358554259588)) (node (lf 139104396091621) (lf 8191246166121964421146) (lf 139104396091621) (lf 139104396091621)) (lf 3391803))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106114751783081) (lf 9298167911833444024360) (lf 106114751783081) (lf 106114751783081)) (node (lf 117112149942421) (lf 1071955129416925232) (lf 117112149942421) (lf 117112149942421)) (lf 8121131061)) (node (node (lf 1253401) (lf 117659019165736) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 8265042160611307880494) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218653) (lf 84671925010446) (lf 139103322218653) (lf 139103322218653)) (lf 9445872513899808129212)) (node (node (lf 12819095695) (lf 123159664394326) (lf 12819095695) (lf 12819095695)) (node (lf 12953575611) (lf 9298167925027583557696) (lf 12953575611) (lf 12953575611)) (node (lf 7449927751) (lf 129756331606096) (lf 7449927751) (lf 7449927751)) (lf 3383707)) (node (node (lf 12416524425) (lf 8486403079600620503068) (lf 12416524425) (lf 12416524425)) (node (lf 5436416071) (lf 1062947927477813256) (lf 5436416071) (lf 5436416071)) (node (lf 13503584177088541540398) (lf 8191345257408394657840) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3162439))) (node (node (node (lf 7379454317793297612932) (lf 900815587818102830) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1532083) (lf 9150368781461153497132) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248573974) (lf 1071986465699643500) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 991351)) (node (node (lf 12416393365) (lf 126455380754476) (lf 12416393365) (lf 12416393365)) (node (lf 1126004372998078618) (lf 7084387492795500675124) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364451359) (lf 114359142055956) (lf 69825364451359) (lf 69825364451359)) (lf 2105473)) (node (node (lf 123158188490904) (lf 139653278580836) (lf 123158188490904) (lf 123158188490904)) (node (lf 11806492703664705601592) (lf 9371900862525073948744) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8121016393) (lf 7231916388498450808846) (lf 8121016393) (lf 8121016393)) (lf 3473689)) (node (node (lf 1342130966965354530) (lf 8264916051025648255006) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14027399305) (lf 12617932860) (lf 14027399305) (lf 14027399305)) (node (lf 70926084202545) (lf 8781641078763290329156) (lf 70926084202545) (lf 70926084202545)) (lf 3260753)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 7449468943) (lf 9297942731852075089960) (lf 7449468943) (lf 7449468943)) (node (lf 184725470322760) (lf 14899634270) (lf 184725470322760) (lf 184725470322760)) (lf 132507057660081)) (node (node (lf 46731190509587) (lf 92369446043676) (lf 46731190509587) (lf 46731190509587)) (node (lf 2023609) (lf 9150449846254446313516) (lf 2023609) (lf 2023609)) (node (lf 15101141145) (lf 7231790284410349322248) (lf 15101141145) (lf 15101141145)) (lf 139654890217658)) (node (node (lf 33537051025429) (lf 123157785346106) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570745373) (lf 9298239976024551850036) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101305041) (lf 120958090969136) (lf 15101305041) (lf 15101305041)) (lf 116061638510497148659695712)) (node (node (lf 1026919682362589316) (lf 8855446045267516456984) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 811075) (lf 8855473106447699329120) (lf 811075) (lf 811075)) (node (lf 8255299691) (lf 7674737328758622568468) (lf 8255299691) (lf 8255299691)) (lf 3211569))) (node (node (node (lf 1543626759) (lf 3391859) (lf 1543626759) (lf 1543626759)) (node (lf 62125695688745) (lf 8486403086197690269736) (lf 62125695688745) (lf 62125695688745)) (node (lf 51132995624981) (lf 882803942785318926) (lf 51132995624981) (lf 51132995624981)) (lf 2023635)) (node (node (lf 7822230220957683957892) (lf 117658348077086) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543129) (lf 9150666019036560490540) (lf 4362543129) (lf 4362543129)) (node (lf 8255135771) (lf 9445624753240890982408) (lf 8255135771) (lf 8255135771)) (lf 141304224719085)) (node (node (lf 17044242358287) (lf 139650862661696) (lf 17044242358287) (lf 17044242358287)) (node (lf 9298023808194401632412) (lf 8855446063959214129210) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7315693637) (lf 122058944790596) (lf 7315693637) (lf 7315693637)) (lf 9482770506747171700928)) (node (node (lf 8486285992611741450374) (lf 6862963500321660567580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504451858498) (lf 9372063014101892137072) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 138554573168868) (lf 7305793455477668479024) (lf 138554573168868) (lf 138554573168868)) (lf 3350935))) (node (node (node (lf 9740205152082650513412) (lf 3539325) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 132503030833321) (lf 9150611973642008690728) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443416773) (lf 936856486645727300) (lf 16443416773) (lf 16443416773)) (lf 7852564565)) (node (node (lf 10330428896601853558792) (lf 131952670539816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1531963) (lf 9150485876150976970798) (lf 1531963) (lf 1531963)) (node (lf 1135030266232471708) (lf 108861181181966) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70927023726687)) (node (node (lf 12953313437) (lf 138552827412566) (lf 12953313437) (lf 12953313437)) (node (lf 12819325103) (lf 8855473088855513284672) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 129757136912476) (lf 131407143297191) (lf 131407143297191)) (lf 3326217)) (node (node (lf 3959808045) (lf 9371909845535072895004) (lf 3959808045) (lf 3959808045)) (node (lf 44535120437257) (lf 9530433550) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718439) (lf 8707755018878469062716) (lf 17114718439) (lf 17114718439)) (lf 3342663))) (node (node (node (lf 148436083138566) (lf 1135002771931029550) (lf 148436083138566) (lf 148436083138566)) (node (lf 64325255864341) (lf 7379508371979579588652) (lf 64325255864341) (lf 64325255864341)) (node (lf 14967038103) (lf 78074452492296) (lf 14967038103) (lf 14967038103)) (lf 2040055)) (node (node (lf 12416393353) (lf 139649520484396) (lf 12416393353) (lf 12416393353)) (node (lf 35738222026781) (lf 8486340042399976734772) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101321375) (lf 130851816718356) (lf 15101321375) (lf 15101321375)) (lf 70927023841345)) (node (node (lf 12148088995) (lf 139653412798566) (lf 12148088995) (lf 12148088995)) (node (lf 106115691421873) (lf 8855446071655795523656) (lf 106115691421873) (lf 106115691421873)) (node (lf 7584129097) (lf 8117450176030667472910) (lf 7584129097) (lf 7584129097)) (lf 3195163)) (node (node (lf 7315267629) (lf 8486511167091189219358) (lf 7315267629) (lf 7315267629)) (node (lf 876635) (lf 13154803780) (lf 876635) (lf 876635)) (node (lf 7584194609) (lf 8191291226307494019142) (lf 7584194609) (lf 7584194609)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p28048 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18be422862e8fd7210c31747e9908218ba200c7eb08011f9e3f484008fcb1f9c20047b18fda10023d7c7e508010a563d882948e931ebc14a40158e9200523a7c74f00291d2e3a580148e8f1d1c00a4f5b87320f8429f80291e613b5601883b29d371a0c74d4e618d023982724c6831c91392e3418e4a9c8b0f8472246ed8d021bb217bc27705ed0bd613b82f48deb1a0437a46ef8d021bba379c6810de5026613d8098851b09d414645658d0615922b0c6830ac1385e3418e168ac71a0c2b145678d06159a240c685090119063208ed49eb3013c076802d1eaf0fbc03940ef856203bc14480b69eab1f343ad4edf8a463b7a7a9c1d903a2053c0a582b09ea307540384f4f809e0fbc07d8f4d805e01ca7a5c14d022a05cc00e809307060e440438221056120de40a88369e9311641db4f478dbe17527a2c0fb02ed3d0e01884591e830fd41d84f3381da3cca79fc3911e713cf6019819c9e73012c79c4f3b8706089c1364f39809a0ac2799cf3301713cde06b816e9e6b16642ea4f33803a01c2798c3a91e5f39542d84f2d81f6075403c4f2b80ba1d7e3df875e9e530f5c20f407b87b2107a03cc079002e01ea71ac459006e0ec20d1c2950c5e38d43d7419b8346006c0cd4f278f321e123d9c2950f921eca3bfc8550efd3c9601080bc9e47114c231864e906b00dc1d9480f901e20d43e84f2185a205da78fcd5d0246343a78ec14d1db529b635685b294d729ac52b870314d93c6e024802d00e13c6649f89330e0624ea179c27705e53c5e07d81748f4b1efc3d24f1582e605bc16983969e27071c71d483f907e18ba788c10d001e07da787c01f03393c3629c85b09e171344413c80d0fe51db641388550fe5019642a876c80c7019400080629e13035c0ba4ea59c8614fc7524f07804e322a782c02b1a713c0e045810c8efb1df442987ca900b213c4024f01835e08aa178c27705e13bfe29084e09dbb0f8c76e4efd81160b84086483d80620fd41d947fd907a1ff277dc1ff0b653be606b80b89def00bc07c81d700f53bd631a86430db13bce34d82f09de3084c1274eef8a0e134a776c28901793bae76781749dd31e444124ee7841a23e2772c1c719153b8e21d84d49dc3080c6a64edf88b21372406c85510193b760e3805e9bbf07f40ff8dde9db7023c08a4ed988463b5e12987a30ff13b56151864b0ac5164e2c983a88f0704dc0bb46c1906a1e0a35bc6b70d82193a769c20504c93b460788461011e00d405c481190562042767c38507260ac2766c27b04f2008a3d1c8150f453b2e01a846507613b260a98157056120ae40a882a9ccb1a041b18e648de31a043784ec780620fd41da4ec585b2076a761c27501620b3414642ef84ee0bba760c52d02ed1d863b088530eb13afe07881769d7b0a7414c815c9d77145c27047ef8fde100275cc7cd0fe53ade29184e085df0d841774eb586ba0e5a3aec8470eb93ace3b18eb190aa209a757c4ad094e1ca4756c6670d1d0b9e139810305cd218e13982e68f831f04430c86310c1399e73383749d5712ec0a181089d531d8c3e6c8550f993a9e3eb88249d4b39541d44ea38736010c1e1807f1d431f6c42387649d3f204c42987f08f8f1f1c3e4885e9d3b03d403947b590c61ed274dc1b30ac93a661ac8e988ea3031c2168474850702843a882829d3306bc12b82289d2f03ec03947798cfe1de274ac0fb02e13a4e227864e9d2306bc1144e8f895a129407a84689d1b19fc16c87789d170a9c14c81da8d1f19fc16c868e9d1319fc34747ab824a34323aac7550f550a0e13882829d0f1a0434c86ec9cfb39f406f4e8584ea0cbc164866f051939a63418e689d0716ec36b47c58f8a2136427884c9d0319ac36a4e7f81c239f63a988509cf709d4164828c9cf3117405f4e778cde1b5273ac7550f8d39ce07d80709ce3147c26e4e639cc603823bac84f0ee939be33f86651cd20a6c3474e6d8cfe19a4167868e9cd7029406e483d90b61dca3abc757107a18ba3d4c7a90ee539a629985649ccf1f0c3d4c85b0f51399634e86f08f5b1d5c3d682948ea31ea43a8877301b938c606e82951c621dc2731c775109e1f123bcc6630d1d1d4e3a987789003218c4004e618d321bba117cc8d19120f44645422d845a0a9c117476f8a4603c409a8176837f05e40df46db906a1dba36bc6db0c661b5a72fc2770d360bd272ec27705dd396e1a4837b86f60a5471887c0946f1a0c0db85350ac528d651b8a2f0e0628d272ccb59174e1c645d54bbd96c62ef437f8bbe9caf04d423284dc8ce319c42a8482385ae076a2c9c7d30b261d363a688229cab20a43e7c8470f9d394e16881db1ca30a9c1cb44778cfa11da727c2d105ae05d2726c27b01963872725c1b30acd39260dd85330ac538ee1ed8e3a9c8f17fc721479190a61e42722c3990a7e00a41d44e438a7e16c2720c835101d1e663a687989c7f101c20482328f2721543c94e3d842e020271dc03d00bd38e62d0821503e538de239862f100638d642d883e8faf214c3eb4e338b3616c2718c8630f5938be0ea80749c5b010c0404e2b840e170a714c8530ec1389e07482b09c4b214c3be4e238efe21543b14e2185220a4c1bb481d903e207270fc42d08e5387634181b30561386e0c081910045386670c8bb90b02298a70cc5690ade299a70bc1b30ac506260be81890045) (q (ReplayFast.packedGroup 6 0x12c47775059828612ec82c807ea13f17c420f5077873641da84ec7fb1c59426e282841aa13300f47b385f1212f41bc03d509586d21bd2849c50b0bea106a848c52120d9423e35084daa11b1a842e2508b843e1d8c71650898f5e20942d94f4b82563d2a843c12b09b9119e08e84d288af119c22b5085a0ea1072075c0fd01d60ac27d6cfad0eb1420e2008e41099d420609381511db541fe1ca8176a0fb0e54137507b9f5a1fc23fdc76b0ff541e63d787f0a0ef3d9c2cc904aa0eb1d7c3fd46e98dd21402832d065050141b636184daa0d7153471550639a5a418c1fc83cf1a2e34cc83685f120d541ce2a685c2a0db321c696906d1a5541c620d906f8fb61fd2836c03d083e1fc43eb8f6720d7406469a5063879e418c696506790561fe420f50639a56419c8315069896e1f92833c59b190e00f41cd85fd1e521fcc3f887e51c521f5c03f8f67078213d469a84111a613efe0458fbea0cb15bc71d50638bfa166c66d8d2b190e10541cd803d1a6a3d9c2ab87d90fba1f5c7fe88370fe2174420d84e9082634c2830c24d0106417e714879c8a2b1454270505d8016411282dc59b1e630e6429f85ff1e613be63e58ef8a0b31dac3f750578b36415a7e3cfc70219415e2ff8f5a9e3703d478d50418b361fbc3c3879b2081391e0ff8e46a0ab1d7c02f50539f760ea2828c7cd075141068208108a09f166c0ff8f8d0b614136021807ea0971f6c3f34ef980520e9c02e843b1df1412673684a8a08f085c04150458b3607fc0f950438b3607ca80dc11920360452820c00f03e521067ea88410f9540fe10b8e2d0eca1f6c7b3503d9faa1f2c714903b843e38b281cc2ad04551a7634e83630ddd3f560158fd4a06f1d6481ac7d71ecd40ce2e99031906e1da2817c45907ce0ec2289c51309b5391e2cd8e46a05b10e4327502b859a0a32814c46f0345409e28984dca04b063c05d4185830a008a811c17905613bb625d81088fff148426d40f781ee3bb23f5c7ff0fd5408623083b0a03f007c0cf4859825e216280ec02d08ba03d405c447988f210e280dc3610f9140662a68fc8a02f00ec02e50159ffa1d8a809c507099d0b8e17182e50345404600f9008a01f050c041500d8aae0efa805c0fb1ea140260cc819d0a960a32803c61d0d861712802c38307223ce47a850038062153410381d5076e066c0ce8675003e01c407680f90519400600f80709fff14e41d44ffd8b421f927fdc03301713fe624d81769fef024421c4ff5804206727f9c54d10693cf679e828c9fe321043ac4fef8aae087c14080c19d4238b205dc0c1003202ea7f6c0fd02ed3fa62a585451fd13fae35c864e9fd3138426e86b91d253f9e1af87c89fcb16843d74fc9840e3f227f1c14300fd3f8601b854d1e913f7e1fa80729fbb174c41888330f261f6c71c8fdb80160a027ecc6c30b7d3f5e1f4854d1da93ed601880fb1f693f5622283a69e3b081c78e4fd3806e15341db4fd186c61a7437a4773907e1dca7e7c3a90bca3f127e6c5330ac53f2e23083b69f93184c2e14fc78d8210027e2c5390b853f0e0e383e100be3d541d34fc1805e01240ea8e729f7f12ec3f787870211078e0f180149f7b114422f864e9e3b00bc30981d504d23cec13782231e3a389e07c8e269f771f5c3e54fb9809e0fbc03a466d82f208ca2a4c5490b8e19b41db4f41806211847a04fb78cda1b527d2cfa51f653ed61f4804f00e53ece045812102113ec61588faf8196033c0114fad9c5201fa7d5c6c10ece01fa7d4c14f02323ade3e48eb69f4f1a9430185b49f4b1df47b94fa3803a01ca7d0c7cb096e1eba7cfce2301093e7602780229f371a9430185b29f3307fc7cc4f0986d63c227ccc2131f2a3e5e3b180809f2b1e4c2cd82130fca004c0f94f938b361f927c8cf5507513e3e07d80789f1b1ebc4124f899f1207ca7c5cf3900e13e263cd87ee9f0f1efc4324f85807638f27c1c39502d93e061ca81749eff15fc2c0805e9efb049c76d4f7b89621fba7bcc17900453dde25b810a88af115c3274f75824e21622a7c5470a9e193a7b9c44507593dc6074884281df00cc0774f6f906e174a7b5ce25096e3dac0844f6d9c4a12dc0868f6b80221eba7b4c4b71e053d9e2ab82809ecb0a047b1c5d31ec320dc3ee4f51805e3d4279fc3831e7d3d7e2cd87ae9ebb00ec03f4f1d9e7e01c2779c39502e5387e01d8a75843e0202434c03b0101216e10a8a7490b3023c05c48558d3a0d8c1784853842e38b2427c1431d56002403f4847804202da422c599042e1752421c1d103b20ac2420ce291077084c716481f80761d4610980808b270e642c9467d8cfa1d421d3c399074d0eae1cc83aa875b0e641d643a587320e921d4c399075111c633e847088e719f423946e38cfa387a345c6770d1511d633e84748dc319e437143c38cf21b821dfc39b077d0a061cd83c284e309c4140428584e20a121e0c39b07811fa60938f1c8f9309dc77947bb8f921eea3c6c7c90f191dee3e4877a8f7f213c3f44295909e0a523a7c7bf0e9d1ef63df87bc8f371efc3cd47878f7e1e1a3b5c7bf0ed51f9642a87e4802b215400a4807903e201a3ffc81f0ffd1f8e40f87e28fc320ec3f0483f90b620fa417c85b10b11ede42d87b6902b2054434474b908e1d2a3edc8470fb51ebe42987ae8e8f214c3a3481390a620ba3f6c8531025) (ReplayFast.packedGroup 6 0x3b48714ed587d23b528f4c3f31da9479e1ec9130a3cb04c427151e39d72106a8f0c12905d2053c0894f71a3c201cc7b88074a3c301340258e27108601e281fc043207d38be0178e2ea3bf00b479951dd8aae25e274bc0491d2d476e2fe841ea3b3022c8ebc21721bd47562ab821f15b541763f88e290fe61e4c109905d0ea1474e7c987f2a3a302bc01151cf9efe107a8e6c5050839472e1f081c720aa39128e4c3e31291471e2f5841ea38b0e6c8d651c387b641da8e0c539075d3f2e01a8fcaa37f04ac76f51bd9c521d428ddc3f11fe546e625884d4a23f1344720911ea36f1f2c3ea87cf1c521d7c3fa808100be08fc20f512d824e03c489651b59faa03728d9c3d5219146c67ff85c2a0ab41543ea51af8a5610a28d6c4b10f5d3a961cc8ea4a3570f5c7b351a987b63d9a8d3c5fd1e513f1e20584110ac13de617085a11f8d3a7e047811280ab01547bc47c78de639941ae833e8d631a443e38e9e8ceb1a4c35840b58cea02d481551a5864e397a8d1c84d0d151f063e086e09cc7030c15f8e6306950dde1af822885830b0432983010d260ddc3e3c7c70d5d468632b8270a25f195c897519f83aa06728cec3670de5466e37f91998d221b82425c7911c4a07d40f883ff001e0432417c82f109506960d28294a32f1fec80747c58ca61f128cac6c709c1464e1568232a323184c73c518f807e010414a518d859e0a328c5c20b0b8d462630e86c50b89461e3b685b2a30b1b3c2e25183801a020275ac2d50e563ad28c0c3eb085145fe22e84a69d3b00b474e517d8cca1a3a8bdc58312d145e60a18eab1c4643ca8bbc213213945d6017828703ae066284ed09d1e5145ce12682bd049d45c6366864ea1ff38a487f516f842645b63a8905f049945ae71487f107c6107a857c5a1215d40de01e83d9206e01ea8b0d161010145a60218f66a2cf0b842d08f6ca2a712dc8a95165904e134a83cd0790835458e07a80789e1f005c78751618ed220dc2ea4f639ec644c28afc7df0ed602028aec9690b1e23628adc5330ac1456606b850302e9455e1f191558076107c81bd07500bd1e0e01e83db206e38ea1fec38b0f050fee0a7816c83ef0fec00883fd22a60b843c2879903ed454e170812302194546049814b0229453e1458198a29b04cc1c78342a297073c0bc8198a293075413751278b42449a8a3c54b0a8a193a2c8c6871cda16542c881c10a72066a8a2c5050841450e1c7838b0c4d0ed601883b4a2833f5475c9092a27f09cc1a787b2a27b0cc436b506580521fcc3f887f50f9a1f5c3ae9065075144ee2958f16a2732194370513787ba42a487e51358b36080417084010f621b043cc810d001e42f2899c02907be0e9a898c03d050139ae1d3880f099d1b8e294842885230ae473540e3818e1b8a06dc0e30522036a897c2bb0d1544b60478ffaa2570ab40ed51298806101424051278dbe1742892c2e1150d448e01d9085a10a0172792c0331e4a0682890ce651519112e216844aa23f1fdc20e510780763d743b09106a23b181c2114ef18f463bc288dc8b3115a161444f511987ce0eba88bc3df0839407e00b901ea22b17e420f5113806602f4888c021033d443e17e890ea21b085c126510b87ba107a884c08b1d553eb60a18f5c971b15ac4a34a7d827202ea521c6550d1527061b486f2937b245449c82fb12490c6e01b83b6862b0c5418d830915ed0c4618882ff137a0bec4e042ff86220bfc1828a7c947f2e345218571147d39e610385c494f700ec7d6805e937f09d413d8e78862326fc53d8311150d0cf613b827506792a4e09b833e950b44245508a8505f62a4a884d109150e0c1c53e510986020c4c53d510787be00a402e510591b6162c4b850f1996643c465a5103826e440636384de867b04dc1c786c7067943fe3f8841e909f3894714884ea1fb14fc1ee83a8a1f7183c2e250f98efa042287bc03b0086322a7aacf551c7543d666b808b19a9033606680229033218440c4e5b847a069c72d50f380860212878c3e107b63782659c3dd07ae0f8c65950ef80560e9a51ec41f005642e22bfc57f147943b63aa885e93d315e44f450eb8f6a215a5c6c58b0aea2e32874c5730b12163453150e78076017a872c3e300764292871c033016d3f0e0148fc2a1570f7c85550e18116047c86fd00f1713388c755457f9712437c2c6857f14bd437e5c48a670b0e2eca5c4c5890b1e160c52e4b879e7201da51eca3d17122e1c2c28b90971316042c58b88947b2904521857d147943763058f28a1b7006400b80d4a1b316643d750d78c0a108286ac7cd1fa9434e25887e49e8b0e547a250d180860a02067c0cf019201ca867c6df09f943361c5826aa19704ac08a50c980860f02056cf69015a0c1c26a4fb3896e3eca863c80f09a94316296838f02ed430e0ad8174a1830e9c85fc80f09a13ea67d48114a17b166c0fb50bb807a0f0285cceb9074d42de7368198a16b06ec2b150b381c2143c3bdc77b104106d60118ecd036a0ac21e1c03507ce40821a9c353078542c600b801f034142be10a81f4a15b0f4420e4e9f8dfe0d341bb434b86960dda5c2cb85148628fc2b58a3c970b3a7c2c2857917093a7e5c6856f171113ee20d8e9f09f51f1638882c10d161f141bb50ab9c8a42a63e787f5083d429e302807aa14b107c851c7fb0101428634c86f09ddf))) (q (q (ReplayFast.packedGroup 6 0x107c20a8d250b32104c6908bef17e60e643f8922d1a0604ac95b44238a16108a8fac135017143f609991f4973b104c6b2415382a6415c305841f081e48bc6a6415382a6324c1cc8b9d21fa323a910d1d3213543f62098c91215312c48e991cca0b7474c20f501da1523f525cec523173a386e09a845d09b931d61cc8f92973b054c6498b9d19012fee101924a973b00ac92790fc94031f341d249bf816a0a3433784de88c700bc07c922082a7054c07d8a010c0a104c231923b137e306c5fd8c230a0a080c356853f08362e663b685b4937f0124017807103ae073c7649265010d18f61ac839688c7012407d802f00e2075c0e78e971402181420983a1137e04cc14590e3017609ec231849102de05dc764838f0c7a306c3148c750a7e15445ce49bf81f628043028b99247626fa5ccc3a10d0a18c431e863f0cfe306c5f3855108d212a4222853f0a5a18a45cc49bf809200bc03881d7039e18141cc8ec9082a021c70d850308361fcc3f887cd137e04a4941901c937f26fc0b6501d99f233b49498cfe9c3705d44dfc3810455164e33f84ac82a7148c07d8a010c0a104c0178e9707de054c2c98135203a11744df808d01224adc240867f0951164e0178e9707de164c70d800100562f9c5f28cf5256e10540958cff19da12ec83b4e1b9c36080c82d4593882633ec6a5802b082a164c6b34e1b805e3a5c1f78d2b17f62fdc95b8415026a34d494b8cf082a7012407d802f00e2073c2918413074204dc53e816f02ee055c0a9814d071e18a495e853f24da14245ce923b1c364adc31f8098a4db00bc61b8c3524d94af60178c23183e49b2500c4131aca309c6158049005e182c07d8e97257a01c41f78d5f039e075c6a685051d92105420d80871ad6392c31287f90fe2083c2ab88370fae28042eb84f9077d4af60178c271856012429180fb00e2073c0eb92bb9d921054043817525730d6411552b7805e012429180fb02de01c495ac15702a649ca959c5990fc938de221843d1c6d4ac61ae86f294fb117453e52af88d642ea956c4b11f254aae2cd820124a54aa610785e2a54f1f2c72252a5805244da951c2e12543047c781529f82f614da77dc59b1df538e60fe8e388fd70784128444b885a1fac225529d8a720e9294dc21503fa093a94cc0bf0042068204ec09d0e8d49ee25d9134a4db49cc93d4ee98bfe3ba2079c0f324d94a5e01585938aae164a7b7c02f0aae164c000802b20ee33dc25884bb1aa6342c22e88588b2714fc2f6859907523cbc2c987d3046e3dba932c5ff24c94a5629f802b249e0ea2949c4b721b140e61549038a5231f4c41585b4a08b1e44822528f8a7e25c27bcc4bb1ef1024e0498022a51b09d413c819ea517127c24c84daa51300ac89b52878a7e16d290ec02b088a4872942c41f0fe61f34941c02b21f947762f891dca50316144c0527f930249f62bc8978a4f701c4713927984ea09e431c864b0aa2067a93bc02d01ce023405c52758aae490a939c1d7039e0ac2096c12d023149c629c8e32a4df090c11c8a1881930324158526d8512438a935d22d0fe149a62ab8b8a81ab039c04680d4a4cf1814723882b0ff24892932c20f1dd1498e01583a89dd314fc2cd81ff1dd200147975261906e490a92fc5991e5d497625b812322693ba67238ee92089496e3b68e46a4b310ec1d252438b42490a92bc021033129f61458a7c98cb0f741e98c64a4ab080c53652538d4e16ca719c1ff1c6548fe1ee923ea4a315bc126524f8fa620ac723524d842a1752925c5990bda42223dec5b30f7a20b2924d0d90fe1491e758879ea48b023c09690e2a48708542e9524187a60f8465d523f87a6351a85ec2e1217948f61f08c8ca47701240178ecc830b065c0c24ff580323fd291cc27504f206824b7c96f12e215c44b95237829a045a85fc445217e3f5275bc14d0256045408b801d1d6e08961128157010d1df67ea877d1f6548d6282850b19a131d6282850b18e948ce1049184a46317c420d522f807a4192916c4bb0f5d48ae06b81c100c548a61f08cc29fcb12c47f24dbb896e12c46dd522784f609dc08c522587a2107a911c509083948860eb8070a43f023c0968033051602fa815c67301e240aa90ed1e3074d486e3f99144a433053c02a80ee9ff7023c093843b01e23fea90bd0e3093202fa90ac6cf067d484e34280d1056148463678ebb826e3aea907c8130fe148362ab920b8bde482636f8bbaa3431b7c4c25167a38a1fc275cc3a91d724732874c28b03351ac637f86b09f4b048c8b34e5b857a396a7cac02b1f491f1e0ff8f94862b3a1c3e342c18e220b0217fc31505fd42661f19098908b17b442241f7802607da82bc1ff20ad28fe8748a3e9ee700ac7b942bb857646828a5c02f2295466e1a6919aa207149c8814f6982423da2797cf2f0751481e4c4893f0e22262a902d1ff083d480e1c5826ea217182c8854f3d9e7a066a900c3d31ecd47fe75c83a8a3fb147c21451fb825613828f2c6cf23c947e61ee83a91d72427a8fbc3dd213d433e26285ae9ee3141c8674ef9824e053c74f835702e13a763ac8ef887db0fb474e43fb805a3a7407681271ee23cfc1fd51f5851602ea8f9c02d01da3dd28cfc02f233d385e0a7838302e514ce2998e16a3e30fc471a51ef87ce38d28f6c52301f60ff28a7c033229d44de2fe9136a3d7) (ReplayFast.packedGroup 6 0xa413a91cf0102083c3098279072a099c0e0805f0eb61f341d485391fb2068460b80331faa2f925e6cbcd0c162fba7cec6cf24c92f367ce8c27179a0a8c14b81db26e24dd613c82750066067a9b8c2a3052e076c13c827704ea00cc0cc820b0b7216f448a892513060c1c5fb4bcd9f3a0f745e69371185e2f1c5f79099038e301c9b9d155081e2f729b8cbcd178e2fbc0e39037081a301a91dc3df222a1fec7c24bcd805200ac5e64f9d805e3e72913c12b244d3e767ce923b17b93e767ce8bef22ee301a9b7cfc102a54da613b82750716081419c5341a682309a489c91f12260c1c4b55341806e4d049abc2a3052e4d5c9b4820703b54d0601b9340a6db247448882fb125923762b8858b11b94dae1198264a6833fcc9b4806b26814da613c82750a9a067a9b3c1510235311e10a8c46a6cb082c19d505f80da019c011424ba0be092a623c213188d4d8e0fe8bf6a6c300dc1059356a6bf009c9aec60b038e40da9adc90f12360c1c49e51778c1645da9acc20726794d5e13c82750a9a068299ec1d526794d561f18bc69f3b09e413d8f9ca6a7247c48982fb1265436600690d8825b023c175812ca6a31a1c2545035a61a390c000903510494d3e725915b146e06729a6c69b0da94cd699a87dca69715347e54847908e453a9a4d0d30fe6426a7ddcfbb23513cae79587d4937f0b344df4f49806e3d22847c037076e14e484785aea35300f48d45347906e449a9a2c03d23854bee01e92011f7639127edc6a525f520ce2cc85d3106220cc3c987db1fb6410a9a1d313040e49e274bc03107ea3a5a9a0c0311d993c9e7938f02a42b0e2c10492149ecf107c8378f66898b13141d2533f906220cc3e687db075200047b34beb97d62fa41584f798116047c7bc533d805e4c4a63cc6071add31de63b8c79056105b60a6816c9f0303ec2968f80a6771a1425453398dbe17d42848523174d4cde1ca852702ed4cd641b85d0a667046c08a812905e149a62f89268a4bf16044a451718d9e497a35ec6bd22e14cc6099828b0671115622a8091017139c61458e70972328fc5c88b8b0af22902452c8b1114a1c2445b51cf8ec61d9471487cd0eba1fc48e783a89ce300cc7384f3d946e3cf2973c13525cd4a668299168a2b30fdc79641d383a607341584ebf829e0ba49694e7187520e9c29c843b253104e622e81388efb117473844d182663afa055cfd50fa2390436d84450efa022c268813d22b202aa997c3a90a72171a0dac1b503720ac2996c267264b0a6c992532b91de098449653298f9a028c1d351fd87ee47f21f6c04f07d94c9e34784aea64b0a641194e31858600ec434807f034e38c291ad235198e14246655323855e08ca990c135204d4c7e099838b02ed4c763548eeea00b03b48024f33805a3cca718c0c306a238c298dc08f2633049c05b4ebf87163afa98bca5314b21c2451753158d9e171a8b1c1d522c54aa62a992a88593088c16446e984f61ba21bfc37f1e714c4e13a827903314ba61fb8e2ea2c70fdc8b142c9844e0ac20bdc275059102fe019828b25d2453c010817b0ce202fa1c6c38d04cd3ffe3e68ffea6231b7478c87050e1625a2987c4d90db105b6094816ca61b166429f85e71e5d4c2e1ca862104d503be09380ee9da70e2c76953098a12106a983c21f1e8d33161f08cc4a60b08141335303803e006c0395301809e402a97fc04f07994bf636f9160a5234a441d44fa19f423f52292c6a10a493afe2958ebea5f716642f485ae8a4b149427052f98b32179c2d752f78962133a924d249238d4bd67fa819b25e20ca408c52f38042006c05f52f18a464992977c6a513054bb61ff84ce81df023c0774f33826a3cca975c08f23e907ce3c981f2a5cf454497352e9840a43a2973c135243300cc7be808f24314b661c592d8a5cb013c71752e38cfe1a043a146e38c421b8a970c0331ee94b7e2cc85eb0b654b762cc85eb0b614b6e21d90b9a172107a96cc20504dd4b5e11386eb0bc53a4e22d8e928cf319e433d85d0a4bf04c4270524585164912880c5eb24bd212e170884a827304e48804e438b32179c72152d58a5a1d02969c12b022d4b461c7812902e14b3e291845d09bd4b360b992cb86ae0c9c3e452c9826a137a046c08d090147d6078845d23e9027604e805c81ef00cc07b52c7838e1e0a86dc17b00451ba613a80bc8a33146437444b98b3e12e43d749e58b0a279223fc47f21b52066291816e8dc31b8440c850ca4cb04dc26f42c985920ac27cac3ef215d3a962fe8ea49bb717c46ed4bfb896e3e520a9c15317f60f3c91e90af805e3a5a7b7c2e1215d2fee0a98f6f1a3a355c9328017010e104c6aa8025073204f40a68d0b097610546ac90d90f9600cc1d38cf708761df46a9852309ba136c09b86a117f634b27b7c1531aae34747b78c8d02a6347482b8d569eab00a472281c71ea93dbe20980fb1d2e35541f78d47082a3dbc6ac52c58b32174a961c5051faa203c26852c1893205da953d22d254d134625b844502421342775c52d1dd54afe3b6841aa57b31d43f985fd08353cc62cd81ff1e614ade7f287f0a52f1a143408500a527080c35685b4a5070e64936c53f209d493e248817682a70f740a952218fca20c20a9c1531a464a940a98d23249e347c2fe84131a4212c41cc9220a49f054c69184151a4a17ac0a98d23190a)) (q (ReplayFast.packedGroup 6 0x64c4d38b411d0a2ed41868d330bf64b924b7c1931d8619cc4b941cd831e098c0c982cd04ea0e0c70e896e83270b340c981cd07060b2c4d6c6310f5703c414646199a8208046944587844233b40918cf88443047c3d5419382ce0e540b1838302d614e44d380b5059a0c6c0c9826104b63c3c7fa811301e20a3474289bf0c6218cc31a817b02f206fc8cf858714c6123c110830b8c320fac2b0422187f2157c3778501044216141858d371a5a34c453585090df22962185c9c5135e26ec18589ac938b140478f89f5063e0c245154221930e0884493896913120c3437e8d368443140411089c513a20c2c69845878b0e160c4704a639296161446a4a5b94b62e120c9c16702c60e0c29c89a7059a277c341817b037605e40de826903262774011811714bf0a3431b809894bb0e0c0bd4a5b94b615b42c3858314c5296e52d85770af6297a52dca5b0b1e2ec24f0c31f06122d0a4eec1b713b9277e52e8e1917662ebc5d849dd837a06c24d5c6ad108526a626684cb12a1269e0b1816727960d5c76d8e5c85e30d5c17842218442269c4ee84f913c1269e27884ef13bd08864d489a709da26aa028c0510442021a9e5c2cd06ae0a3431982f0898f132445584c71151132645a8955099225aa8e8cd41040634a20d8c0b323a106b60d881aca7930f5c794906f21914f1e07d83f500f140e681c8eea9eaf013c07d8f56a78b1a9477753c38d864b3a9e0c0431bbb0f5c6ee53bf80860f4c7f753bd80be44c42ba807aa77715d471d53b98bde4d1a9dbd05d21ad4a5e10f9160a4271f2c3e78e290fae1fd47b3d04d219213bc20e4ddd8be23d9a421c8431a512fe63d890790f5e20ac3e585af098e0e92421cd2d10862fe45fa853f1a560e6c2fe85a7083e44dc3f987f1000200a401587cd1c521f5c6438cf1074a0f04140936f03aa10ec2aa8cdb1e664134697859b1f26031c25a90d31c6d210e1eb83dd1bb906b60d6802288ff0e647f241d982424e4a0e8c5270d86137a0aac0fb1f1e07640e8847f02b605549098593108511fe7c780fb252e05d479f838300e611fc421538d843e4e325d7c57514bd29769db8baf14ba15ac5304baf8b0a15e45d753b78b1615c42be8a5aa76b162c49253b3896200ec7cc51cb807600a48e5539b8b4217cc9cd53b19d6216d2957c7d7255d4c8682687fb215949de22e9320a1d70554842c15b24e53ff67fe87f2a0934ebc3f94bc19cda12ba559cfff08ba04d4291927708aa12048244ab186b60e5a40cc03d21090dee07d8818857b43ac43141a98cf60af40d4837a859709d416582b086fb1c8c743437986fa0a3c1bc49f9863a0c2c57b49f78e0a1c2453349f593ea2ac44fb84f9157127d655989f509da27e2559c4ef09e22aca581c2fd062e0c3c5814bbd8df62ef45e08b66987b14b461e46fb8dba1bea9c3c705270d4d5e01b935686970afc1a5503587a640d2920c39b245943961ee9240868f17f487242c1868e0b029d7c39b1ff9272e16a89ca850b198414252cf826a4b3a06ac04b01a931b65e68c6c85c709cc17153ad8b42412c8d45347a352155c9a387dca75700ec7e150df8116048486f53a98f3a093256ec22d15b94e9e1f191cca74b00d407884611ee94ade95b91cca74700ec83d91169fdb442c01d91bd0fe11f1e10981430f8e41043b1800d010930f61c98fec987730f461d854ea5ab0e5496a5261a4c21fe29d0c6eb0e814e7e07d8fde901f0ea440784d2a0eb15d48f35017883e41d480b539d87ce3fca842c3d921094e6e2ab82151ec54e662ba90d0a04300d481053978eca1f6c900522f87aa48ba7efc0311fbd131629f859907323ac43e687e5098a4be29cad137000242929c9c02b01553e8e00c8fa291e30e8c478539182a204ea9c7cea121914e368b48f61258b179c2ab92c4a7171f5c864401b803e006c03a538986b20d940ba4bc397822ef45b4cbc117851bee37d8bbd17824e2237dc7010e121bec5b44bc38e2a2f0a5e0c7190e0a2f029c4c7010df22d925e0c71117814e1e37c870316ad4e1612b82d10c794e0e07d83f700f214ac2148259035e4e0c8578228a7070d641b2913a8497084c1258750a0430fc48104e2382863ecc711904c9c6300ec02f8e31202d3bfe3618efe813b009c04e5381842e093a92ac5990bda4952865c1512195273e36290fa939b17e42104535836e14d42b249cb8e723a22142c2b9014a0a12188c54d23d10bfe18882ff139e272c17e89cc939f0c3c18189cea6ff4dfc9c08b550e122eaa9c0c7070e3a2daa9bfc7190e2e1c045ac537d80660a2c0d04d059a5e33c40908d04a6f71be449e5379a62225b2972c3951a6d419601e83df20ca442a8cac02f033a0b2c9398f3901253c4636190fa91a714848ca479b91be234c12088ce8f0f1e1c3cd8f10a12f425c8f343e987d24b929bbcbcd0b4e191c31c827704ea0e2c9b48205026e1b4419d53739662077c7b14fff826a03c47ff53718efe042298cc02d26314d062078c06a63309d413d80ed26312f365e6934117fd3ffe22e80ba979b309c7ff8bcca3ff47fc88b536784ee09ec9b35265a39e02027ffc27526b2081c5e383df00523ffc61790990be247e46038539033607049b94fff84ea4d645e3802907be081c20a8bdd24ca30d43039155083e07043f98fff03354996103841517ba4d645e3803b07be) (ReplayFast.packedGroup 6 0x255c33b82c50df205ec139834f0d26031c4b68863037e06943dc40b58e1e249c4ae80b50cea231a057c655015e22d20c6c06901e2063c033838f02c60d4c0b5848f065a0c8c19782f9093218b40c688b30b1e227a0c6c5ab123e249c494818d099606b408b8dbc8b5716ac45c858f118d16ae081834f0e7616ac8ae473b91ae163c4ae462d923a25044a188bd0c5a229a33ac34f0b5519560dd88a9113e22d432a88b3114619d441788608abf07fc2af46e183fe3462339cd6503fe348232dc94d12fa0eec4af46518df22392263c35d0de112560219200862b1a7c2a7406f9a0e34f40908cf280d30c5424d806707160c54034806706560cb4191832f05f201bc24a8499090e058c1c784c68b5b349c3528d228b57031c27785ac898f131c2d5896b125223244af862d89de040c1a780c70b5b05243c58789100a1edc239862d05cd16ae265896322f6250a263c8ad114222d445988ab0b5a1c3c6b6406f80ce0cac1a98069065e0dac06b8d5f1a3e131c47e88f511f616ac32881c104a61e843ae85831092018c0378c8e8ca30cac47d88f50b0a2332263c35300d207fc6af43afa1ca43c218ac067065a0cbc0b581bb00ce0e2c2638353062a07fc68f431580ce0c541a9832b0ca20ebc69e465191de23c447a44c786a601a4033816b065a0cbc0dd8d5e893f1cec314448f80ce0e3c736431580ce0e2c033832f065a127c0dd84c706a601a407d831507e20fac6478d5f1a923d5469e431580ce0cb41958353093e123c1978163071e03ec0dd831b062a133620583f8862b35740c98315081a0c6c1fc44c7893e0f3c1a9806900ce0cb419780d7071e03ec0788d27098e06ec6ec8caf1b2637440138601099a370c0a990171af513366ec8dd11a4e18041f38dcb0c5240dc84b856f12e1131e1e7832d065e0fc41f581bb1bb232bc6c98dc31b96009c722803d1e550d4e0b58067065a0cbc270430d916622b42b588ae857b05ec05a41bb86a6131a0d6cd63024234020bdc17b031a040c455870f11690636494870f123d05ee460870f119102d645989270206231a057c8ab0e1e22ca036c94b171a2512034c067065e0cac2e3406780ce01a40c6806d015e06b2036c9a702c6059c08b406992de0b340bd89a7016a06ec49489a7124e01b44d3806911a10a3e34884f106aa1b82034c16b134e247c4d38069059a019c153839702c6133445d86f710c2214440e850d09e20b340348067054e0e5c4d3892b0e5a4ed20ddc0b5059a01a403382a700da0e5c37b81630376133432d830d0d260af442e8857109a1ed4173828f02c6231a173c34f05cd0a3e4308a43051e218c08188b88377238c07882cd051a19cc4ba8585130d02d605a895502ce05ac05a84df12a201b4166806900ce0a9c1cb86f702ce058c4d380b5099606ec4fe8b3b069e040c186869310c636cc3dd8e9f10be0a3432882bc837701b426582cd00d2019c15383970dee058c4d380b50ca606ec16285850af21eac15e91a310b91eae05a82cd166e2ce433989dd0519159e278835523310af61868674837727c4513834f02060c3434982bd0ce901b6166806d02f719a43d5406da056059c88d406784ea05ec15580671d9e39b2033c567015e01a40dd882300da019c4bbc17f004506ee0b381bb2056446a4b7c0f11d09195645486551165258602480869243345c0ff8d3291bb22d445b86f91165232e4d989b90afa26da45fc9ed0b02279a430c2c51485216e0fe8d22909323bc47d858311e9159e0b385668b0f159452d4567934e05ec1ad8116837705ac0dd455f8bda216a264cf9900163e221e4c505276d06ee08e817b06b6269c078811703750d4e08e89a909910c2e28493b6839b345c0918d028327064c0e688cb09da22fa12dcf1f1a61088669b8d310a1234b20e6c4ef09e225820bdc2cd135a05ea0dcc359037205ea057c2cd015e297a0ddc11d137e06c20cec179033906c62c38d0481c713e4071419392da255c27c88c0830719fc340873c80d301a41ca8e6c82272dfc2ba8a3a8167060c5c88a3f0aee163c53040b1816202cc4da8571136d02ce2c589e8816326e44f6857513d501a681589a7036206ec1308069039a064c05a8113016602c40ce8179037e25dc110849f14b614d42068a368443258c49087030d2e08844d989c913b60b142bc86550d16278c4248a3710c217241a9422184c20e5469b830911e906fe340835d02f5044e0dd8261039a3fd44d3806903260b341468e850c66058c0df8a5b02d60e0c0b38395022626fc456825b04420c2c2ec86ee844334dc1108d0086171c0c3878bb684b7293c2c78b7a837f0b3414686350c6618c474281bb04c207347fa8f0f134e06c4034819304ea096c24f838302ce0e54075848f022626fc0bc81bf033a00dc456830b07f20f242af86ee879314041e48f1f13c227d21e4cd3712ee1be44ba425b859a0a3431881bb04c2467c0bc8a5c837706c40e68269032606548828068836301a40e6825b037606c42c5927c8363237446f4069839a01a412d81bb0362277a0ddc3590d0606ec0bd41b180d2096c0e682cd04ea06c44708981059315d44bd41b18d060b247244183972228fc5dc857b14cd01a64d3892712de01a447d81df120d01a60e6819303060654103826113ce15fc4ef8bb3135e27740d880690792159c20a8056935f)))) (q (q (q (ReplayFast.packedGroup 6 0x98460b922717d6097c25d8413183d098613084b1096e307c9b38be884c32f341eb825fa0ee105461741bf8df62f0c5b641a584be309c0df81a503fe2fba12fc1a504c207f412f8bf684c306fc5f7425f846218442f28c2f26c22ffc2018409180e2f742ab804324023d8492142318b4e0b120dfc1bf0c3e309c12f81bf062206940fd861f0c4208c212fc1bf0c3e06940fd827704ea097c131833b04b1097e325863904f209d40cc819b006e1542118c38b04bd06fe11886130c8206fa118cc6d181e08c430b9377034a09661008bf68463188c12c8231185d09660d281fb267a2f1a118cc6d034a07ec325863904f209d460782310aa20684012913717fd08c61ca83e3034a07ec2f282a305420a5c152827704ea00dc98981c104022fdc19e83392662305c0948be517d6009c25b9155268a4d045ee41bf834a07ec99e85e504ee169c3099357179a174c62f8c6f0b420f840df8c63081e310c10f8e1f206600a41f08e1f0ec61d943e6875d084e0ea20dfc5a10772155c1fc9372834b08c412c8bcd034a3f042e9848f0bca0d3c13081bf0c3e188463d9347082631ca1a7c40f03490c4632386390c3e1884369426184b22f341188c630c3e319a12fc6470c7209dc13a833b067204dc3684259846206947e0848f0bca09642cc862c84b3069412c840f04623f042478bc7180e46a43ec8eb1069e14e496e4259834a096412f840f18c5097e11881a51f822f5424785990bca46a43ec8eb11e1a0d3a12cc409034909561cd93ac834b08c412c933d037e0694118864108060a5c31c86211d120a8432386ef0c3e123c12a826104be311463d8c670aae087c5688af10e0a2bba12fc311091e08c412f81bf04b2069432084030c72188430f8647005e081433a93430da60fcc03c83b1090e196c2d586470c9a087c61d465b843e31222d5c6a7043e196c6204311891e1664118825f04c209540df82590806191c310861f0bca18e413a802f040a19d49a186d30a720fcc1d885b1104a1e4440992c518d6316435381f5062216aa0dfc1bf181d0c4617d8ac884b306fc60782310c3e188434980370e760d3c29c82970c723a241508647034a1bbc320848f04622f7461a831126260964131821f14de29e43828a768623123c61a82a10c8e069437782310bca18e412a825f040a1b4c5fb821f0d4e0c4457a8579143d1cee3498231052e18e43108e890542191c0d286ef0c3e06fc2e98c7b07e21cec1ed840318cd1cee995894b0e0a253a349c2310c3e309c24785990bca18b65e38f5b17fd174e5ea861f17ad06fe2f281bf0ba62f345ff90ab178d174e0df848f179a08c42f29355069e14e483392dc869f00dc1a7825f247106fe1188273091e2f342cc85a7037e08c22bbc0432355123e0d28c2e846318b4204823117dd109e2b790e6862316642e98af115de20c437c93b084630a8c15081a5046218b43238639052e0a943498c47091e0c4463b861b0dde3a242138c7c8623123c0d2862d06221a4c2018c4705460a841188c070c720a5c2ab8a1b14e6309c30d85b91d122bac2c28aee891f069431683110e76100c6238c2f0b4e179432586390aee123c2a88674891f16642474577904a204c9628c06884f15dc213876d9206241c381890a8e7706942f28bdd178e071c01d84cb185d1a4e0d286408b57191c31c827704ea2b1c5658307060a2b5498789c6862318b40d28641052e0a8c0ed8403054208c431c85ab0c360c4434786930e76311c2bbc76d0aee29c456f85b90ad62b622bbc56d0aee29dc2dc8aec8edb2b6c5398aef0b72160c575473b85460a841188c571872313c62883d323a91a4e14b82a303b600bc0358ecc8b5718b414b82a303b60fdc0d2862d0c820a8c20182a1046216ac0c5869318ae30e46288557043e29ca349c18b034a311c47345ab8bca069431681c1052e0a8c0ed840323d216ac62b8c4f18aa40d462845aba3d21cec2d586931c8640d44168c410f4a443239dd1e905460a8414b82a518ee3184634853f07a625122d5cc3f0b56316a349cc450b56319a316c62d181d19e61ef91548cef166441288130cf220b43d28e29042e211471e8083049e45cc1a690d909ee463c34a91388ceb00bc946462d834a18b232ac27504f647aa316cbcd0b4e18922d5c0430997085c8b643239c663acc3a841a58bca105420381a50646303c5ee8bcd04264274603905d22162ffc2058f43183e451460b4323834a101c20a8c0f178e2f745e681bb84260d1a0d2cbef034a101c1918c6d0bca185c61a8c0f178e0f8c2cd81bb083d069620383230bca2fbc30b8c6d181e166c0d2448f8b6214e48f44353842638cc923824c869f00dc946432d873649ac8d343238b4e184c5e68c52858b2f3460742bd9c661db48d3427383aa4f1a0d2c1a5037f192c31c8bff0aa20f74752802b17ca07549ba41a58b3630d41f48c0707ae069420d81bb8fe64ddc758925317ed06962858f43182d063625d907882f7245c17d892882c71db486b40b586a2030c3d640af87be405a034c96912d61be44b6406780ce058c1a9816b091e01a4243838f065a0c8c19780af057a0cbc191832d0376045c68640af8376358a034c069031e019c1c7816306a605ac247832d06460cbc17c818d037602bc6b180b512d6261c4af8929119205ec33a40b5816a25a446c891f1182) (ReplayFast.packedGroup 6 0x10142018de4817b03ec29583f70b2601e405e8e4f0852069446088a6817b02f418a80d107ee03ec03c852b085212b43b386e3019e101439c8177023a100c30a8e4b0c361cbc25386671d5e04f40d293030b2610249398361029e1a7c1f685370c9e113c22986e108ee042c228890b08ed042e2958403021511de6838d3f1a321f1c66e4451a06a0f4c6c792951b610fb61fb852b01f610a40d28079017a12b43b386e3019e164c9398361062a034439c861b0e5e063c0c5833b07da2a1405e831501a214ac1fb842901f601e43b386150806042c69a90351a510fb61008920862b0fdc07d852b00f210a43b384ad0e5e3abc43184a7034a164c8f48fdf08a23ce41b0831481a30fdc07d80790a5602f421484ad0ece1b8c06784030c2a392c30d87390e5e0694981859308ee34cc1f680d10a6e0d840c5818f10b62a12067c02f019d11de29583f7085203ec03c80bd0ece186c20184ad0e7205dc08e8137025204cc4788d4c87db14ac1fb842901f601e405e84030ece1854725861b095a1ce439784a70cce3abc43181a50b264e0c20c80591a6603441b0815b0d3e193c7de844f08a6154414683ed122e11dc17d82b5167a2d1459a89950ba60eec062862c88ef2d745a8856d16c10fb61f6847706022c2c583856d161911de57d8af915ee2bf44c98b0515fe0eec062847687db0c1c1898b2d164a2c9c5658b230b9e13b470a40d1a4e601e205ec52b07ee10a40d280fb00f2164c05e863701a200bc9398f5702b6120205ec91f0a560fdc21488d10c36034430a86e311ae12143978739080a1ffc05e8d3301f601e49c184090806392c42d820d1a9a348c6738d6b0426155c53940bd81f614ac0bb811d027a0fdc03c8fa30812250401691f320420fb405e815d0216063c0c383611206248430c853f07a620ca481c39b120e240c4938d3c928303ec295817707ee10a40d280790b26231e463813a8f8f12ec3e34927896e44d48208d17042635f248fc40501f614ac46883f70852235c39c8177023a1214371861b0c2a04f42048129026604dc0178f5707621b8408588f1120e242c69f8d3d19ba346425b87c6921740d429f8d6117f633fa483cd07206a344a481c3d30a7e2aa2370c0fb0a5605dc08e810b0dc223c66af8d411a2223c467e46e18dc207fc68f8d0319de23c61e9939291af0fdc29580d101f612bc219912891a3034429583f70852069407d80790b261a3c25784330806421424048c18a560a9c15082ab05523bac3b391290c6e10cc9934767894e3ab4256436186ae0d8489d45938d0a164a085c8c101f60fdc20491591a12337c4688d1b042604f40ad835b1a9605dc25d810b0d821d9c04280391e99042e08e81090216022c1708cf5026634aa468cc0b180e3bdc45348c187ee03ec03c8c0b180e23040a588c7829e49ca460c3f701f601e47d18c0b180e05d4727811b06ae229a0b1c50b02c63e9a45ed197228922ee362828b04164532064c1af019122e61059314915f0a2c979885e915b2e8c5d2871116a522a622c92f0914f3ce47a648a39c5216643d7800d1c79228636f889f8aae4cd48d446bd89c2137422786bc90cf2eac5d6871116b1218e16b82d909591ba637484551fd6138a430c3b90aae456c5dc485f84164df23ddc4b10d4a404a36dc3df0f763f3c8aa40ad811612dc2228fd50f961f4471286db1c8202b2407c5c50b861a8429c880e90bb1fcc3f887e51c5213ac03f484d840e18741334849954e2c541878b4890672d2c55482fd165d20be1ee8ea4905b203484684d29047000483d481d87322fe2403c029007a41d402f41558a360552400c5050962447a3f0c43b23811eee01d802907be46da3dcc13d0f6f41343fd91a68f572e247d647a9838e455a3d2cfad028612ec04593710ec51e860148f9121cd1e26785841a8eef155c10a88328e77182c82e841e8da714e415e46938076439c3b08e3c8ceb166c1008a6c8cd30f7c01492648cb7387c75091a88c97142c88e46478bfa478c722464185aa3a222d5c3651f6111de276919b0b5611da064c36501910a4632e831304e10a1614287a9052118e619b8e768c5b1dc43bb88010fc211d41f2842b074211a22e9c0c501c1038e27c835501c646642d5c80710cd0bbe334918c81a7044417740cd81a6033206fc0c501bd123e74385c4890f0f8c84f442784b209845ff43f389624d121f4c3d522610a962d087ee84b3096416281a50a56460432582a30aca191c150864d054a301c2048405080e38fc5ee8481183e1bd4617821f0aae2b9c57284ed15e10cf62be894a84b30cf42d3831104c22fbc325863905460a8414b82a5178e15441f0853f247200cc5f2825907164da408e81370252305c9c98bea84b32fdc12c81a504ee09d45478abb150217ec17d8c35072a2a6a19ec1fb067a0c445e3802907c24c342038c2e869f16643f7433d981e0c445f78bc700520f7c2cd833d04b23a9219ec39905460a8414b82a526d204dc0998129182e2f947d08bea862309845f7935903aa00bc93c4279892e12443a242638aae1e0c4bd858b12f109865f7805780ae303c1f88057181e06948d7425f8a560fc4214405780ae301c1f48bc700ae301c5e6825f0bfa0f9c0d2894884bf01649aa4057806e097c76683b905460a94139805684bf3b3401c83d7179a0a8c1508297054a)) (q (ReplayFast.packedGroup 6 0x34ec2028d3e848714e47b987cb0fae090c123827f88223552123c5391ee61f2c3eb8247081e104c6618e0f235237fa123c24704e3102c6aa42478a72105c280813d17f6054468542438812100c20284070217352c6b3916919c90386067866b0a9a08c415d8197032200942de85b70a7210a4258843b0d4203842838d5b0d8a34b40928d3b218e3dca070ca3b162a2dfc5c1858b1702126c31b89971692212405087091a5a203c3628df2819f00cc335854d049208c42348645085610cc15d8197005e064400b85450b7a16dc06786d907960ebc1dc840d216a3f3414d810b01c2259c2c685891422295452c82431431038612382710b1e256c2768bbf1642126c15b89a500b60382138ca6909da292a123c58d0b1223942768a4d141e285c121c6370ef2173411d86531ba9042e9148dec819f02cc1e686770cca126c1d784050c6e090c31580cf0b1a15cc34b8a2314622994524827f0e3a091c1a684ed0f820dd2067c0cf0af62eec58e8b5f1736268415b870b09da031402d90b2819f29a45308a4b077613b408580ce84871364121869714d229845198a2514960ad41dd84ed04e2186423842318b6e10a411846658cca2e7c2bd8a528ccb16342b98a5089b316342b98697144628c453282b50e3a091c26c42438af62eec58e824316bd18f63328b19155a29045ca8b4f04870adc121870b0c791996332857515562c5c5c78b4d048a0adc3774665941628845168665148a0ad4377c71d0c7b0c3c26cc34d1cce09c2162cb71147215d45b942318576065c01781910b7a16dc3778445247a08c451c8b7316de2ddc16285750e0e2dc431e8e6f0d8a1ccc26c8d2c8c7b19fc31e91470d6a356a377c54d1a7518f600c847b087113665528b13061e2d1a1e5c5451f8d0b1651c8b730b162dd2124c54d0b6e092429181910c7a02cc36c802f0dde0ebc34185a707960b147f443cb89b20f2c25246ef8b6e09240c8863d06cf23541b389488dc314243038b7e8db3100c34fc40722b518f629182490d721b0c01781910a8a15342db867f0ef20a5c14d82db228e3a4c253847b0aca18f234bc6970ae628cc1878a248d2f28c41878a228cef19dc50a8573142519de2c6857b157918f6214863c8c9b371c1098d808c7b0ebc4a388d50aea25221b3c58b129509de33f80b2849300bc2a682d30a461534017837d0a8a092485a820f003216dc33585bd04ee0d9c1e786b90d860aec0c8863d228e3a4c23c843908d611ec3268c951ace353c674803b21921f7c3b580850286421c689464d8c9a35446a585ef0dbe482c5348579177d19362ab900d0fbe1dac32685ef177621843818b9e8c9b35a467590f30286421c68a463d85564c8a26bcc13180647e461942498a461534017837d04921b0c2db85bd032209a469380190cd609dc1b382bb09ad158e2b188f30e0e1c5c5624563957e2b0c3818ab489af3364692821f0ed9092600c86cf049204ac80d42d388120a8e20783f8849308d400c85b70cd616f42a6802f04ee0d9c1e786b90d861b3c0c8854505a6397c15582990492451c31e837d1d260a8c21c43678d7219fc179c497228e123421c42d38d9e1ae417985bd046a16dc335854d005e09dc1e786c3032215141248397053e0a6c169914706fa148c749822b09520a8e23d82a303fa0bfe47c88cd047e239a151cd35190e4e6c69542498d9e16f42db802f032e1b0c15d8191049234dc291937f05460bfc1218b6316a61c0c5b342ff957e2a7438d8ab485474dfc3268a3484930bfc26b81fd0546325c12481c7140a0bec50442499522281c1248a8685474dfc150c373153909de36186cf04ee0a5c1509227084e08d41519363072e2f445ec8bcf06e64492173c02f05ce2f4c151842685cf00bc12c82a3178d0aee15d802f032215142a685b706ce0df417342398c1208e21bec40d080e0fe2173c699006600641738e87212a1bd47e886c50d86046c2b1813b036202c21b3c40509990aee1b381910a8a16dc15d4367882206442a285b71f8e02cc173c7230ef20a6473042bb8d320aec1be8e870dea158c05942bb881a0aec39185df01650aee34c8697054e0a642b28779016508e635d85bd0b6e06440e38a15032e19ac52082bb066628cc11c864d143a0d9c34b42bb85f228944db867714660c9c3208a2914ce0aec3d387b505ce29a41ae86978d3e4282173c6970e060b9c529816513e51a7e20886ee8cef28541b58239067228741af864d0bc21bba326c36b14d227dc385849d262d0a8e02c82350c9a0a5c15181db262600cc5f28bff038e19dc9b191850d8a11a460b8c35088a1824523467797fe2f943268a150be618246178c351e2211a460b8445141919965208a0b048e28b2329d305109a1b622b1c2a70dd6158a316c4b11f310b5e758880d0a161a949768f9a81930b5c064444d86d61794124879a859b17b433b92de8527194c3e2868b052639fa00dc1d7005e01e400d82cd0331024e025809281bf10b406f87fd08990386062862d01c1195e1ab83968c6f1ccc320461b856e44fa30cc755101118562968e6c84bb0b4412e83968b9f19944e544df88b2137a29bc6670c810a0e15c8657050511de061913e88a32dfc51d857516f9113e5a78b9306022cca1f6c3f519b90d8629a8022825f04bc3be43158d86187473c410b87a603462018d4a819f) (ReplayFast.packedGroup 6 0xea43e587d10fae390414b84b109aa111464091a919e90a5e6488239a352352a118c3eb08160f140c98d3f1aaa47e46b340b18a8a033c053854d005e0df407087330b6e0924362803303220064058901b0361042e6478d491ac24b1c68f40e1878e1582053c0a7080a16dc2a680e1014e0aec0858d3f080e100c8ad8d43241a34e2085c0e1014e033c1e78249057600bc012854d0b6e1a8429c837d08060b4c8ad82390462042a11ccd5d1ac248346a4410b87521f2c3e887d71c823bbc0854231a0a6029c019802f046232042018407056e33d2118c0e1019e0f3c0178191004a16f42db86a1088a04940cb8c911a6208e49018d20832f12c42838e6a81c3029c06783cf049200cc2a68d451a02358c1cc8fd50f9610146b484b10f5e16842038d6e814f08c42a680e11a8a153469d82970c0e1a842db85bd0a9a00cc0cb8249019e0f3c6798d3f1a7a12c4284909b16361fcc406882d014e133a070c297019e0f3c1248033004a1a8429c83a90f9e1fd407082c51aaa354c67b84b10a0e111473542c58c96488c6ae40e19ad2356c68080e11ac50a5e2a6802f099a033a121c6071a4d08c62a680cf005e090c1fc85b70cd616f417383c70461090e2db866b0b7a153406782e7046215141f584070ac108c60678425019e0924019802f004a00642a6853907f21244244840d08720a5c1188243036108c608e80cf0a9a124424480190872009429c81190d3608c214bc0cf005e1534248848900320fe421c840d093a09240c8866b0b6e02c40b0829702524d3408d4297849200cc012854d0a7204ec121c6bb0463135c8a340cf832215142db80cf0462147412182970ef23f1c059424384861aec2db8191019e08c413b8019228e0f2c059849308f1090e2db81910066092406782310a3a00bc00c854d0cd61b5434d83cb0816101427f811b075e06c409d89d7136215d44ec4231848600bc2a68231058a32241ed834d880634e2162c02f07c20f4c2018c8a8463090c118802f0a9a32341f08d3a848708c40678503049200942a686a1058a090c69d8d531aaa11142588e6a858b00cc01780250a9a14e467b8cf319020ea420187cb19ea101c3eb82b7a35233fa121c52b019d08c611880cf0a0600cc01780250a9a1a841218c9119023224258844507ba39aa121c231019e140c0cb80330a9a1a841f182431a7e33cc25891cd0fe6203426784d3014e2442121c3e30462033c28180250a720ea43e787f524624e9c1218d668463033c2818249005e00942a685391a7a323c1ee91fe81c3111425885051cd5033e067802f0a9a08c42068cb3082203840128539056e32241d487cf0fea473464842b7819e08c4206841101c2065c01980250a9a16f42db83e3048634fc6798d39096214148e68819162a1fcc050882c84ef1a0c13b424387c6009429c83a90f961f543e787d70ebe1fd48e6807b082210346a5407b87c601ea118c0cf01c200942a685b70a7208c41f182431a860ea43e587d50f9e1f5c3af87f5239a359c2058d4f00f7201c03d424387c617c484c91f916fe141469f840b1a7108c6067802f004a153429c8c9523f23222070c0cf04920aec0cb802f0322009400b85450a9a16f433585b70a720384118840b048632dc8fc8cc884870f8c12190b507c6091c52081c7240a37d46e186e104ce0e546fc42478be23582121c0b3079a114431b84850c7a0b143308b19144215d458b42318a7232cc8ad8231048638148fc8de28487090c2ab8d6084872e2c8f385f10fb241446fb4231997a49a466440e1819e092415d802f004a15342db853901c2154c1e5840d1966105469e83a90f961f5c11891e71a9103862f18411081a10541078cb31a7a48141d487cb0faa38a43eb875f01c208c664e8cbd2426331a070c80710d2360a067c249057600bc012854d0b6e14e406780e10462178c2068415080e083c1d78d891bd633041d48ea910d108c607080cf049200bc012854d0a72154c36c8deb19820f841d487cb0fae10348988dfc81c3033c12482bb032e00cc0178191004a15342de85b70a7203842018deb198238341f083a90f9638a470f840f1b110386335853922b602cc31b80e11bd632dc6fb8de3081210148d4855707b635fc6fa87df171e11443b584f11eb903860708243198238346fe83af0461090e20484050486327465e8cc907a64a62121c3e108a218f422483ab058a1f2c23484331c521f5c1218e031b060adc7ae4243a35242ec6c58e1309de3d72070cd991b4a3294201840707c20ea46d08fbb1b55033e15d8033005e15342db80cf01c212c41218d97193e100c36c84071b2a36741cd83db2352155c3ec8b8b171e172c3f24243819e038412482bb032e00cc0178191004a15342de866b0b6e14e4121840908061b6420380b30c6e091c1e983e11941091e1d484510c7a1f2c2218e290fae0b142348433056e091c6508c9922d232a2123cf5d048d0ade27784f116f1091e6b891a91ae9090e019802f004a14e465183e107521f2c3ea8e290ebe090c23f8da8848700cc0178ca3004a313462584151c6235ca070c033005e00942a6853901c2090c6518da707c20ea420587cb1b3e1f5c8d484111b51090e2018405080e368c6538dad07a608c67dd83a881c3365c2028d9a819f092415d8033005e1534335823108d210cc06780e10486))) (q (q (ReplayFast.packedGroup 6 0x104c648422b87ae169c5e683b90832276c0178fc10092118c146822b1ac2306c2ab91dd0c4e03ec74b852d00e234f44b281cf23ee3b243f888c30fae13bc806422b87720a347e089f9009200bc1eb84190a0a08ac313896712f2252424880fb093a12244a98071113626044ad856b08de25c4142818f122908ae28283b9051a169c5e6804908c63f0401780fb0a5a01c44b281cf0aae30cc7648961271208aa146c04908c600bc8ad934f0ac228dc725820b0c6a067c78d828c93b70f5c4ed8c948fd71fac1294519882233920acc1590a31240e2098d66896b12d44814a05882234fa4feccdd082634fa4fcc5f10c1634924fbcce31e8633724f9d38f209927c67a18fc119b926e64dc8d4289e7469c3f887d70ff220dc2fe83d70aae16646ee900d0ba213cc86c49ed8ec61f643f98f6693d7149c8b849e98a5a41fa4f3c52d1e89278e07a838f02663b020e8c45d03a1278601e8e290eaa41347f18e65027a4b4c683477d9c521f5c3be904c93bb18f46b149c78a12271a4d4c08b1351276e64791cd096241224ecc1370d79275e10490cc93a30c4c48849cb811611524e4c3d12426249a4e3c52312cd271669991031ad926fe0a98ce69377434c90d49b99e8632521dace9719290b5e6728e971921058e28590d70fe6058c16b8539076926de34384aa936b104469049b39d623bea4d8cef10ed126be258850522ca45123e2c4450f8926b62ab88d09353047c22a49a78d8a189a4d0c55711ad265e2fe8dda8fef00f43c086c10eba1f6c3fb93bc932b181482d480f901e47324c9cf0f1ce5229e1fc88d488ab010c453408d88aa02324bac59b20b125be3e58fd48eb31d647bf495f8bfa14fc1d28eb112bd258e92d910a92bf166c8678f9292bb49647ba4957a2ce47323d3c1230f4d254611b8ace9283082c8744927882235920dcc01f009606e40cc483b90763492490cc83123f168483448579a061d5e7be8cee8d671d5c42b86b2903301641e883a10a42106485688190fe61fc406b87cd0fae44cc85d843b08d60fe4253490b8452178a483c6a912d5240e2d287e491af010c46b438d840a0e32478c3f51fe52396017914f003e03d403848d7843e16847b248d183fa08542d08fdc8e6743743fc88150fe61f3430583d10d52142c1b987330e4216142bc83a900021932460d2731f151e662fc8798914f2e247f1400f8426003a377c5fd07ae1bba3fec6050ff91e6610b90a4801f0b8425d8143201e1d8c3bf8793001e043a0a0c1fd0b42085c2a887990f221e4c3b487b10f3a20c48238e3d201e12fc12791730baa05048c783732271218e1b98a9890c3111401583dd2171216e9d78762909b0f7439d48498ff64732423d261213d20ce88a88238fe61fc43c98e291c7a002c71c480f909e1fc2403d0ff107504fe091804305c21f1c09f81f107a212dc1cd9225279219343f985550efe1f948a985a5000638dc85c48018c0a1ab43fec53f1732442a0f8c1430cc1003e00781f08f8f3eac7bb47c5824a20023e0c4b10a0a134a0fbc1f724b91dde30281ff07ae1dda3dacea7211d1e9e2d084b705c21e1c15247a1823e1e922f0c3d907521e843e581c10eaa178426382668efb13bc85d477b8ee246d226fc6c709bd1db63f887f50fae1d749dd91e68ecf009c00a4755807a38a43eb80812552479a03dc7cb0faa1f3c3eb875f0fea01ea3a9c14909661e2c40284728b63166c10085b088471804211473f8d5a4afc2d947338c16192c1b98ed68deb17f4377c41f0dd31fcc758867481cf039c03346e1824e3a7a36cc5a1042a1abe9108f468d2f06cc73443b588760ed2182c6ff0e0a261a0dec92511620c1448a41b7836e06f4011464d8c9a3ca2349d28112e11a2e3468f388aff15fc73480b28cd7083c84e4335866a0bba06fc31301bd19962369028845f0f6411746618a0a4c82329d0ad0c9b41bc14045d38ea6174a057c029015d191620f8823217118f68e6863788fe1fc206fc65d01be43b4357462b99fa07fc6774619871e1d121aac35509f246622e6c67f2675172e0a98d3a8b1f37242ab8dd48b1b054c68c45898cfe1a0439f457b842a087c6bc4573853a44aa179c2f300e9159e32a90048aa307f47b744ff826e234a26cc20923110a961cd82a489af0f6c9cd44cd862e27e2215c7090855128e37e856688f3198c31b427584ea4652238c3e3239d02ae09080aa885717945b44429a44e4b9a212c39b25650fee98c83fa87974d6478e43c7a44e3d2a1e2ccf31a52047c68343bb8b363e3477d43ab86b208a21bec0c305090ae6291806e856b193410f82151aed0a4614d8e5081bf0ad414840a58572029406f4375840e171a179c4a300e10b9e9179224858f071c34940ad823e02b2162c0f124890aee3ae8f12815b00ac05642b78cd6154214bc0c5058e39f4345427b9a1633dc0908d5284c7116488c42498a1a1dec06d4231840e187c2e2419180660a2c1058133108d042e078845d026a1ba2067c02907be3ae2058c27b012e451a053c29b051a452a012c5b70cd616f42a680cf05ce029c35a82bb00320094296874325c60bca012c0a7019e0f3c12482bb006600bc0c880250a8a15342de85b70d4214e439b873306fa0b4c07080b1023a057c83e823107f2042c20282631a8633fc6748c951a4a11149d54263852e32241318d38852f) (ReplayFast.packedGroup 6 0x249c0e38fe10a4646fc72b8d1119fa050c0138a7a88c3000c15e83b5808a3d0c8df8fe11926320c3db814306a3104464842bd857a000c29185011cae0ed21a1c0630b2e035c9a842bd857a000c01b8f4308b232141db85fd0da50b5e20a8ce4857b000c0228fe10519056620a8cd881bb141497b400382b20374001872d07b201148bb84aa82b3000c0ac800301ba01141cd9177057a348c2fe91a70f6e0d1c09fc13f27910af61ec8ff30a9a3f4c24b8fcb19de009c15e876d06850af61ec909722aa15bc2bc89728423018c784825283471fec8a24159a2ee347a06ec0dd00060e6c0ac8d1f0bfa469c3db93c9213a04fe1a887f281bb000c021804501ba0f5c0ac8d231a3e321468c802f01f604fc2088d21242614140f88fd50ca6340c677856912b904fe5f88bed083e1fcc3f887cd1c523f548268cef027a186c68b813f1efa340a0acd1770005037600191771a4623c46424005937e3502001c4190736000c2d382d707b2001430a81531a3234f460085fd234e05640e390970fe61fe43f887f519e6156c3d187d70eba03c485d8063018a0374922859b20d2341a002c2d7000600dc0d18d1f234e4d7c9ae87f319f200143c980f108c20d247ba81ff1a5e42f468641a3808a0e6c0d185fd0b3626ec4da41a387b2429c3f887d721761fd43ae87f90f46181484b867b0fe6169c1cd935f038e15542ad806301ae031406e834917c618ac1268253057a265425a8211057e14f425981a28693118487e40dd8c0a07fc126825306920afc06e87710f5a1bbc5fa42d7800601142b082d7082a33649338cdc85af000c022839b0bfa166c4dd841105ad193610185b480070114001828d882a339a001c28d0c9a1854001872d9a3e419469e461599b2419466e4003979a0564335804507b2000c255cd19245e0d0e8e689b4800703c420c805907720fe41ec839b0c164d740e390dd20ca425c00187f30ff21fc460185530efe1e8c3a687d7217611ac1a184ab0a72451c2cb8453136d12ae601929f1e4612aa1a1c77f0fd2341c83491530fd634a41b5820b051604cc35d8342895700cc0788f75094e12ac683861522a63c941058d288cd733cc8328cee82b30f649af8d1905ce3f540ac92af0f951936146854d1f9614041daccd926be33520acc02707b201149af86070eda349c8e681591a410a36022828d08960ed42b0c41519c50ed607d850119b233741eb90dd0c161fcc3fc877f0f9a1e8c7ea8cd5076a19342a9861b19b615840fe820f049a15bc1d483a5000610ec8a991f319ad186e145813321c602ec010843b253a217a2b0c60b07ae011466d81fd0e6633ac30784110a5a178c67288550a0a255c59f81ed15d10ed60008009240a42e429c843b23e6335c8a983b519b5140620a804488970a1402243b5826622ba146c0451fe60fd4142c41518fd011602282851ad60a341da8d61234e1fc43eb87f31d6217f41eb839b0a46112c67487b72192166c7c984f51ace49dc67f92891a8613ce22c908e8897148c6198413078e359c689859b24810ed602282851ad6469c3f887d70fe617f41eb839b076a33a402187b7214a43241a8c351085b031c2cd8f9320d226ec3a943b588264ab46b3428d808a0a146b591a70fe238a4146883b19d10a361428d25083201140a9828d1ac2350c29189b91cae4d7c67f428d850a011420c81531a86349401b8045050a35ac1eb839b076a4d7c67f80f108c23dd468984b7132908be20c83b9045d0a160228285051a377484c8560851b3f0484c8c93082613cc6484285a78210641468153050a350427989fc851b339c3bb844a850b3a5c84c8c850eee324a022c045085a33a461985a7179a0a1430d82070a020a3464a428587ae30cc2d38bcd0c36081c1428d430a02325417380290bca01ee03d91b08a0300bc0ea8e731e7e45243358264850b358430d820707ae30cc2d38bcd077200dc7f9854d1fa64d3c94f872d192a3f2c1428cff1f7a12442418d67004e171c34c85010fee04f40a88fb31a251cb6103900303aa480c769866b8bca19aa30dd1771a49158601c8043201631fa216c0452132158430d842d08960f5c2fc8557207e337493091f68c3703ec7a880391bb915869e08c7e88974f0466c442d9fe6153441e83cf18fe40fc642437580324442147d0d50fb10116022828f051b3f8484c8d4305ce0a3430383151add0a3e142909912050a364fc8d2505ce4d7c6a1934b19fd0a161ec90991ac2141425891cd0fe648bc4068d430a9a3f4c7e5843b19fe133c9af86a106ea3492115c5a1249901162d38bcd0772106411584c1008a0a142098fc1051a359c61191dd0aae189c37b85270d8625944be842d12fe0124231802f01f60a3c03888c3039e3b22022c22b07ae0ee420c80451f820a344fc844b0aae158431389c71add158636192cf137233fc51e843b2121112e27285a7083225e44a386270a4e1b0c4b2897d085a25fc276895909061ffa216cfd10e5a1ca44918937058225ea022c4c107ae10641cd83b917922f1464a8fe10aae17c464483f923ee148c6ee87f30ff21fc40008009008e0114032877f0f9a1d343eb84b923f20e9c806865f0a7610ec216846b0c5e112c25384a51f3a421c06b8687190e320c2ca84bb023e3bb4086861b015108ae1eb822b050a104c7e08d6713f234842ab8846850b)) (q (ReplayFast.packedGroup 6 0xe6c3f987f11f261f5c91690bb19ae139c8df8cdd00522062085c9ed027e3e4a04ec12b1d7901ee022800300f6069c08584c1000a08d42138523039600bc0ea8e73003a47d40f7809d03d6180420f87f11c52413409e8f170822308c79f41ef9f8227dc0f6d28919a9072e022800300f6069c0858350834f0f3c71a8f2d045d04fe09f841d0fe238a43eb904d09ea4322085c4e500f600140018235008a148c085807d008607b401781d501f639cc02581ef03d618042849309214a236444c87f1034e0b0c3eb81cb2192174c3c741ef8c2e3e044f38f3b025605720f6c07b02160ed400289ed073632247c9813f083a4c843f884f5271504fe27584e713e5042e03d8523000a000c085802f1f8207544f88e73251200748fa8cd4821701ec0028003179631fc1e3859b065a320a03dc3d700f6011c022809d021607b4208813e83d7000c01781d501f601c40028235084e30dc0f5413f800a0e6c6ae8d690c02108c3db813f272907b6001802f03aa03ec03893c7000a08d42138d3f1806146c0f5cf3f0f6e04f478b410b808e0d44022409d800a000c022841119221ee47c0407b808e01142b0828505ae0ee400181d51f82001420c8f2d01f64f1c1f6851b25121bbc66a931f1085011e1eb839b008a0014023807b0fe2469a03dc00513da0e6c71487d7209a432427a8f92808f42a42b04005800601140028047013a0b9c2f2807b0216249c02383d1013a00a4002800305ce1794022807b021627241d481eb07a200a41738043077220643be8758821700a41038f111f92464420885390d72178203dc09d008e0f4403d8d5f245e47340f68d6480f7000c103809d008e00a417385e507a201ea04ec0450216027449341eb8c0e35b204ec0030216324c0ea802f185602740028235084e148c07d8e73003a3cfc8fa817719fa047409589cb1a21042e001804502160d441e584111845042e0228003013a3f2429c804707a2001490983a5075210ec01591911f9200942a2854b0a46042c1e580fb0b99042e5e5810b19010276022809d1abe07ac49341ed882201120f5c04707a20014909866103e23f5409e8d111efa33f204ec003008a043404e8350821b081c30983cb03aa18c431d907d25b21b542e2409d800a011c1e89213191e19840f88fd5027a320c7be8c80808f00140018045008e027408681eb124e00140228003008e027408681eb1a82010c0f68d6d237e344491187fb1fc507b600280450006011c04e810d03d6350437b85271cae33f422c91bf138a26a468841eb8006011480c8613040e3c446a284111a7e27843f89222808f0f64023409d800a04340f78045124e357c0228003000a010c1cd84e513da255c28291cd0fe21fd471487d70eba38b48268fe3219207840f681eb027a344423584f9042202743aa8e650dc233f449280270ed902766b684e51abe0a3404e82051d0634cc35489291cca262a04ec09d1cca23fa04ec6e1151233f4248809d15150a3614682051d06241c699428d89ca44844fa4211800a38a4826813d00860114001839b0c2e1d5437286eb26663df4044876719f907be00180452032184c1038d3d140a300c02189ed0a0a12c48e687f11c521d548268fe30b8a170c09e8d07105a1a64058811d022904360018045008f043480c8c03008d04366a082731925011e80c83cb191100160018045008e081c002841517c20f2c63f82e7021a3c443038cea821b01140018047000a10545f083cb18fe0f44671922f239a1462023c28d0089001680c841519b9000e022810d136a043400182111a3200142fe83d1008648943f88e29209a3f8c09e928510ad000e0868d230006349c303810d1a46084468c81ef05ce3212001c211021a34641e880050006011420886c3008e348496785392426498c67741ef821a011400180fb0a46084468c83d1000a010c91293c90fe211ac71481c519de28f4208843b1a42421c0accfe31a0504361eb860b100e00161088419000a169c086858d19b1043608683d9000a429c3f887d7217611ac3fa875d0422000c29183d900b210641dc83f9038e4d7c031866b01ae45fa086c0050422000c022841519b2337463f8605244a1fcc75880fb251214fc66a8a7d259e336c350864c800b00141088045082a1852023c60f1fb100160228159008a112c20883d705ae03ec20c8211000a000c30580470a461a1460185cd038a10ec51e8be6808f43743f887d70fe61dfc305802f0006148c20c8211000a011420a8cdd008e0f041df80010aa6481485c853908764a7c7ce908719b6335c25d92a319aa4b3c364810a808f43743f987cd0fe203ec291839b08d6011c0e28cd521de10ec8438cd70976043492041c58a464b3c7ff845d0d861b241448e890951043666b87cd0efe335487a90ef0056005421d81ef1f3a043408f8cda808f11b4237846b0ff21d343f9877f0c1603ec2918001008e0ef490290b90a8214ec21d8f9d210e12a466b8687097616540e282bd259e3ffc3618e6c857b336c5ef8cd5023e0b8c781421189560af42308003008a08448df8d030f6e050c4da4211808a104410885231cae4d7c67d421187b2429c3f887d7219238a4826813d0c0a0e6c3be84f520f211ac85387f50eba1fe43a687a30c0a0f640e3852308b208442d483428957118415e80031fc2348c0228fe107b2) (ReplayFast.packedGroup 6 0x5340bd8d2d0d0e345a187c30f0a790cf64a4833d12891b865948b0f060e2d92325c64b1a591b4e45686d317521c645ab46d38e2a1c4c3868b548cc318546628df2860b481c182937b127519460b78ab102ed0da6471865111c1034e0ba80d306d21982349cd2703fa34da343cc871a523fb466d467b8c560842335c1931ad119860bd866081df252c37c894e80ab00cc047805501dd1996433938717521bfc5aa46619a6e4c4490346538ca634b2187c30f0606443a187c90d061e246a2c0c93912761c0449f435186a21a4c2c5858112e50bf618782fd1601194e3258d311a6e14244a1417ba6b605ec18083131219092e1258d2c8c9b354c0928cf68497092c6a942119aa608446aa464b87c60f74658462b8a12142c6ae461ba6fe39645d1870516a5174e46588bf0b162792266c5d3150a13345888303165518561f183dd197110ae6b48d451ac6325c0148eb8837f1bec0df8bbd08561c345b5431d863a0c5c58445e1840e152c0c78e7b04dd174e1b58b03150902664778911063a0c0c4a687c91239008e04c80228b630f847ea45a9941628b41878a208b1b00ec87387610101003e0fe800e8afb0dcc3068ed881bb03748e64569904e1f022b0c3dd1955146628c8a2e8aab049485f453d91d223ac17d88ec8a33295c37f8a5888e300a42384009821e0024042450d8c161ea2280c9670e1a25a227cc125263913ce7ac8cee89bf3d0c6a442438c16090a26cce690bc512d628284b11e164512259c0b103c512ae3b5808488e703ec86240f381da049c29680f281bb1fcc40680dc81e7023c079802f02de3be40a588c088cb12c4092878888c312ec87c445787b632321f6d23f1a75025679c80950045078e0958fa8838b1aa48b2864a81570f4405541978006065c20a8ce0832f000c0f18c13032e10446aa8fc90a8a08d421391910d723a4c1e58523085a421c0e28fe8877f03c421141e38822078a125c1231a15078e0cb80031aaa10b40018d1d032e33dc1258c8d0a46105467081e31a1604ac8df91711dfe34ec6968d5b07aa0efa125c197000633dc68e841519c2078c685812b1dfe356c12581cb1a59092e0018d1d06e6000c20a8ce11a3a0ee44788d3b247e092a0f1c04300060e6c25d808b02863f8c22a8763023e1dfc696810f0d9e082c45c82df230a2a4c2a685e506d634ec1f6802b03c5112e21d91e4838b04746468d0b0f4a33da046c13523ea02340e24449875e229a218c523259e3ffc078845d0d862f02216c5231c35108e10581ef00424df2171c441089220fa127c4ef219108462838d5a832f000c6a981972032093a0cbc197049e0b8c00183b908460ebc69d8003085a34b40218c8d082235541088d0b02460b840a187c6842300cc1038043011e049c1088e9c885b000c1048133191a00a473887cb1c52084482684111a16050c6aa4423821a093a0cbc24f05c60ee421183af0006065c6968d3b0c26000c1038cf71faa111409287d1082217147208d550d4246e20cbc2090c26000c69d8cf70056111420885c509b2355435081971ab5108e3098043000634ec67b83d300563f5422287cb082238a43eb8d551c5a413486490d109623f8c277820f027a154c68590c10bc63e0408e8e65022d0fb64d88750859723d447d856b0b0a23dc46686830a6a15cc74582ca877f0dcc125c1fd04950ef62b5893686df0af47db8fd2849f0b8c203824e86db273c80442e7811e008a127c24f06da4d2c0018d1d191a071c1ed8cf7004e0b9a1b6c8f1049f000c68e83b91a7648fc1278c8d038e00a4173cff121cd093e1dc80031a7648fc6a98d1d05ce0ef4696800318223034021839b0ea2092c3b1876506da0dbc3e684b50fb6011486490d10822156c2aa86651aa9092e02187510426092c3b487650f461f6c9cc824e877b000c1de8d1c85cf000c68e82e7000634746a983bd9a760ee491f884119ee010c076861b237a1f2a164d27f0b160b220cfc19f0a6a277a1dac3f911dd0d4646f88db0afa23821a4c02920aa0ea2165c2cb03410d0e66c832d83fa336a173c1fd1a590b8e0018415080e338216bc13508ca148c26e42bd841641ca146c0f10691098629084de825b023c11a8261006e0814145812d21b6151c85842858a8e4a7a117c03325d508463eb90d10aa638a4826813d1c5a083c30985e30b8617143408699016204520f8c1d51da502fe10280be83df0a2c09990e283d707540d541cb8a4645c20d5c45d1e65069e10381d5005e0f2c739829f202104b60968457243d04fe2e189a70b8d042e519858516c501ee29f85b0808f1aac29e85ae808b150422183a4800b3fcc2488fd2800700148d380050b36000c09f8523008e01ec02287f31d6210446b4860105ce13cc69f4003821604fc29184c1008e01ec0028003008a104430b8395184230748d386f707b20e6c3f987f10fea3e4c71487d70eaa1d74716904d2192434437286eb0356086c063843108e62024402878d0f66206c0a4850d0202041417b8b251cb60afc031413f800a469c085804700f60f640028045027e10446ae413f87361fcc3f88e290fae38b482690c90bfa086c216410b808e011420a8518808f01ec1ec80050736042c023852300f60f64002813f0a0233ac2cd860126120b9c3f98cdd1d6213ca09fc005234e001402283b9082a166c023807b07b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65c03a82790a5a1d143a0848d0dca451c21c80b1012242440d8818480eb024c0cb840d03ae01a43078589041634ac0c58195060a00bc2d38ef700ea05ec06f83631e71024e034860f0b12075c0c58305005e024c29693a0860b075c034860f060a0d060c585be860b01a430785bf081a0acc0eb8207032e15341fc88d51dca346a16ac2b307f208864a2925f11a9075e87d8068812b00bc0eb8181012a49ca0c2cd4b1a8e352466f880f1a11024e1e7852d01f6024c3a240cf81224022052c2ef059e024479c818481271a345c34073831e1332034c41500d101b66e485091b9901a6049820b2322065c20680731aa201b468d8d2b0c12148c2c3896700d239b416a8657122501b60399191012601b402c8197081a033c2df820b1a3634ac1b98935127a0294499870f0dfa24ec49f8e6d1cca05ea052c373014a24b424e8305127617641de40a586e624f432c80a50b0624ea052ce6d09261284245890f125e225c49883a3014903fe07d84ac819f082c2a581950b72062c6a88d1b0c12033c1108373086e2d9473286fd16cd033e6a88609019e148c36940cf9d12148c14d829914a62d4c114823d15d1024e20a85c50bba065c206919100e6024c2e38d510b8a173c06785030ca603fc06a40cf80e6065c20685c71aa2024c2e285cf0a4601a62ee80688127065c206919100e6346c6a8806d0126140c06780ff04420dcc1d58aa10e1e2a7a07fc13709c1033e2e385c509b6177424b80ce8127065c206919100e635442e2806d0126148c2ee86648127065c20685c71a3635442e28e6d22fa452c04985230bba0ddc1a080ff0a3101ce039820b232210340cb8d5101de34ac68d83731a921aa449e896b02d2059445a835702463df468443579a5635240928cf486832ae454c86ff156d01ce03985c6864b0ab418642b9805e264a156cd4919ea048468440ffa4de2542077c62b1a8d03561d58d2a812713349b28d2a80e7464420681970a9601cc10585b90316354468d8d2b0c120dcc49c88df0c820a4473482c880e701cc2ee85c480cf00bc156829b039e452c0338f8a80e7065c20691910a96153429c806d0b8a35442f280ff060a194c1c08181031e01cc33d83ab00d234ac0b4834080e735441c081cf03ae0c140178357072e0c9446e8073181603bc15880e9012619740b2848901aa0ae232ecfaf02dd01ce01783cf05823ce407480728703194c182802f0cf60eac0348d2b02d60e0407c8c0b1f15194e47d88fd0df223fa07fc02f22fa3a2485b80ff200110de1b986e0875707f468d43898756178a19cc5e3082a08a215cc2b904f648147828cf4860f10dc06642c198ca3172067c54b005e39bc736917d1d120a6c14c80ff00ee007c02481990b72242a036c0cf0b7e17740cb840d00da3f8415983f91aa203bc0368fe1019e22e473682c10c8218cc333842d0a461384178816702be0c1a160c40d1fc20fe41c440cf8a9610340368fe107f20acc0cb85a7019e17742e285df1292062c4a385750891033e3298e6d0c82037a036c0cf0b7e1774206806d07f2033c8c885c70416001419c81970cba394c6a8836900d209140e382c08cbb10340cb83051aa1161e6a585091a8d0b0691a8cba80db0ce40679191081a0b0432e835d098e190c036820b04ba0a442c3406d881a0acc2e085d900d90b0619c840d0566169c160865d8672103415981970ca703bc6a84339881a0ce41fc856f892e3f4a19cce6d019e10348c881970ade399419c820b1d6a05ec695456f9fe6033c20682b32322194c32086350b8e082c72982910aca2514224856f128d194e736840d07130acc2d380df929a24444a7892d0d221bfc06f43399cda1c5c0cd86331d161bc2159c3cf1fe60eba067c197081a14e42a680cf05660ebc1fc83390bba03be077894c8583399416040cf9c02381c65f8de9019e382219cc40d032e46442a683f9075e0acc4a6894b12921c34700860b1a4d0ace1c485b90a963a2415986411cda10342a683af07f2065c2d38339129a24b448882f90676197473286b1129d0e262a586411cda10342a683af07f2065c2e2820b0673253449689d11a55026604c8d2a819b0334240430785de0df4183848d032634c448983391ad10c1e329891306721984488830712390df64648917113a0df44aa43398dfa2464183892a85832474496894d0582252a13ac15d02e9052e1058129029605fc13a82e9029e045a0a5c129005e082c91c81a1067200841748115029649ca143c93312d21c644b340f983ae0a1c1c480f905b903a607480672296389a343c6870eb21c5438c89868eb324ec386893c8eab00a40158c808ea71534215c6610a7210aa3a8cf1926224de438d89888e67342c6a98cf721be338238bce6d0d1e066a17fc5051ad1091612285070a16374a11dc23b05fd09166eb85091ba108de3cd82ff046e091448241ad835a345211dc23b11be08dc48245018e2e1402396ccad07c2370238bc713130a1bf44c147138e2e1c1c4c4423b848a08ec46745018a0225aa2c5c8fb119a162c47c4711807611c47d642fd85fa2d3a17dca9714fe0bec544442b8856356a30acd5b0c2a10aa384c8d5048a252237dc01924ad16062c086fb0e321c244c4464d8c9a34b237dc9810e0a2612377cd2d1a2e34dc30686879306260438889388a7b11e41a841118222) (ReplayFast.packedGroup 6 0x65c20680232032153403685a706b201a403385bb107a153401b934b1d0a066c0d082d100ea15cc745902280cf40641b782bd0c861a6414885650711008e20a84110b4e065c206835900d2019c36786b900da11e426380911f92008c2dd80d51aa223ec29188ff0e0623ca046c2b30769008e2d38197081a0d6403480670d9e01b40488fc90d72131c23c85c32596033c017808d1d32061c0be825d0bc60aa41ad8e9b25a6192424080e700d63ffc01140e78a4603fa046c02f08f203ec0cf808d1d09033e14883f91ca615fa048c5a7032e10341ac806900ce1ae403684c70d9e16dc0c1809105220e02048c5a7032e10341ac806900ce1ae403684c70b6e00942de86cf08f2076c04881ab034d02462d3835907f209dc2bf80b3228e0a6c0bc80cf036d019e20885a7032e10341ac806900da11e4086806701ce070404885bb045203546a88d2b01de23ec47a8d1b0b0615f46a342298b4e065c206835900d201b40868229005e019c07380910b7611e4199832f064e068401085350232095c90b832484af03ec98140918b86082c9c2825d06ba02442f140e780ce065c20685a706b201a4036810d045200bc12b85bb1e1e066c74280e700e1095e01784790b86082c14889df033e15943218e7680cf065c20685a706b201a4036810d045216dc0c18c0b00ce0b4404a86bb072d019e2d38197081a0d6403485b700da060c850810d181616f4114802f01d2019c0388e690372178a114c4790b4e0d6415983f91296052c4a2858508920b442b98e8b1c3a2e320a5c3f90b6e0d8c34b8366821b043410386130b86184c03685a7032e10341ac8069030642840a581db8d2e095c2f1414b881a184c2d3819706b201a403683f9040e11e42bf822304d103e607d835681233a6c31a86430da901d614f82af03b501b6208806d203201d404885a7032e10341ac8069107a3a34745800521421d446a8406d812203e47e485a7032e10341ac80690d9e01d40a585bb1a56148c6a88229057201b2114cd511d1a0a1a0a5c197081a024407c8fc90b4e0d6403486cf00ea3a3406a8d510a46170c7e485a7032e10341ac80690d9e34ac0a5806d0bba08a20a5c8631a3503e62d38197081a0d6403480f90296082c2dd8d511a56346c15cc60906e624e20a5c41501f2065c206814b01aa35446958d1b06e623b20a5c5a7032e10341ac8069059601d419b828b01f20ae41608e8d0122176c18682ad1816052a165c5a7032e10341ac80690d761b2c03a80f9058200bc04890b10342008416580fb260612242488c0b06090bee08e818485970ae42d38197081a0d6403480751d1a35442ee875085833a340e082b307f23a2c850894b125a253c3828e011bd232fc6c38d2700521b6a15cc0910b850a86159810b87f20cf207cc40d00ea07541fc82b30122169c0cb835900d23a34309833c80eb169c0cb840d06b201a408585bb00ea024401b819d033639b407c82a101aa20f401b82ca8543065c20685a706b201a408585bb00ea02440cd83371fe63f4c00292c084530dcc54f8703154501d620685a7032e0d64034810b0b76024415c82b307f201d446a410b821602447e98ff3092e0d42085c22901f2024420681970b86082c6a88d2b1a3618241b9810b16b508a607c80910b4e065c206835900d239b43bc8375203e0a6c14c90a1082a103411485e306c200bc16a40f99f92024620880908163103413383cb04460fe42bf4091881a03e434b818f0b4e065c1ac806906ee16dc2de809101621ae4605809505420c3c69542a19cca0d7c2f1418181aa0bec69540b18b7a152c36a8d2b0d360c3a048c197081a169c1ac8069082a0ddc07c81810d9e1aec60580950542024482f91e103de0b02048c5a706b2302c8a380b101220b02150c197081a15340ebd23f1a71025604a914681f310342d3819706b201a42db830306720ddc20a81d7079e03ec07c82a0870339a448542a18b6e16f46958d5101aa346c30482a081f316f42d383590d9e1aec07c819118160b0409480b122a2478408c82b10652452a160c2ad0309075e20685a7032e0d6403485b706060ce41c082c1081a169c0cb835900d216f401285b706060ce41bb854b014f09dc2bf829b03ae029a160c40d0b4e065c1ac80690b6e0c0c19c8381032e10342d3835900d216dc1818377004a0ce407c854d06ce024e160809286ef10342d3819706b201a42db841506060ddc745869721423a442f14377881a169c0cb835900d216dc18183390a9a16dc1bb4381854e15fa1bbc3f905660d9a19cc7791cde0a6c14c90a106710c0e2d38197081a0d6403485b70b7a452418185a7032e10341ac80691d1a103434b81970a9a0acc1fc85a706b201a42db83639292252c2b889468607065c206854d05660fe42d3835900d216dc2de8267044e088c734857f1cda0d8c3e48d2b05fb0bec2d482fd0aea2cc41818b1686c7169c0cb840d06b201a401285bd1cda066400f86fb0a9a0acc1fc85b704ee152c35d836308a2124c245830486c7161c6a84359979a318a034c41100d10d5e28d90eb02e901d64a2819b1cda16144a5406980d2183c03a85be860b436c81641d781da2e1a0c1c2a706ba0d6426c407580d2075c182818b00ea00bc3078385072614b407d81831f15024e07d8b8680eb105404980690c1e16240eb820b081a)) (q (ReplayFast.packedGroup 6 0x3a1c06740e787060754073932304d103d623c80ce81d31d5485c40d38d9e1ae472f814b0f91018e103907300c603d403580d301d2356c069847907224b2c1038023021a04649c2811b920a23e40ef89248233066c4ef866f1e7903a610380251d0218ec21580e787060e4407440d3840e008c8a486611ab635bc6a289dd1ad1018e07a820707164524330806b0046034c6ad80e7021a04640e08d6f083e1fc43fa811b0eba018c06b84231a8a1d548738cea82331aec4a0819b1fea0ca431c8119035a174a086c5f11add039e35d80250a72081c1c591491ade17c420f87f10fea1d7408d815d02660a2c99880e7245604320aecd450eaa47e208dcccb197211fc668410d84ce06641af866c81eb01ac077847907164b2c10380231d0e03d4081c0b102d2059408b824b116622c438088b681eb0e2c23c92cb1d0e02c40b48165022e181c47c898511622314492830904b6040c36f8db481df081c011806b1d0e034c2c040e785164cc487180bb26360bdc21a82ab228d037e078819081a73a349968778816735bc0598215120902ce2fc8d6e81231e6c059844d012102ce49c823d120901ae035854d0b7d01ae035802301a64ac405980f501fe14dc06f40b381ce034c73c829100464ac403580ef1e9e394c06f835100464ac47e680b30a4603fc2708483023503fe26d816909c5037e291850081a7043407a80ff01ce04340358f4f1a6e19842e280d3032a061c1a840d38046169c0bd869d01be148c8fd8e5d2516034c270410d8d0e03fe01184170046042c03580e70b8a04342df8e6d0b4e152c744852323f603fa0a5c2ab096503a60ea80e91f1504460018d5080d701ac08841238bde18246ea41118046105a035cf4f01ce01ac07785c5040e394c1a880e700d6008c95880ef0b8a081c72982911f9a04443a9411b82be19aa088c2c906d103be320854b0b7d01ae035867f0d0203ba035cf4f00d504362df802f03163ee2035c5c5068201ac2df410b8de61bb414c86331d1103862b78ff280d717141038023045a039c2d3854d0a8a065403586ef0d0e05ec69386610d3a1e6c06f80e1059101ae2e281950a96153429c820701ce008c2d38e8905b60a7414c86f301fe0154035861481ff0a6416d8ebd1cba05d40bd849d0c96037a035c06b0216044445281770c9a127412180df130603fc325410b82ea124c24e837d01be192c07f860904861cb207fc9390626245207acd510006356a077c1bf186d039e10585c4819f148c058c0b10e2626043818984816325b44b4870112cd029e2f99274803300641834099857e0a4a04ac1ff06a5024e1f08646812308fc480406d937a444c249806c811b0bbc1ba89bd00d6046408d816100db4d4c38e8707127d01ae0d8813b114901a67d7815c80cf024c6954023882a01ac2a6883d00da169c0cb840d06b201a4011806b00ce1c9c307854d08f20d4416885731d163a6470e85e280d710540cb840d0046183c2d3835900d21b0c03684790e6e0234150802f0e4e1afc04882d11d3210442e185e31a9605f474d8649019a3a3c035819303120d6c7264091832e1034011860f0b4e0d64034853d00d9023601185a7032e10341ac806900da11e435a860f0306026404685a706b2302c04a408d832e10342d3835900d2008c30786c500ce01b423c809080db008c29680a70046183c971808d0b4e065c206835901621d0c37581cf1c4e008c30792e3014e169c0cb840d06b2023405887430dd649cc036802f0b8605f47d78174816310542088197081a169c1ac80230c1e01a4362806d014e0234398802f0d8602c46a58d49019e170c07380f5263603d435080ef08760bec05d40ef81ba351a073c17d0cfe00bc07d817502ee3ebc46340cf830e170a058c40d032e029c47881d6814f169c0cb840d06b201a4011860f00ce02340528075056601b435a810b1fa600147de87430bbe4a7a052ce8b0ae61c8c16c8ec51c3a06bc2f1408d811a008c307806d06a1023620a8411032e1034011806d0b4e0d6403486c5011a00bc33f82f3003a407c17780f500f20f3c24b80b9023a065c20685a706b201a401186c301e60612049c1231a11023620680230c1e01b415982d50ade0882036c40d00da1a5c0c780230c1e169c0cb835900d216f403386b50d8a302c695809301320254375808d0bc502662a682b30295024e35a8697031e183c2de87230bc606bc7628095011b0d7c187406d881a008c30785a7032e0d6403480670d6a1b14605914700da0234048c5bd01aa162a046c0250b7a125c246868d08723fdc010836c80db065c20685a706b201a4011860f0d8a01b401285bd0d7e02342bf82a7014d02360cb840d0b4e0d6403480230c1e019c36286b51816451c03685bd011a02441538e6901aa2ab45058575155502462de85a706b202943e48180811b169c0cb840d06b201a4011854d0c1e019c36280250b7a1a3404982a71cd2035433b406d881a008c30785a7032e0d6403485bd0a9a019c1fc82b3011a1c2468d406780460e54011860f040e170c10380230c1e4524011860f081a019c34b92d7031e40641fc82b30b4e065c1ac8069040e1b1404c4067832e103480c82b307f2081c2d3835900d2008c35a86c50c1e099c13b8227044634ac05891470f9239a417e82cf05de0ac423e84531fed008e20a80231fc2) (ReplayFast.packedGroup 6 0xc47dc81c1081a35842cc84cb042e003412690610f3e13ac3f240a580be02940b086050006354401b902f1ac612c41f38c9707c622244ca416b83fe083455a415790e63e4a052c16100be02940b591bf1c6a11640ab831b079e14e416b86050006107c3f987f91d621dfc3d18c8b19ea34ac68481c7040612ec08f8f0304a60c042da417b8ad2426a0b5c52d0006352430285050962451444591d2814b00dc81783e70c0a252429689670a0a0f8c64740778a4e04dc1c7817b1ff2440a02fcd570bfe017a036c4b10b3618b400687ae80bf01dc02f80a500da34b46ad8d47191a0b5c67b8027040600dc22c83b70a721ffc35085b5057620a2052d1ef00bd01b60ab8d5a80bf01dc02f8c8d07ce07fc0e388f91292237c0c589710ada160c4bc898103663b1202fc16100ee017c0b58d471a5a354c35681c70406303c6ad817d1ab223e44c188df1dea062c0528e9b00d905f68d48ea724a905ae03b8c8c80bf0a346468d530962071c6a38cf708ae009c01e839b02d6017a03bc5ff00ed05ee29386c70c31033e0a782e9019d01de0ff803102f63ee403b8ed507720fd402c83a1031e062c5418aad07ca10343f1853310a24bfc8978485157d05ee0b08e971e8633846a38179808605e203bcec707ea00c474b8f4302c207fc07d88f9031601dc01c81799aa618b4670416b9f261d6a00cc021003105866908d5502f205ac0b08dfb02f633320b0c16102d735946aa860502d605e66b2817902c305846aa41799aaa3594018860502fa05947dc81c10ce6166c109824d02f245b20bece9719c905ee0a980290a1a36320bcc00b03e61e7a0b0cd3f109a05820b5c0031a9632440b3c3e7239105960018d4a82c334fc0a98ce48273148409c415d845a2ba20abc6c71151052e82381178ed60d3a05dc14b00b7057401186f702ae016c08b86df01761bdc33d41178046045c6ac415d9fc201d20abd06b00e9052e002807481771bdc05d4121a5621a1a08bc0750c0e14240028966821735840908d12820700a41ef920481a70f745bf40bb974e4ac4743810b0da501d603a8d5500ea02ec001840f1a9501d60a5815d0206045c2fb80750dbe1bdc01181cb01a5052e0b083990206045c03a8d0b0976052a069cd2d06e608d410a80d3233a055a0b0c0751a75057608b80750206354c69d84b10732052a0abcb67052208d410a92b915e5052e2fb86d8822f01d468e814b022e01d408186df01761bdc0118fc1246634b42078160829701d468e814b022e01d408186df01761bdc0118fc102ae0e640ae8d2d02c30fe41d78b951fa24ac4743844e82bb275c6a9820f0b4212c435741579f8237849dc8cb48297103c05d41178bde040a03ac1030dee008c28485f5022e052c03a919d0a4605720a5c14b022e040c28480bb0dee008c03a810d081e055c2848003139a18dc65e415d842a2ba20abc40f0006445c3f8847f1a91052e05d8123881e046e0018d3880eb01d40814117822e040c2fa86df01761bdc011811b190a04344c2411b9f82081c64483dd091e0b4c5ca4117822e040c2fa86f70046046c68c802907be4c243f987cd22660ea421d85390246347c99c8e870b7d048e2fa93090fe6203468b9141263a33bc89681cc8237081c05d8059020617d436f86f70046046c01483df26121fcc3e683a90a72170474382a31729046e9dc8119881e34e208bc103004617d436f86f70416123c4c2410d8de646740ab89608207037c05d802301eb000c077c40f1a9d039e1e790ae81bf008c6ac40d395e64ac456940bb81761bdc607802481771bdc059c5a7179a0092048c7a32535023631b914480eb17d48d0406d930225e42b58970804b009401780231eae105a035d37f0c3601ac38d870b177d01ae30d937f16ce1c0c5b1405b8486048a012c02500d6016c367806d026a148c7ff80f105121942036c06b00b61b3c0128023045a3a1c03685bd00ea349c6ad8d370c1603bc04881871d161f244de407580463a1c07a86cf0b023a343bc8e6d06ea0a7414c82db0a46078c13a406d8d9e01b46938693047623e44738e53048223b2036c6c90d9e01b438b85811d0a394c0cd406d8d9e034c07a85811d1a39b411b830f1a2d016e012806b00b601d410585bd004608b474380b301de16043318e8d0ef239b436a809101fa1a6c0368d1680eb016c0128023045a01ac74380b3011a11e403a83bf01cd01d60118e87011a4b2c23c80b102d205ac06f81030a96151435d828b032207bc05d8075086a193a06fc243023502362c08e8d0ef239b411b829901be345c3e4830e80b70094011806b00b6082c2de822d1d0e02cc04680ef88f2039e7298350811b16043318e8d0daa024434d808d1a2d016e8398025004601ac7e2805a816708b469380b31ab5016e1168e8701de016c23c8e852596039c058824302d205940b581bd1302245445888c51136030c14140ef845a356c09189050af6356202dc22d00b6039e0598d2680b708b4743858104863a343bc890511be08dc07e82b511361d54902805b0ac1033e094811680c71ccc6aa4025840e170c035802500c63f8406786b9040e008c077847901ce198461b810d06ce14cc1b1410da28e15141fc85231d263fa423d8167095103be035806301a61b3c0678d37040e03bc0c7830e81df081c13740cf80d603bc23c80630046))) (q (q (ReplayFast.packedGroup 6 0x55e01a81cd02ae000c0f14157806a07340ab81f7800607ce2058d4c82af073435684c1006a102c00181571a71078e2058d2a83af181420f87f30f9a14fc3fe83a50d42075a0e6cd1d006a073447884130816077e6708d47004635641f6903e83b70c642d941d788764b220e6cd1d006a104c6ad81cd045a146c07d84e500b2075c17c838f1aae33846ac85ed042e2ba456989910a1e0afc41090b31cea38820ebc1cd006a104c116820d1aae157c6ac41cd882200d20aec2e11e4d0446282846481e712dc2588db681a7141425883d1217d02ce0018d4e806b006447880d3006a0fbc00c80f3215e02ca079c3ef215e31c401240d38a5a00d41f78019004603cc0698d191a4227e41ee8b7f0a0a347c36184ff08623f648fd8f951a2e33bc29c906d1a063364015843b0286022c08f84610759034e07983ef0a5a008c06986c309fe10c47ec91fb1f2a41b421d81111a8634fc6798cdd078a476468341118a720f741d287cf0fea442a069c0f30a5a008c20780d31a7a350c69f8cdd0c160572069c3ef022217e47ac80d31aba218467d40d38bf20fbc1ee80d30a0a0734671415d8a0a05720e6c21715b904466b38d610a0a034a079cd1d0a5a008c6aa8d3b1ab20e642f980f3071e1b1427f87411aa61b7425885a1244208aa079cd590a5a0fbc69680b70d8610c48fd8f9519ee342c670808b023e475a05bc40f1aa634b46ac85f319c2085c0178fb9038207f423f93a8806b00d408880b6806b02dc08d8019016e00d4362852d071e008c3a08fd109fe278c0eb8129247e000c67a8d491a964b0c6844035823600d40118fd90a7214b436191fb259e0e6491f80f30006352c67a8d2b1ef23422079ccff1a6a359c689802b0976047c1d487cb1c4a3bf201ac1af247e00d40018d4b19ea34ac3e28d4881b733fc69a8d670f8a358201ad23f073214b401180fb00b2026c0018d4b181635246a78c09180a141425880350c16019c4cf90790f12036c2ce859f088610f43b940b78032356c05b84ff1a7634746968023247e073205bc0b701e6076c1c78d3b247e354c68581d919ed076e69d8d2d247e354c68580ad19ed03ce296802301e60e3c09486c50e823f440ebc20b067d03ce69d802301e6039c68e8d2d004607366ac8d470be626b20e5c3d3207906fe91f8d591a8e33846a9903d19ed02de609802d0a5a03ec01180b7037e3c6c0248ecd03964ad40ba41cb870a057c780808681971dac87940b7805a14b407d865502de05dc61e83851e723e2c939802d019625dc05b41bf9a7603ce670923f1a3a356481f8d46806b4c640794019803200d469141bd840207da0dbc3d707ba36fa0d9c4f51ebd05867af87ca80db17f48e4403582c201b401a80191a4e01dc68f852d0a0a17f44b341af8006346a0d3c0f1026605da02fc13d25a100d600c816100be00d468e8d1902b3000c8f78d1a81cb1a0c1e640359a3a109c68b800317e6347c68d8d1909621ab428285fd084226bc3f9811d039a04944068cef099e00d421d8f7501ca4862049c3db2175017e02f801902c201b40a98cd90bfa0f7489b841f00021fc40498e2902b1024e0018d1b17e64a242148cee80db006468e405f8032058468e85fd0732347c2cd89ba8033017c00c8d41003201b402f809300ee3512049c01900be069c00c8092835b04ac0a6923712c23f9c8fd41a7a3a21814773414b8976050c0a54019834e26fc00c81a7035a06ba0d8c0290cf106be7f68c92835b00640d38f4f031d069e4b180188343000c66f419f828619120cbc0011fc5064e9448cf4803300646ab418ba47e3cc200cc01902a6064c2ff853f1c8e084c04ac323104a002c82240199ab600640a98ce0803300642ff802f012905ae0e78527025645449398ecf029e3a5200cc15319c217fc02f806d005e149c0b0801902d6440c363838f04f20fb45bf401981f60164260851110361dd400c8d4707da33dc29f802b07521f2c71487d7049e413200cc527013647d4967845d01b60064254899b0e4613b44d2415d842e0572036c06d1abe065c03681610a0a062a069c60b01a5066e0148213038e0f842c6419780da355a0cac6d71305033625780cd0959064e82b8c9a83230e6408bc1171f09055e2ff8156830f12c4941415793063bd415b928e819b10cc066406d832201b402f811b0322058403681530732000c6a48505030d02660bc8ce08127017c69d406d80da054c04981910132338c0178605012b3ee40e0853f01290266049806d032205840ff8605228a1fe43a687a30fe63ac4017805907de03ec7dc81c104a6181429f83dd0ffa4a4c4cc80990b2d01b60c8860502c2017c69e91450fe2103c0368cdc81270644302816102ae054c0498c8f19c60f7c39d40938a0a259c2968093192d055e0c8816100be34f430291450fe612c40ab41838306228a0c8c05f02c234ec2ff81898a7e0e646a984b1209d02969398fb880bf0624052805f031f000c6a64189a3de062402f80a50317182c6b6852d12cd062602f80a502c214146af4187800618142cd93b71376360a0c2c0071375060e42284f7208d06063f980071f2505f600184de814b058402f80a502fa3a5c7a180031a920f2466f417d82fa103c1d08181276e27da0c0d0d70c0a103c25887f320ba3e4c675852d111505f6302850503fe103c1d089f71e86) (ReplayFast.packedGroup 6 0x10461940f99e36073c02484632575010637b85e50a0a426c3f987f90fe21f343a687d70aae4034022899d052e165201fc0f91a7a00d402f80f919ba055c6a18071042e000c69c8bfd1802179407d852d08160fbc69f8505228a12c445e87f90fe2341c3d18e291eb238f48238cf3001a010401f813d028e1ebc25c92d10b3a34a409284b5135e10ec223843f095e20fc39c82ef0e920c748b9415780be03e466e80231a82000c69c840b079234fa07cc15701f2017c67c803519c603ec0b18d61042e000c6a4840b1aba00ac1f78c1518320e642f280710a5a0f7488591f9147a1fc429d85410876110471484b9095e411c3df87290e5e08b44328ae315ae128c570416380464a246af415781f2017c0ab8023006a1794038816302d2218466a416990c233fc10b83dd08160fbc2968cfb045a141456b4163800633d491f901c82bf142c17f415781f2017c01a815703da339a0abc5e510c2213467e40f981f200d44f1807081f303e402f8f590283000c0118cdf1a56353c411910a81f300b402f8f57027200b47ab80f88273000c6a4410d896e343a07cc05f000634ac0018ee1000620046a640b78aae0f4c46b40a59f0e0d5202fc03500be1bdc038c6290046189a02fcd3b00e2008c07d8035034a017c0248d5b1826018e01784631ce6073c03140918c6218fc23485cc80c73b2481c896080bf0e64038802301f6356c6a98ce11ab214b410b81df0816355405b84b111764054670806300be020a038c0350c4a10447a780350bca355c6a38d531aaa34ec1cd84b124d900d601a80711fae024201ac09100e200d42058074812301c44788091035e01c401a8075012237046e480710826008c6ea857b1af2010c9cb8080812301c44788071004600d403a80a50122104c0018cdf0006183490886f7016634e41cc80f91812301469581411a1103e628b812b02a24b4c0b98f1505da0bc2048c03500e201d42098ce1006a01c403a80a5242234b41b980df0bee351c42980910ed102960388023006a01d420980a50c1a000c1168905042608546c240a580e200d403a841319c201c401a80750826008c05281bf1a750296038803500ea008c8408d531a8e35646858853096e216a038c0711f6a03e4052818e81f3355c052c0711e860294038803101f23d5c0d740f99a3a029607c803500e200c47ab80a50d4a05f2052c071278e03e401a86030dee260c74680311eae180c4c181ff00060fd474b80fb0c0602942818163084241746c140f9806a01c401886f701f63a5c1fa8f57278e043474681ff014a146c07c410d806a180c9778d5281f333846a381791aa9029637b84af08be1b4434c8563227a01aa03cc73f07fe459420d407180f201c4052802f00063d5c6e740a580e2346403c80710143000c94484f31a3501c6017807100f2000c7ab8d4c80e3028403c8035005e03ec30686f7014a33744fe8049082610547ca80711a86392c0868d390aae4822052c0031a72102c1858d3e81433d3c9b78079247e000c39d8cde80f3347403c85cb19c101e66ab80a1081600d430180791a7635541cc80f9014a342c25d840d1ab2085c2cc86ae814b04dc6098c0f1d7e454401780a481f3355469d83990c06354c35284b1077501e607c80350c06028420586f71a5a0dcc10186a71a7633dc6aa813900f2342c0458143023e3bb43c2882b250d01e629183ef01f600d437b812b0ca23c8403c41398dae19341088b6513de05a45d240f99eb202866ab81ff02ae04e407c8d47006a34ec0af851b01421a8475d40a1826e33dc30180fb014205c409e904d13661d8a0afc6031aa61a940ff8d53073233dc28d80fb02be342c25b83ba82bf054409480a102e103e60ab80350c0604e428d80fb0dee34b41b982030d4e06546078c131a7633dc1cc802b0312062c685811f00f2073407c815f270a260c8d284111ab2085c92589fb020a2b320e6c9d505a219420c5c51b01f60544095816e83130f3c0c44157827203ec0ab8a7d0272420401a86031a1634ec6a984b707321a941dd4157a10200d43018d2d0d4e49dc01a86f70496055a09cc1391aad02860c583311d0a26344e180a11505062e4d18ac113de02841958b1e831314fc9484139827234ec67b802b031504e609c80350dee354c01680fb156504e601a8d570c0604e20abc8b1130604cc36b41398982355c69d81891aa902b60018dbf1b9636bc6c880ad03b20e3c68b4035839a00d40f181cd000604e40ab8034827300d40e681390b4e2f340fb83f500620ecc2a183b10a3a03ec2c98fbd0dce1ad439e87410d1a0e1479c8fde83ef00d420581cd0272008c0018d4f0bf234e40fb8cf5247e28f421d8445212235220fbc1cd006a04e420990810006342469c83990046353c2fc8cdf180a302445d81411a5504e610681cd006a07dc0e68139006a000c3028413081605f46028cdf0822353c2cc8217045a07fc9db887b059a130c2644139839a00d40fb80350816073409c800319ea4a2469c41398272083601a81cd03e7000c0abc40b1a3504e60ab828d039a04e40f18034827307340ab803503e6000c20581391a9107ce01a81cd000607cc01a81cd000642042058d091a72104425b8399247e49246a74157839a00d40ab81e38006102c6a841579e82055c01a851d039a139430580ed0136016444d824912cd)) (q (ReplayFast.packedGroup 6 0x102c6904007800e011c02cc003191501462f8857707ae41c2023c007081e011c2068c94809317f4649404798fe17c4023840b1921011e8a287f11c52087c8c18fe4800f012402c8047081e001a023c047000e0f9c2f585990b4e01041f1805119d614b4032840b19c901962828887269101462e484190dee142c84986230fe222245bf8fe50a363392008c5f10021011e00383e70be23fcc008cce722d6387a003c099010e001c008841307b20e6c2f58599269234c48d48ea70ce9004669583e30022104c6a540118bd61ba484d40078132109c04385eb0b32001c20983d907364d24611825500a20432003c4270132021c2f5859907c6302c20980511a9603cc282909b20f21fcc4068eb100ca1dfc023839d00220e7c0038d090a0a3024602838b05f21304102828d19ea0ab47d98f6909a64f1416f82e50d42354419d883f0a5a09f43e18885069602a2028c38b029a05b402880eb044a00748f04087810e028420983d900f2057c30e906a81430f6403c85051739021e6a683e30826021c69585f11a96426c3f9880d0fe212c428284191fca3e940508d090c3a35440e284f9023a3b4467a4087882608241c585f11a96426c3f887ed0ff220dc25885051812301420c85a11fca0e74050861d1aa2449c36f8f470ab213ec27e820f043a031c23a813d010e099440480170f661524344868f000a2232050cd4b0176222c2968d508133000c0208cde80b3016420a80f480df1ab403740598092028402c80031a9e02642058d668133028c00180991a9d028e0018d4f273a35aa02cc41100b210640118003015902661f385fd07c6026202cc00307c617f420f87f100b2185c296840d1a961414258888b1ebd01661f185fd083e1fc471487f3101a000c2068d4b1aa23eb49e287bb0b3634240c28059202e028c67a40ad881a3532050cce90006103466f4099883e12c43f9886f1f2501660018c0b025a01646954079a35241bc918406f87c617f403c405380a60152024c049191234a40918cdd00de01fe0208d4280df10640118d4100b30f8c37a40498092000c20c8c891a7204cc162840f1a0e337425b803b00b2008c6a1821f2146121a02cc3e31a8202fc2fe81c1083e06048aa4049991201246a1812300823372024c0031a7233cc2078cdd009204040018d39081e337401d8419004635041c5802717fa30041f183470bfa107c8aa9017041e086410d87f30fe207040e480d9101a38a4982829500fe185c3c58d4502921eec05193c4809310640118d410b3633cc0138bfd18021304683806f096e0f8c1a385fd083e455480b82190fe61fc40e48eb11f263dac7b68477008e0e7c1ce82e50c5d010670f87fb090d00d61018d568063003c1fa8ff3006200d4208862480633d3c0188023001e3a5c20b4031806206bc0078e97006205f40018d4b19be0f246a6403180623d3c6a34031806210540078f4304fe347401180991aad00c601a86250062003c2a6820b027d00fe08f855109760572018c00f00623d5c01a8071001e06941fa80fb0a5a164c7a18031273e4c0c7a0804d00963b3c7758177027605440a7868b0199003e007803f0142016406f804101f6012406d8023001e00d403881b72286278c0b680ac81bf02840078049036e00d403880590826345c1cc80db0046069407d852d1a42349406f8d1f0d8606b49678d031ef233ba06fc4131a422fcc25885050aaa03e467740db801e01649b7803e81433e5402cc00f1a3200d4038800f0092016406d84ff0a4e1b0c8fd8d0307ba33642f28d1701be33bc08f8003083e346c3f8840b0141037e29386c323f6340c66c85e5026a4b2428a843b033e348206dc049001e0f7468f80350bca000c20f8d1b0fe61f347ea84f28143213c69040598092003c0508d228093003c68e403f9b82000c7a78dbe801f00fc001800f1e9e34e201fcd3b001f016401f800f009200bc0738e73039e00d42f281a51f2a0124231815300e2149c36192cf01f6000c6058cf51d9228f40ba843b01fd016601f800f02a6008c6ac8f951a8e00d42f28071247e13fc2ab88d11a59003e01f803500e213fc01f803500e2149c37b800f005e179406d840d0c4a08b436191fb00b233a466d8cd707ba15443ca87cf1dfe136c09a843b21de335202cc21300b203ec1f78fb903820f748858ae1131e1fe43f887a31c5209341288083062e398a06dc00f006a036c0a0862481b700fc91f803500e2003c01185270006063c6ef81d70325003e01f8035034a1794038800f09fe34b2007c52719c2084c06d80df1aae1b0c8fd800f1a15002625d81430011003e007827081bf07f4609802f1c8e166c412879103ea3ee4170816b1a15036e67082131a8e0fb47748d571342037a031c7630876280202fcf47241e4c22020c035026e11cc038403f807e3e54020811b00bd010601a8071007e054c01180410092069407d8c1b00c5010601f8f95247e00d4038803f0826054c011805f009206942f280fb0a5a010401784631ce6392c0e780db01c63f543e987cf106e1fd484d80a71a95038e37b8413034a17945f38cf519f63b242ab85050962426c4b0817502de27fc3fc87f1041e1cd408e88370fae175c5d0878901c6403206dcd4f1866359c06d8cff1d92034c968810a808314b407d8413034a016404d8f1b0382392c07c8c0b1846) (ReplayFast.packedGroup 6 0x324c100859b226a037c06440e3992212ec1cc8419004632542f885a120f2142418a8c9681bf04d49678fff01e21dbc350827d13d20dac64b83210c021ef2066c01100ed0326641811f190102a6100859b005620ba03cc0790022001c64780a380ee324428284b107ba4af464940798022001c1ee8078813341f44f492e304d603240b9407980ee01e4647407f8c7a324203ccc910832008c31e8c9480ef000c2058c8a808312dc02040658b36207200acc850023001c0088079002201dc00a80070132106401183a100fe028c29386c323f634846778cd900ca340a051c41900460e849e1807e81330044001840f1a3501fe03f8d2680cb00a41ef8fad0116050c3b187ab2652441a00ac011000e0f7c20c80151a4e01dc1228d1f1a4202640a985ad00ca336406e93a3088a028a04cc0111a4e001c1d08419004601fe313807480ef00440f94015800e004403f80150832008c1ef8d1f1a4a18f46904015882600440038099071e14b40d38cd907be00540948076813307cc66c8d1707be347c6908505096202649d185551a06028e09e875680ff00440038079a54a348a03bcd1f1a060764677401582e603340bb4011802201fc00380150832008c20780b30832008c20983990742103c1ef83f900ee028c2188523015201e48b88eb680f3036401e8079235614243ec8d1509764eba06cc4191aa2161c68485a1031902a620c8023014600a41ef83991ad233ec6a58c2301be08e42d0803d00f2155c1e38703040e1f743ef8f631a1e1d3404585910e9e077455740778832008c30e86c30a4e0e5403b87450e823f4406c82ef0151037e6a585a10be2227a06cc527026a4b2424d93368153000c9b68d2a802b004403f8007002a103c0c7840f015203642918415073230cc2cd8e45078e1f2c9168d1281b3148c06c83c725f6302a06cc59925f60e649538d088153352c97d84151acd01061cc8ffd23ed00562098011802a01fc003801119ca2f7c5ed802907be0e6420c92a519ce008c67480a90a460c5467592230dbe14243f987f100f21f343f683a7075210b421d853b19aa421c66b84bb097213ec27e82e3100619f2008c01500fe001c01483df0832004401180411ace1c4418a85231a26028c96d90868023001c01480df000e00a4008840d226e35aa008d2a50021005600a80030816337a00ac0150832000c020840b1a9e008c0c7407f80fe105420c807f0046001c01483df01c603649528ce71aca1c4428291cd1a22448c3f980d70f9a0e9c7ea843b25c233f2071c41900fe008c00380290816037e89b818e81b3106403f8023000e00a489b8d5e818712c412a40b588fe352a03fc07f000603bc03f8007016a000c1ef83990826103c95b8d4a816b000c2078d48815f4e24119407f80fe00540038d611ad6081c0148ce90076000c6a78c2d07be02bc2f284710c0e02046b7820f072a099c0e090e70eba1fd420591cd1acd02be01d8c3107be107c0d880af0fe611c416181c30f9a3d7404080b501861dea03fc00701b2000c03f8cde81b3001c06c83df0732102c02092b719c9036e09e8f8281b301fc67140cd827a035c883407f8076087c3344015a54a001e00a8d19002a056400a80071a3d005600a8c89002a01fc02c40c787ae4e3205fc5a1260d01fe00a800723de323a005c21f0bd616648e390a50fe61fc400587931c5243640fc81050105005600a8415000e005403f80031a72337420c80231a82300c69e852307c617f420f87f11c523d7409e840b1a7e3eb46838429025633cc0138f37202d01fe20a80bf0832008c0c7807f018e06848df84590006352c6848fad1c521fc40668cf501161eac08f8d2b220635441f19222819b3b2c1e791da818f116420c8023031e144c81386a1026e000c695859b04020f8c2fe9187083d02fe8f7807e817733c49558d0080ff103409c4015800e005403f8d3d1a8602ec6a084131a7e103c69c93b9062a351205dcc03082634fc29183c71a0e12ec9a2811880ff0054023c07f19b900560038047017602fc7f080b3017e0b5c20991bf1c6a0f3c0638d4d19fa359468885a12352155c2f8839b007a009c25d808b0fb21f7c7b18edf002a04740ee81e90f0d031e2918459083216642f580c70b321ed48d440c788b238d48df852308260b5c6a58cf51a12423c25d8edf104a047409b8e251dfa418a05fcd491ac2091c05f841320d6357430e93b91ac502fe1ec8d5f00f2166444f84131aba13a412a40bb881e011e02381a1000601046a740478816001c0238139017606840018d4f1a9616642f58459237e148c6848fad0ec63ac484740bb8272000c7f08d4c808f001c02391ef07ce338c6b08d5d007616642f580bb1ac61b7c94b40bb8bd6166437b83950a5a0f8c01d8c151832107c85287f11c523d747d681451a1a4e9467c802722aa396c441885d169102b634280e4815317c467440a38be231e2023d39d23de357a003c007190a001c0d78047000e3462023c40f008d02861c786b7067d02664248fac810f22547438892808f001c023406589ca33646818d231f5a021c0d1404780ca011c258850509ca10640118cd91a4600ec04391450fe61fc471480811eba05142cd8f93030a21c44398bf117da1064038849f07c61bdc4368e5b22a9021e20c85e50c020062032d39d0832265c3128166808f)))) (q (q (q (ReplayFast.packedGroup 6 0x14fc007806503de210c054843b014a0e92054c0410832210c00091f323be047405489ab02f502a693d8d0c801f14fc00080fb1ea2013400f8f2d079e00bc7ab8041083200ac00783a910861f3c0f88205071645d43fa841b2136140c60d85ab1e2d019629f806519f102963e9882b00f5002e051800123da1064037936f0016008479683cf0a7e029437b93090fe63ac43e692630175029600091ed083201bc020802f1eae210c0548041000200bc7ab841923da210c037936f001600841cc8d0113ce0474095927b19d9028e0058001005e3d5c0b2406589620192037c419000201bc04ac235006101be00080411a3200bc0ea80031f7234e2005c4190002002c018400f8a7e00ac2cd82011e5d002e0018001046a0c44007806f02aa102c1e7800b1a91023628d800101f608d4188804101223cfc78b939102ed01fe07693891f1501be205806e80f308140ea8fc105360a641c3936a80ef0b747c5400f88161044007406f8082046a036c2a92325003e00080410832003c0ea802f046a0c4428b84131ce60134036862300de0f7407d80af04da3cfc5f08c0b271a30ca037c0411a7233740638d4280db00040208419001e47b437b800100821064007802f03aa39cc00e90cb0356104c421806d00de02a467f406f80821064000800f082607540d5802f1ce6007486586f700da0f7429f8395009a3e040ad823304ca07ec81a9101005633d2036c0410832210c2fe8d3918022ff466e8d4319e6341c1eb88d70aba087c04585990736047c100913505c2212c25e84bf03ea20943ca87970f264b7496f87db0d8220c432c90c9020e029479a40679f8200c202cc41900620002023c21f0ba901060008419002309cc0184007870e0dfa000c00100823224003804100b1001e02080110002001c302840f18fe019c647804704c501a6312801880cf102c020840f192231fc00080070792004202ace290305011e29c8213012a38ca020c0010006010469c80410002001c008840f03763372020c001000e011c0208003002206ec66f404787c6000400380110c0a107c3f98eb1008e49c47a440478002001c1f180110c0a000c02084131a96107c3fa875d1a92141425881ff008e33d47838edd001a2652023cd49051a4e94695806700dd01060008007046a00442d3841907ce01b42068624802b0b843c34011800600540088c8a802b000c00a80111a9900560208fe10029010620c8023002202cc0088041002a3fcc1e78fd3087615340008007000617e49a58d491a9633d406e81110d42462c69540418832008c00180111a9e00547f983cf0002001c00180110bf24d2c67a81c7004e45542098cde802b0044000811a802300540088c92802b00449ce8001191100460008007081e0044673860b22d6207a008d39d00023504000840f0832008c023400b8bfa107c3f987cd0732257a000c00107ba002c39d8014800300440008c92802b00040088419001608d40a98c7e802300a4008850d002900960958d088043148c09a876f08ba03c401980b902de2164010835b00d10056008801500520f7c79840158002004420c8235137d00060018001002a322a000c4190046005464a83dd002a009402092111922002c2fc91150fe238a42078c7f042e1e6480780011906112c85c404187ba002c00a840f18fe20cc6434025801617e400a8c8f004a0234648402587ba00541cc8c8f001644543f987cd1faa32048408920802b00440128041000600a41ef841900460e646a785f9217210ec00a91e522064844024c0d91a9500561ef84190046000c6a791150ff220dc3d185f9020608d406a80148083004400180251a920f7c20c80231a9e00a42fc90b9088a33d488a87f3020614e43f88041077e34aa020c0b519ea1e4c84085511a1100962078049004a1304008823500520f7c20c80230b4e0e642fc91152476040c85c87f30ff2197c41b840f00820be4367822d17b62f7c10a85a10456490c3f289090a6210bc34a86b28083103c1ef8011222a1fe441b87a30bf2040c91d823506860052012c011081e010420780112476338c1ef8011005217e485c8445087644543f9923b004a103c1cc8cd5243e247c66b4025881e009402a801124760cb202ac0110832008c0fe8d34804b103c012804980220106014841900461434674402580220f7c2fc911502061fe43d18837002b085492892428017002c00880588017009400a8011000e109c00580410832008c0518c8f00ee01e2020c3dd008204a45e58c951926471c2f582050fe61f348a880cf00aa074c3aa8c8101d248147ea843b0a724bd4647404187ba082402086cf13d6484402487f30f9a4cbc03bc22f0ea901066478c9500ee01fa005c007002200540128041081a0f7420780c9190631fc64a800b1925032609b86cf2422082477f83dd190601243f987f10f9a38a49978c7f032e3242024d1f7083a333c2848cd2808300440038041191e0f7420c80230732320c64984b71f261fcc024841e808300440038c83191e010464a4079a26e324a02fd0311e69009600a8011000e109c03c80cd019200946438c930402166c1178755105d00961ee8eb702563bfc20c8023004a17946488c7f192a325c2d0821f00bd032600880c9190d037e10f900e8193033403c80150022001c1ee8c83192212ec170839901c6) (ReplayFast.packedGroup 6 0x115475180bb023a154c14286bc813f01e405280911c46016202ec41100b9024e29689e91c2e03aa02ec103004602ac085805d00860244316804c80bb042c015809109624e9403c80b5046a0e6c13980a9004e027c37b852d072a185c08983cf1f26010c3ad87630fb2439c02e8f5d01264344062814709de06a42ba8b528227042c048809f0962185c296802b274a01e413980a9004e0e6c7c987631eba1f643ad83db1c76024c86881c109de044a04fc02b274a01e413980a9004e12c41cd80a30d4a027c2fd811b8b36422204fc0a30d4a141c25880430736166c7c98f5f0fde420c3b1880b1c5a4f140ee809f0e9d042e01591bf013104263b5810c81ff3d64054408d80460232079c0bd0061036e084810a805b32443168c848057101c208802d0062008c015807d0122013405580a90076008407f402d80a20e6401580db005a02a401d80a5004602ac4ba8090805b024405284bb004600b47ab805901e6010c3b18fe282330e644ba40db8122012c0158119015208bc04c802301560b1405d86ad073212c40938023015603c40198f750876166c7c990830ec6141c7ae80db0145046609380f10ace0fec92791f28223083c1c6410f9c8a02aa086c3991ef503ee68d91cb1a99039e8d680fa8057039c203802b00a103de07b8d188057101c05584110055042e8e58d20821312c41cc810782c23912015c4070056040e20680588057101c0158399012239143e587d7236638a40d98f5c81f7209407d402b880e02a401580bd00a100ae05e80310056040c05580790132166c0848059238a1f2c91f8fd4805702ac03c81030056016491f853f07521f4c41581d5020e179403d91ed0175041e2cd81070213104404841078a7e0ea43e587d721a2154c02183c107321ebc71484f509ce43cc10785e304d209b40fd8f2f0bf615d42b880a30a421cac52a41038806040c082c0310151040e2019301015104062f28603003103d62ff803b01e903fe316809881f71a942fd85ae81f30e6482c40f799124ecc69f40f5838e07fc8b740f398ea02aa003c205000d005e134801704dd03be6a587bb1aa103b62588d3e80ab204c02a40e9a71a34e2041c76b0105000e1e9800280b7139402d40e7880e008a072c6110045005e00b81b881c706f405d40dd9d0e136a037c52f0c4201ba06cc8111fb5035601483e1058d034e81892c4806b179c6494001800200d2067c0010c9903360008dba819300042c740c7800209ea05dc0011a5902e60008c0e816b000460640b380023562057c001182102ae0008d568153000464640a58002342a051c0011ab5026e0008dc0813300046a940958002382a048c0011aa902360008dee80ff00046f64079800233da03bc0011be101960008e1080c700046dc40598002351a028c0011a7501360008d1c80970004609404980023382020c53f008101160218fee808339143e9882b0a4a4be201cc4bb02863e7c000808b0212043c08f82df242a34b200ec001023a04ac685808b02863e7c755400b8bde235a001c53f267d000620c8001012a1064000806700163364005800100064c0466f400b8832000404a80390832002c0118d25008200e420c800b0046350c1ee8207000207546198c31185a00bc2d38bcd00fe3e3c7ab80fb00c639cc6b78d4f1ac2007400f804d00963cfc28586070332487467f88e50512019403b8d350a360d140228d66807301640058001005e169c5e681d5040e4c047398f2d00fe03ec00f83cf033217c401c809b073201e4144808d1e7e3e2c032826501460d942818f7d00a20122046cc0b013230da032c00b0b4e2f340008f3f00ca099203cc00b00024c0410381d500fe3cb41e780410832008c0178e730072026c26080fb0b4e2f34052850302be02440468f3f00f2028c7c540a58be248740288cf48137010469c8d450133142c0284039801600040ea802f260239cc79683cf0072169c5e6809b00c6306c10f8d491e7e01448b485030131018e005800103aa081c0178e731e1e152c29c801f03323cb41e780390a4606ac8f68e7b0bc2099478b85b7041e04f426d80630109026e00580011e5a0f3c01c85a7179a010410f8c031a7a34e479f852322d2026678b87df027a12aa03fc61d20f901be1ca809880cb000400585a7179a00b403f400b80b201bc102800103aa00bc032800b179a30ac0f8838b11ca33f4015930123da35347398d5f0156007400f804b1a2247848ba81b480df002c699800100b20754017841900ca4dbc5e68c25185230ac673930101f63cb41ee8d4d1ce60074026804b1e7e01bc6af809b19fa01dc1a280a31aca14140288d6b1e76185c6b685e5008b1aa4282839921364d243f987f90fe2168c2d287cd102a1f5c02290c921a211b4237855b107e1d2434483710e41028e28d90c280ef00bc15880f70512125c03b409b8016357c699806501360494069808d1ac901be000800b179a30ac20c81d5005e4c047398f3f1a9a01941ee80fb26de339c6998523035605dc0ba8cfd023a04ac09e802b1a22022c17081070f021f3c3ed83a9074e432429c843b08d6407c7878335095101960008419012a002c02080010006379c9808dc4800f001c137400f8f22410a005c06f12c6000420c8311006217f400580a3000203ec7a8801d1e5a0f3c0178f5703aa106403783990082)) (q (ReplayFast.packedGroup 6 0x3546914087801a00240438d4d07d60f84004800d027614ac3718d651286141c6b6408787aa002401580451ad5004e09d80090026324c6b2800d0a5600248108cfd004e00ac6b583f10806353404392c71a45021e37180871ad9004e009802b192a04ec015803b001a359c044862d1a4902262958d6707e21b8c2018d6f1a9e021e28383db1285004e09d801280bb0fc43714013801a100c00984b121ee01740438f991a35021e02e90f7002612c42128763268a38f4642405d8026166400683f100ba322c37191c5192e202c4128fdb0fc21eea041c8911d0e223a02ec00d07e220d401b8539076210ec1f986e31aa203640774013992201740a28d4a801300ac0048083027603cc6488009010604ec6908013001a03548dd8d3e810700240068083010e01ca041c00d2376002407980130806020c69c84d71911021e25881390025020e00480f30962004c006840321ee0e6480a8e3c80e7100c68d4013801a004c8dd8d42802700240798c9503363492004c00d0c3e004c01580731a860e640418c95007600a41f084050a56359c20184b11a9e38ac29c81550f961f4471487d71c824324140820704621a84004808709a6133c55a811d087611142ba8cff142203c48124087801a141c2778d6f010a083c985400989621ebc7128e2903c2079c0f2808500121d1c09e84ef1a2602242338114810702f40064073815a0032029c39b20961252009c00d080a014c10f800d00ba352c0098557020635a42f7815080bb100c006405380ba00ec02985a1043e003430f8073010a1d943b587db021a46a412f8d3880e7014c006861f027a050c0618d0904be027c7be8d39079e33d4036c47f12dd0176029800d0c3e01b409e8143017a003487b8c8b1906097c6448f7d00ba3202036c0530962003403681030196322a036c21f00a601b425880cb1aa101b60998083102d014e096800c802743dc6488d4b22be46a2007c0c1235100360ab813b012200340a184b1001e032c02c400f827602440068157043e1684007807907860424028400f82ae087c09d809121be0036052815700a602ac2cc813b012200ac04386f700d200340288399028e14fc8d687cb021e3dcc07f8078801b00dc029808702ae02ac2f3800d041e04ec04884b1009602e4015807d264a01b400780bb02520814009823303a606d40ce80970a8e153c17580a0802704a41538092801f1ab4100867502362094009800e80a704ec048815700a6023c09d80910962055c028839900e6028c2f785a1244202fa039c0510276014c103809102ae0e5430e9149015200a41f0847f0f963f541d38ffb00f1014e006802b018900360ab800d00a6013407980a901aa135c028939d00b1014e006813b0122055c047805108fe1f2c02982c503e201e42d880a880a7055c09d8091001a023c0288399005602ec02982070d421aa405183950c3a170496a82671fa201ca047d06b00223fcc30e80a907ce028c9dc805880a7055c00685a10276024425891ad101602bc028805308761114896807880a7055c00685a10276024425887e70fb646b440580af00a2125402c8207009602e4260908309aa140c283811d019e028c078808f21c6014c1ca861d02fe099a057c4c1274a3f4c0678ee2801b04ec04884b102ae02ac2cc800d0f6220ac1a7876b022e01342f3821f0cea02ec0f8815a801b02ac08b804d010e0e5429686f7027602d40578157073e0e7400686ab0d461ab441f87c306f2087c43a400d873201441cd805907ce003405585e70122039c0ae821f10f621e443b872f09e221f40428583029e1d8a073c0e702bb087c43f40e781ce087c44040e78e4a087c43d408782ae02ac2f3813b012200ac05186230dbe1a9404380ab0d4a04ec048850702ae1b7c2f3859909621ec40738837102a17442b5871e822f04ec04884b102ae08d410b80f3015221ac08b415b90d202a20acc53f25f10426084900e82af00ac059415587aa0ea20a8c21f0b4240cc81d40d3843e034c81d414f9d624be2005c3d30aae002a0a3c059247e051a0a4c40b00b104ee202813b005602cc0a480a5210201e420581cb00b10526202813b08160164021802b01660e6410f85a120d23e5a037c599046a096401483991c8a0f8429f87d30f964c3441587af03f64be47ed84b70d5a35446848d2b025201ba0a3c495098a1f620a0c5f3016e322a09dc405028204ea0a2c3db2719050601580b30816196c02c413b82760044054405f843e017c042413f8076085c8b040e98056350c1e783eb01d104ee202805082734ebc84540cb843e032c15240a790a61da441b80a6826712c47b8412d87d6027a029c0331df2014c173412580fa0082091d1fb259a4b4a089c7790936136a085c59901cd040e1fb86e281d716642f388a0818f17bc97e40c580fa08b2056c61f04bd027e30f91ae80bb48041e9828e809f08d421383ef009e3e3c0568f528057101c015403181ea347a015c023015600ac018804d01ea02a202bc03101523eb43b1877f0286022c7d98eab0132047476f402b882200ac02b805d01320294062802b013e3ed4054809100ba029402b8079018e1e9204fc09f0056015c02e8099014a031614680e2813f015c02e809f0131015e01582d7005601e48f7805d00560294048852300ae01647a180a907b6022c0a1804b0f42) (ReplayFast.packedGroup 6 0x1a9c6b14017802e002a007c00300760004005802b0012013468f8d25204204bc2cc8d1901f2340a001c0030002002c0158009001e40840128d1f1ac2323c69e81031ac63d642f386df003a3522012c00109ca049200bc4bb07320d3c3b580de801f000c0008009013202a40f5804c800700040048003204202647a180a8800708d4000800b0056000c012812f017a322464a8c830732052a001c23502090006005802b000602cc2f38003001202640078031025646fc028800b005a02ec000802b0166005c054837b13ce013c05180590dbe007200bc003001202640078031025646fc028800b005a02ec1cc802b0166166400b804100721ec441b80468083000c0048099001e00c409591bf00a2002c01680bb002e000401580b309ca010435080888083002c0048099237e01440958523005602cc2cc8041072a3d6c044831f062e274a020c0090132148c005802b01461a9c5d68fd113824b4a01cc009013200c409591bf00a2002c01680bb002e00ec01580b309d6017a00bc0010732002404c8523001600ac05985990b4e1b7c0518395021e3d6c04487cb063e0c5c3d784e913a5000600480990a46002c01580b30b32169c02680f30bda0004054801703223e1409f876309d23ac40ed88aa805b002404c8039015246fc028800b005602cc2f38e45005a1f4a01cd1ed01e500b601580b3106e02fc01680a2806b14fc84391fb08761a841d68e5502b100c600480990a46002c01580b309ca169c03e80a5028600d40288459006202ec09b82611152028c06e86cd0bd21b7c311805714060e2c75e8e8900d500c605280310f4202a201ac0a5006202a401d8119001500c60a1800b005602cc2cc8009013203cc8f68f430176014408f83991f7d00b600480990262234a001c403000603cc018800b005a002c07980250b4e029c64580fb23e234e2018c00b0056349407a8c94805b034c68d4025801600240798031191d000e005802b0012000c6b080bd191e100c6a480eb25f6358c02e8d3c803b166401c4003801e002c2d3800302061884201801d0dc6097c0128035005a322a012c00b0b3203a41cc92a70016010497d8024803b040c005802b192a18842018d4f0a3e0f6c371825f1a8639143e587d51c5238943af8043266e047409591091a25000e007800b0056147c05e80031ade325401385fb23e2350c1f08e450fa61f2c3ea882b1c5238943eb875f0806353c86490d1003a010c1fe807b1a69010e01580270076035c24c8061210e07046898143221243cc08f820f1da634d200ec55308d600ec28f84e5001600ac2d3807d003a035c07e811300c212940e0857914b62e0433884ed0c861bb45cb401d894e12b422d86411d1205dc04e81748007003c05e801d0dbe002c2f485990086100c64585570ba2000c8f88c88808702f400e91f10806002c0758d390112010435381371a55007664b8027080600748f88d448073155c00185d0803b002c6a88043240214fc1e99052801f003c03c91f1001233e200bc00b0bda4e0402a879c801f33cc005802b19fe01e405e8c8108064bec67a400b801602ac0048099009602e400780bb008a148c4ec400f80fa00ac00780b3043e002404c80170122007405186c30a4200848fd807921c2029200ec04d005602cc2d085f70dbe04fc0824017801e013400480991fc2014401580b30be602dc0a4400f801202647f08051005602cc1039007014617bc05b8059260202a401d840b00120264291802b0166168410f807d012200847a38079107200743b58039010a029409e81228017002c0158d6b0012357c2018d4d23e24efc6a0400b801200ac8dd800b1ac234f4007861f002e347a007c0092376002c69e800f1a3e00ac0048d61002f035405e8c8e801f0024005802b1ac2087c60d8207001e323c0ea801725d1003e01580091ac2100c0078d48801702f400540458a8a22e2016c0b71911002e005802d190a46ec644804508060502005c045005a46ec30f820723fa100c8038c891916002c64b4045805600b405e8c94805b00ac0168053008a3492029c207200e00ac016807d1866187c2018d4f0a3e30bc9198d35040e46ec6a18029073200ec2e185c51fd21ae408e84051ace3a1c010812b19fe0bd4689910901160b843c091790e961f6c0ee91b3151a13b454a4045a37600ac016819b1a8500b68dd8045005a035426b834c805b34640168072808b101410f85a1040e196c8038403007603440638d50805b0f8402240138b32179c44f400d87c201b2004c00d017a04ec04380530b3200b401d8013010234fc25880090fca1d8c53a400980260204006808f00de0fac00480830dc63512041c013027634fc02980870056003437b86a50dbe141c2958082810304ec04380530b3200b401d8009001a0e64722853f07c202243e583490d4a1ab471491ad038235a469880810c420442037c08700a600b40048013001a01bc69c408f8276014c016808700264bec076934480a700ac0098d430276014c6b3408982b2395472240538732021c2588107005b003420280870026322429f8399005632542cc8009001a3244258810b00a6325c64585290c424602004c08700260024015813b005a32546428c89006a061c648402d807604ec043802d01b604ec043801301ed021e0098009005635ac6498d41010e))) (q (q (ReplayFast.packedGroup 5 0x3ca017c003020100660018018805b000c064402b8006349a000c0010006054a012c00300e10086001809a802b000c026400f819a025425d80628007000420480011f82005c00f8059073600840558003014a004c04884bb002a003c02840158002000c052801f00260244012807901163f0400b802700b212ec01e839b004202ac2cd8015013241a420087ef10621b043a78f69082a07a496280b2802b000400f80590026024400180a5097600840558fc1002e005420a80b2802b116429184dd0b36047409b80bb040200543ef91a8804b016400180a50976009401080ab05ae0a340718098804b00047e0801700a20084055839b001f3d7c00740218002008400080230166000c0528013012212ec7e08255002d008620780588007000400180071f82005c009840f0122028c02c8415277202ca00fc40f0001000e00080030a4205340958ef28007000400380130132000c048401d81623a1c090401b882a000200bc0a9081200aa009c41300010046352811a801302ac02c80130165001e20480008007103c02c84b1082a02cc00582550151000600484050002000c00b84b1008a00c400480bd005600f4021802d000e470c00d4007800e010c01640078012012400491bb003a001c015802923521f643e681550a72004430f8e2a8023135c0104007801246ec00e8011003e00bc1fb8007004217cc02280310aae0f4c01880210b920854468822d00722b6c105934e80030024021802d23e200741cc851f017a00ac01480250036166472292fb006a1f2c0188001081648b400b40258012010c01680bd0056011c202861f062a081c00b8403004a123c2e180310d3e4832024c4030061011e0108043005a002420184d70061011620180088087101c004404183fa013201dc6030bee023403b40018002335a01cc00119b500c60008cde805b0004674402b800231fa012c00119d500860008cd8803f00045f0401d8002337200dc00119cd005e0008ce4802300045ee400b80ce00260008048800f187c1fb91631c5e07540178207003e001c00d90088007338c000c00300020164004800b002e014400881450151005e00180010012002c02c923f27190006001800108160242007c7cb021d000e000840501a200042028003001e47c469f400fa77e002601580011ace101405940038012026400084051ab90006001800101ea002a000c0010012003c00b809905ae014200bc001001e1394004807d2042008469e400f80021394015800900fa003c0108d60801f00040048017001e026411780a4801f005c00080f10016003c00184e5001201f401084d11a1a34bc093808913d2) (ReplayFast.packedGroup 4 0x404c80ab0d4a005430180290b363bec41291c5001d0006003802b0002004c00d800b002e024405980510dbe00dc8178008801700ac00380190026002a00cc01f0042001c22c9103017646fc009801700b2000c04880a5004e0062010c0210057005c00f802b004e001c001402b8056039400380118166004402c402b800e00ac27f802d000e00a2016c523000e00b400a8023017602cc00191fb007e0292016c0070d8600ae051852300b600a600980908043001c00080508033006425d82e10eb61dfc95040178062005a00ec6f70039004600887828033004471d4003800601e2008c1c7000e0052001c003001f007c02c40038006014400886f70072004c1cd934b274a0a3400c800f0176179404c80ab002a1ab41dd4011800600449a580508023004c00580ab007202643528011005207fc010401180260e6c3528029004201fc01d84b1002100a601c801307364e9400a800f005e0eea005c0250031000e005801707420004014802b01e200e40008023006622ec05d802d1eea000c04c80a50f4e02ca016c3b90016005c1ea8029007a10ec1d387cb0fae0fa4000800b002e008c7e1802c807304d416b805100020744005801707420004014802b8046002c00b8013004a01d401592c700c9000e0018040806b000c03440318006)) (q (ReplayFast.packedGroup 1 0x4c048809907ce003402840098002014401180b3013202440068002800b0014009801b0069001600386f7004a004c004802300ea0014070801c8013) (ReplayFast.packedGroup 0 0x1c0028017002600047f980088003000400280030046005c01380110166))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28048 : (runProg 6 (evenMask 217) (s28048,get4 s28048 0) p28048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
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
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h21 h38 h52 h70 h72 h80 h82 h85 h103 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s28048 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1104 21),Z5303,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R Z6063 u6 6) u70 70),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨Z2873,Z7775,Z2873,Z2873⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4419,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R Z1329 u18 18),Z5437,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2222,(R (R Z6714 u6 6) u70 70),Z2222,Z2222⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z618,(R (R Z4815 u8 8) u72 72),Z618,Z618⟩,⟨Z1504,Z5594,Z1504,Z1504⟩,⟨(R Z2431 u109 109),(R (R Z6916 u6 6) u70 70),(R Z2431 u109 109),(R Z2431 u109 109)⟩,Z3269⟩,⟨⟨(R u82 Z913 82),(R (R Z4898 u8 8) u72 72),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u80 Z1635 80),Z5771,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u52 Z2660 52),Z7135,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1180,Z5342,Z1180,Z1180⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R Z6083 u6 6) u70 70),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,Z2905⟩,⟨⟨Z471,(R (R Z4753 u8 8) u72 72),Z471,Z471⟩,⟨(R u91 Z1383 91),Z5462,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2268 108),Z6755,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3158⟩,⟨⟨Z678,(R (R Z4843 u8 8) u72 72),Z678,Z678⟩,⟨Z1522,Z5649,Z1522,Z1522⟩,⟨(R u108 Z2473 108),(R (R Z6977 u6 6) u70 70),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3290⟩,⟨⟨(R u82 Z934 82),Z5047,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1712,Z5845,Z1712,Z1712⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7259,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3837,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1210,Z5378,Z1210,Z1210⟩,⟨Z2126,Z6134,Z2126,Z2126⟩,(R u121 Z2938 121)⟩,⟨⟨Z511,(R (R Z4777 u8 8) u72 72),Z511,Z511⟩,⟨(R u27 Z1401 27),Z5504,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2329,Z6857,Z2329,Z2329⟩,Z3197⟩,⟨⟨Z738,(R (R Z4860 u8 8) u72 72),Z738,Z738⟩,⟨Z1551,Z5695,Z1551,Z1551⟩,⟨(R u52 Z2555 52),(R (R Z6998 u6 6) u70 70),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3314⟩,⟨⟨Z989,Z5091,Z989,Z989⟩,⟨(R Z1787 u39 39),Z5871,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2801 u117 117),Z7644,(R Z2801 u117 117),(R Z2801 u117 117)⟩,Z3614⟩⟩,⟨⟨⟨Z165,Z3880,Z165,Z165⟩,⟨Z1242,Z5408,Z1242,Z1242⟩,⟨(R u108 Z2158 108),Z6562,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4796 u8 8) u72 72),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u21 Z1455 21),Z5549,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R Z2379 u102 102) u109 109),(R (R Z6893 u6 6) u70 70),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3233⟩,⟨⟨(R u80 Z807 80),(R (R Z4882 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u91 Z1591 91),Z5745,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2641 u116 116),(R (R Z7025 u6 6) u70 70),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3382⟩,⟨⟨(R u21 Z1046 21),Z5177,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u52 Z1834 52),(R (R Z6032 u6 6) u70 70),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u103 Z2852 103),Z7733,(R u103 Z2852 103),(R u103 Z2852 103)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3724,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1136,Z5316,Z1136,Z1136⟩,⟨(R u103 (R u101 Z1988 101) 103),(R (R Z6067 u6 6) u70 70),(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R u52 Z2877 52),Z7790,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z406,Z4575,Z406,Z406⟩,⟨(R u82 Z1347 82),Z5444,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u108 Z2254 108),(R (R Z6721 u6 6) u70 70),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u52 Z3070 52)⟩,⟨⟨(R Z640 u5 5),(R (R Z4824 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1508,Z5601,Z1508,Z1508⟩,⟨Z2443,(R (R Z6923 u6 6) u70 70),Z2443,Z2443⟩,Z3273⟩,⟨⟨(R u82 Z921 82),(R (R Z4902 u8 8) u72 72),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u80 Z1644 80),Z5776,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u52 Z2664 52),Z7146,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1195 u85 85),Z5359,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2063 u72 72) u102 102),(R (R Z6091 u6 6) u70 70),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,(R Z2911 u116 116)⟩,⟨⟨Z480,(R (R Z4759 u8 8) u72 72),Z480,Z480⟩,⟨(R u91 Z1388 91),Z5467,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2272 108),Z6762,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3174⟩,⟨⟨(R u80 Z700 80),(R (R Z4847 u8 8) u72 72),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1533,Z5659,Z1533,Z1533⟩,⟨(R u108 Z2478 108),(R (R Z6982 u6 6) u70 70),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3295⟩,⟨⟨(R u27 Z945 27),Z5066,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1735 u38 38),Z5850,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2760,Z7270,Z2760,Z2760⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1219,Z5392,Z1219,Z1219⟩,⟨Z2137,Z6166,Z2137,Z2137⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4782 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),Z5519,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,Z6872,Z2342,Z2342⟩,Z3201⟩,⟨⟨(R Z747 u16 16),(R (R Z4864 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1558 27),Z5710,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2584,(R (R Z7003 u6 6) u70 70),Z2584,Z2584⟩,Z3319⟩,⟨⟨(R u52 Z1009 52),Z5109,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1801,(R (R Z5955 u6 6) u70 70),Z1801,Z1801⟩,⟨Z2806,Z7652,Z2806,Z2806⟩,Z3620⟩⟩,⟨⟨⟨Z176,Z3891,Z176,Z176⟩,⟨(R Z1250 u72 72),Z5414,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2168,Z6594,Z2168,Z2168⟩,(R u121 Z2976 121)⟩,⟨⟨(R u80 Z596 80),(R (R Z4800 u8 8) u72 72),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1476,Z5568,Z1476,Z1476⟩,⟨Z2385,(R (R Z6899 u6 6) u70 70),Z2385,Z2385⟩,Z3245⟩,⟨⟨(R u80 Z819 80),(R (R Z4886 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u91 Z1598 91),Z5750,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2648 52),(R (R Z7030 u6 6) u70 70),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3388⟩,⟨⟨(R u21 Z1053 21),Z5183,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1848,(R (R Z6038 u6 6) u70 70),Z1848,Z1848⟩,⟨Z2861,Z7740,Z2861,Z2861⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3747,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1150 21),Z5320,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u103 (R u101 Z1998 101) 103),(R (R Z6071 u6 6) u70 70),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨Z2888,Z7817,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z441 65),Z4671,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1365 27),Z5450,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2260 108),(R (R Z6726 u6 6) u70 70),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z647,(R (R Z4828 u8 8) u72 72),Z647,Z647⟩,⟨Z1512,Z5606,Z1512,Z1512⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z6929 u6 6) u70 70),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3277⟩,⟨⟨(R u82 Z925 82),Z4975,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u80 Z1649 80),Z5783,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u52 Z2668 52),Z7229,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1199,Z5368,Z1199,Z1199⟩,⟨(R u57 Z2076 57),(R (R Z6095 u6 6) u70 70),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2930 121)⟩,⟨⟨Z497,(R (R Z4764 u8 8) u72 72),Z497,Z497⟩,⟨(R u91 Z1393 91),Z5481,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2278 37),Z6829,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3181⟩,⟨⟨Z707,(R (R Z4851 u8 8) u72 72),Z707,Z707⟩,⟨Z1541,Z5667,Z1541,Z1541⟩,⟨(R u57 Z2490 57),(R (R Z6987 u6 6) u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3302⟩,⟨⟨(R u91 Z970 91),Z5078,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1760 u97 97) u102 102),Z5854,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R Z2776 u38 38),Z7341,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1226 u8 8),Z5398,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2145 108),Z6458,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z2946⟩,⟨⟨(R u91 Z557 91),(R (R Z4787 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1425 91),Z5537,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2351 u38 38),Z6877,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3205⟩,⟨⟨(R u80 Z754 80),(R (R Z4869 u8 8) u72 72),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u27 Z1570 27),Z5715,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2588 u116 116),(R (R Z7008 u6 6) u70 70),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3331⟩,⟨⟨Z1021,Z5135,Z1021,Z1021⟩,⟨Z1819,Z5986,Z1819,Z1819⟩,⟨(R Z2827 u39 39),Z7661,(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3637⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4023 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5421,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2191 u44 44),Z6626,(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R (R Z4804 u8 8) u72 72),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R Z1495 u85 85),Z5580,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2392,(R (R Z6906 u6 6) u70 70),Z2392,Z2392⟩,Z3260⟩,⟨⟨(R u80 Z826 80),(R (R Z4890 u8 8) u72 72),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1619,Z5756,Z1619,Z1619⟩,⟨(R u52 Z2652 52),Z7044,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3432⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5199,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u108 Z1855 108),(R (R Z6055 u6 6) u70 70),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u52 Z2865 52),Z7746,(R u52 Z2865 52),(R u52 Z2865 52)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1160 21),Z5333,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2011,(R (R Z6079 u6 6) u70 70),Z2011,Z2011⟩,Z2895⟩,⟨⟨Z455,(R (R Z4744 u8 8) u72 72),Z455,Z455⟩,⟨(R u91 Z1379 91),Z5457,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2264 108),Z6731,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4837 u8 8) u72 72),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1516,Z5613,Z1516,Z1516⟩,⟨(R u108 Z2467 108),(R (R Z6972 u6 6) u70 70),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3282⟩,⟨⟨(R u82 Z930 82),Z5017,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5803,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2703 37),Z7251,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3524⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,⟨Z1203,Z5373,Z1203,Z1203⟩,⟨(R (R Z2112 u97 97) u109 109),Z6122,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,(R u121 Z2934 121)⟩,⟨⟨Z507,(R (R Z4768 u8 8) u72 72),Z507,Z507⟩,⟨(R u27 Z1397 27),Z5493,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2290 37),Z6847,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3192⟩,⟨⟨Z716,(R (R Z4855 u8 8) u72 72),Z716,Z716⟩,⟨Z1547,Z5675,Z1547,Z1547⟩,⟨Z2541,(R (R Z6992 u6 6) u70 70),Z2541,Z2541⟩,Z3308⟩,⟨⟨(R u91 Z979 91),Z5085,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1765,Z5863,Z1765,Z1765⟩,⟨Z2792,Z7371,Z2792,Z2792⟩,Z3593⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨Z1234,Z5402,Z1234,Z1234⟩,⟨(R u108 Z2154 108),Z6498,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z2951 57)⟩,⟨⟨Z567,(R (R Z4792 u8 8) u72 72),Z567,Z567⟩,⟨(R u91 Z1429 91),Z5545,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2374,(R (R Z6889 u6 6) u70 70),Z2374,Z2374⟩,Z3209⟩,⟨⟨(R u80 Z759 80),(R (R Z4878 u8 8) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1584 91),Z5737,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2601 52),(R (R Z7014 u6 6) u70 70),(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3351⟩,⟨⟨Z1032,Z5153,Z1032,Z1032⟩,⟨Z1825,Z6026,Z1825,Z1825⟩,⟨Z2837,Z7675,Z2837,Z2837⟩,Z3644⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4395,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5430,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2197 108),Z6704,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u80 Z608 80),(R (R Z4809 u8 8) u72 72),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1500,Z5588,Z1500,Z1500⟩,⟨Z2401,(R (R Z6911 u6 6) u70 70),Z2401,Z2401⟩,Z3265⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R Z4894 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1630 u16 16),Z5767,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u52 Z2656 52),Z7110,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3437⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z5221,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z1867 u116 116),(R (R Z6059 u6 6) u70 70),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2869,Z7758,Z2869,Z2869⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1110,Z5309,Z1110,Z1110⟩,⟨(R u103 (R u101 Z1985 101) 103),(R (R Z6064 u6 6) u70 70),(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨Z2874,Z7782,Z2874,Z2874⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4515,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1330,Z5439,Z1330,Z1330⟩,⟨(R u108 Z2251 108),(R (R Z6715 u6 6) u70 70),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z621,(R (R Z4819 u8 8) u72 72),Z621,Z621⟩,⟨Z1505,Z5596,Z1505,Z1505⟩,⟨Z2435,(R (R Z6920 u6 6) u70 70),Z2435,Z2435⟩,Z3270⟩,⟨⟨(R u82 Z914 82),(R (R Z4899 u8 8) u72 72),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u80 Z1640 80),Z5773,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u52 Z2661 52),Z7139,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3446⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3799,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1181,Z5347,Z1181,Z1181⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6084 u6 6) u70 70),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R Z2906 u116 116)⟩,⟨⟨Z472,(R (R Z4756 u8 8) u72 72),Z472,Z472⟩,⟨(R u91 Z1384 91),Z5463,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2269 108),Z6756,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3166⟩,⟨⟨Z681,(R (R Z4844 u8 8) u72 72),Z681,Z681⟩,⟨Z1527,Z5655,Z1527,Z1527⟩,⟨(R u108 (R u80 Z2474 80) 108),(R (R Z6979 u6 6) u70 70),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3291⟩,⟨⟨(R u82 Z935 82),Z5052,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1726,Z5847,Z1726,Z1726⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7260,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3840,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1212,Z5379,Z1212,Z1212⟩,⟨Z2134,Z6138,Z2134,Z2134⟩,(R u121 Z2939 121)⟩,⟨⟨(R u27 Z518 27),(R (R Z4779 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1402 27),Z5505,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2332,Z6858,Z2332,Z2332⟩,Z3198⟩,⟨⟨Z739,(R (R Z4861 u8 8) u72 72),Z739,Z739⟩,⟨Z1552,Z5696,Z1552,Z1552⟩,⟨Z2573,(R (R Z6999 u6 6) u70 70),Z2573,Z2573⟩,Z3315⟩,⟨⟨(R u52 Z999 52),Z5098,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R Z1788 u39 39),Z5872,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2802 u102 102) u117 117),Z7646,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3615⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3881,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1245,Z5409,Z1245,Z1245⟩,⟨(R u108 Z2159 108),Z6570,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4797 u8 8) u72 72),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u21 Z1461 21),Z5550,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R Z6895 u6 6) u70 70),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3234⟩,⟨⟨(R u80 Z809 80),(R (R Z4883 u8 8) u72 72),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u91 Z1592 91),Z5747,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2642 u116 116),(R (R Z7026 u6 6) u70 70),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3384⟩,⟨⟨(R u21 Z1047 21),Z5178,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u52 Z1837 52),(R (R Z6033 u6 6) u70 70),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2854 u117 117),Z7735,(R Z2854 u117 117),(R Z2854 u117 117)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3742,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 Z1139 82),Z5317,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u103 (R u101 Z1995 101) 103),(R (R Z6068 u6 6) u70 70),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R u52 Z2878 52),Z7803,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u1 Z411 1),Z4659,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u82 Z1350 82),Z5445,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u108 Z2255 108),(R (R Z6722 u6 6) u70 70),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R Z3075 u44 44)⟩,⟨⟨(R Z642 u5 5),(R (R Z4825 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1509,Z5602,Z1509,Z1509⟩,⟨Z2449,(R (R Z6924 u6 6) u70 70),Z2449,Z2449⟩,Z3274⟩,⟨⟨(R u82 Z922 82),(R (R Z4903 u8 8) u72 72),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u80 Z1646 80),Z5779,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u52 Z2665 52),Z7161,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1196 u85 85),Z5361,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2064,(R (R Z6092 u6 6) u70 70),Z2064,Z2064⟩,(R u57 Z2915 57)⟩,⟨⟨Z481,(R (R Z4761 u8 8) u72 72),Z481,Z481⟩,⟨(R u91 Z1389 91),Z5468,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2273 108),Z6819,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3175⟩,⟨⟨(R u80 Z701 80),(R (R Z4848 u8 8) u72 72),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1537,Z5661,Z1537,Z1537⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z6983 u6 6) u70 70),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3297⟩,⟨⟨(R u27 Z954 27),Z5072,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1736,Z5851,Z1736,Z1736⟩,⟨Z2764,Z7281,Z2764,Z2764⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1222 u8 8),Z5393,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2140 u44 44),Z6201,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4783 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1422 91),Z5521,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2345,Z6873,Z2345,Z2345⟩,Z3202⟩,⟨⟨(R u80 Z751 80),(R (R Z4865 u8 8) u72 72),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1559 27),Z5711,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u82 Z2585 82),(R (R Z7004 u6 6) u70 70),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3321⟩,⟨⟨(R Z1010 u18 18),Z5115,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u103 Z1808 103),(R (R Z5956 u6 6) u70 70),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2808,Z7654,Z2808,Z2808⟩,Z3632⟩⟩,⟨⟨⟨Z177,(R (R Z3995 u8 8) u72 72),Z177,Z177⟩,⟨(R Z1251 u72 72),Z5415,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2170,Z6598,Z2170,Z2170⟩,(R u121 Z2977 121)⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R (R Z4801 u8 8) u72 72),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1483,Z5572,Z1483,Z1483⟩,⟨Z2386,(R (R Z6900 u6 6) u70 70),Z2386,Z2386⟩,Z3246⟩,⟨⟨(R u80 Z822 80),(R (R Z4887 u8 8) u72 72),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1606,Z5751,Z1606,Z1606⟩,⟨(R u52 Z2649 52),(R (R Z7034 u6 6) u70 70),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3390⟩,⟨⟨(R u21 Z1055 21),Z5184,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u108 Z1849 108),(R (R Z6040 u6 6) u70 70),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2862,Z7742,Z2862,Z2862⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3750,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1151 21),Z5322,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u103 (R u101 Z1999 101) 103),(R (R Z6072 u6 6) u70 70),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨Z2889,Z7835,Z2889,Z2889⟩⟩,⟨⟨(R u65 Z443 65),Z4715,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1372 27),Z5452,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2261 108),(R (R Z6728 u6 6) u70 70),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z665 u69 69),(R (R Z4831 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1513,Z5608,Z1513,Z1513⟩,⟨(R u108 Z2462 108),(R (R Z6930 u6 6) u70 70),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3278⟩,⟨⟨(R u82 Z926 82),Z4979,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u80 Z1651 80),Z5784,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u52 Z2670 52),Z7232,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3519⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3821,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1200 u85 85),Z5369,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2093 121),(R (R Z6096 u6 6) u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2931 121)⟩,⟨⟨Z499,(R (R Z4765 u8 8) u72 72),Z499,Z499⟩,⟨Z1394,Z5487,Z1394,Z1394⟩,⟨(R u37 Z2281 37),Z6839,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3183⟩,⟨⟨(R u80 Z709 80),(R (R Z4852 u8 8) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1542,Z5668,Z1542,Z1542⟩,⟨(R u121 Z2516 121),(R (R Z6989 u6 6) u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3303⟩,⟨⟨(R u91 Z971 91),Z5082,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1761 u97 97) u102 102),Z5857,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R Z2777 u38 38),Z7347,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1227 u8 8),Z5399,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2147 108),Z6462,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z558 91),(R (R Z4788 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1426 91),Z5538,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2353 u38 38),Z6883,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3206⟩,⟨⟨(R u80 Z755 80),(R (R Z4872 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u27 Z1571 27),Z5734,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,(R (R Z7010 u6 6) u70 70),Z2594,Z2594⟩,Z3337⟩,⟨⟨(R u82 Z1026 82),Z5141,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u52 Z1821 52),Z5990,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2829 u39 39),Z7662,(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3639⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4035 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5426,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2193 u44 44),Z6678,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2981 121)⟩,⟨⟨Z605,(R (R Z4806 u8 8) u72 72),Z605,Z605⟩,⟨Z1496,Z5583,Z1496,Z1496⟩,⟨Z2394,(R (R Z6907 u6 6) u70 70),Z2394,Z2394⟩,Z3262⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4891 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1621,Z5757,Z1621,Z1621⟩,⟨(R u52 Z2653 52),Z7045,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3433⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5204,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1857,(R (R Z6056 u6 6) u70 70),Z1857,Z1857⟩,⟨(R u52 Z2866 52),Z7747,(R u52 Z2866 52),(R u52 Z2866 52)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1162 21),Z5335,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R Z2032 u38 38) u39 39),(R (R Z6080 u6 6) u70 70),(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,Z2899⟩,⟨⟨Z459,(R (R Z4747 u8 8) u72 72),Z459,Z459⟩,⟨(R u91 Z1380 91),Z5458,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2265 108),Z6740,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4838 u8 8) u72 72),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1517,Z5634,Z1517,Z1517⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z6973 u6 6) u70 70),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3283⟩,⟨⟨(R u82 Z931 82),Z5032,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5828,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7252,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1205,Z5375,Z1205,Z1205⟩,⟨Z2117,Z6126,Z2117,Z2117⟩,(R u121 Z2935 121)⟩,⟨⟨Z508,(R (R Z4772 u8 8) u72 72),Z508,Z508⟩,⟨(R u27 Z1398 27),Z5495,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2291 37),Z6848,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3193⟩,⟨⟨(R Z722 u70 70),(R (R Z4856 u8 8) u72 72),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1548,Z5677,Z1548,Z1548⟩,⟨(R u52 Z2544 52),(R (R Z6993 u6 6) u70 70),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3310⟩,⟨⟨(R u91 Z980 91),Z5086,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1773,Z5865,Z1773,Z1773⟩,⟨Z2794,Z7372,Z2794,Z2794⟩,Z3596⟩⟩,⟨⟨⟨Z161,Z3875,Z161,Z161⟩,⟨Z1236,Z5403,Z1236,Z1236⟩,⟨(R u108 Z2155 108),Z6534,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4793 u8 8) u72 72),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1430 91),Z5546,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R Z6890 u6 6) u70 70),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3210⟩,⟨⟨(R u80 Z760 80),(R (R Z4879 u8 8) u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1585 91),Z5739,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2604 52),(R (R Z7015 u6 6) u70 70),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3352⟩,⟨⟨(R Z1040 u116 116),Z5159,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u52 Z1828 52),(R (R Z6029 u6 6) u70 70),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u103 Z2838 103),Z7685,(R u103 Z2838 103),(R u103 Z2838 103)⟩,Z3645⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4407,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5431,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2198 108),Z6706,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R (R Z4810 u8 8) u72 72),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1501,Z5590,Z1501,Z1501⟩,⟨(R Z2403 u39 39),(R (R Z6912 u6 6) u70 70),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3266⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R Z4895 u8 8) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1631 u16 16),Z5768,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u52 Z2657 52),Z7112,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3439⟩,⟨⟨Z1095,Z5231,Z1095,Z1095⟩,⟨(R u37 Z1882 37),(R (R Z6060 u6 6) u70 70),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u52 Z2870 52),Z7760,(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z1132 82),Z5314,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u103 (R u101 Z1986 101) 103),(R (R Z6065 u6 6) u70 70),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨Z2875,Z7785,Z2875,Z2875⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z4527,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1331 u18 18),Z5441,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u108 Z2252 108),(R (R Z6719 u6 6) u70 70),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z634,(R (R Z4822 u8 8) u72 72),Z634,Z634⟩,⟨Z1506,Z5597,Z1506,Z1506⟩,⟨Z2437,(R (R Z6921 u6 6) u70 70),Z2437,Z2437⟩,Z3271⟩,⟨⟨(R u82 Z918 82),(R (R Z4900 u8 8) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u80 Z1642 80),Z5774,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u52 Z2662 52),Z7143,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3447⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨Z1182,Z5348,Z1182,Z1182⟩,⟨(R u103 Z2042 103),(R (R Z6089 u6 6) u70 70),(R u103 Z2042 103),(R u103 Z2042 103)⟩,(R Z2908 u116 116)⟩,⟨⟨Z475,(R (R Z4757 u8 8) u72 72),Z475,Z475⟩,⟨(R u91 Z1385 91),Z5464,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2270 108),Z6758,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3172⟩,⟨⟨Z690,(R (R Z4845 u8 8) u72 72),Z690,Z690⟩,⟨Z1529,Z5656,Z1529,Z1529⟩,⟨(R u80 Z2476 80),(R (R Z6980 u6 6) u70 70),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3292⟩,⟨⟨Z936,Z5053,Z936,Z936⟩,⟨(R Z1733 u38 38),Z5848,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7266,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3841,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1214,Z5381,Z1214,Z1214⟩,⟨Z2135,Z6158,Z2135,Z2135⟩,(R u121 Z2940 121)⟩,⟨⟨(R u27 Z522 27),(R (R Z4780 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1403 27),Z5507,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2335,Z6862,Z2335,Z2335⟩,Z3199⟩,⟨⟨Z742,(R (R Z4862 u8 8) u72 72),Z742,Z742⟩,⟨Z1553,Z5700,Z1553,Z1553⟩,⟨(R u82 Z2574 82),(R (R Z7000 u6 6) u70 70),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3316⟩,⟨⟨(R u52 Z1007 52),Z5099,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u103 Z1796 103),(R (R Z5953 u6 6) u70 70),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2803 u102 102) u117 117),Z7649,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3616⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3883,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1248 u72 72),Z5411,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2161,Z6572,Z2161,Z2161⟩,(R u121 Z2974 121)⟩,⟨⟨(R u80 Z592 80),(R (R Z4798 u8 8) u72 72),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u21 Z1467 21),Z5561,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2382,(R (R Z6896 u6 6) u70 70),Z2382,Z2382⟩,Z3239⟩,⟨⟨(R u80 Z813 80),(R (R Z4884 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u91 Z1596 91),Z5748,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2644 u116 116),(R (R Z7028 u6 6) u70 70),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3385⟩,⟨⟨(R u21 Z1049 21),Z5179,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R Z1840 u44 44),(R (R Z6034 u6 6) u70 70),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2859,Z7736,Z2859,Z2859⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3743,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1145 u70 70) u85 85),Z5318,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u103 (R u101 Z1996 101) 103),(R (R Z6069 u6 6) u70 70),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨Z2879,Z7806,Z2879,Z2879⟩⟩,⟨⟨(R u65 Z434 65),Z4663,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,Z5447,Z1356,Z1356⟩,⟨(R u108 Z2257 108),(R (R Z6723 u6 6) u70 70),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u108 Z3097 108)⟩,⟨⟨(R Z643 u5 5),(R (R Z4826 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1510,Z5603,Z1510,Z1510⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z6926 u6 6) u70 70),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3275⟩,⟨⟨(R u82 Z923 82),Z4962,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1647,Z5780,Z1647,Z1647⟩,⟨(R u52 Z2666 52),Z7164,(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1197 u85 85),Z5363,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u57 Z2067 57),(R (R Z6093 u6 6) u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2924 57)⟩,⟨⟨Z484,(R (R Z4762 u8 8) u72 72),Z484,Z484⟩,⟨(R u91 Z1390 91),Z5469,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2274 108),Z6821,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3178⟩,⟨⟨Z703,(R (R Z4849 u8 8) u72 72),Z703,Z703⟩,⟨Z1538,Z5662,Z1538,Z1538⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R Z6984 u6 6) u70 70),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3299⟩,⟨⟨(R u91 Z964 91),Z5073,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1737 u38 38),Z5852,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2771,Z7285,Z2771,Z2771⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1224 u8 8),Z5394,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2141 u44 44),Z6203,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4784 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1423 91),Z5528,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2348,Z6875,Z2348,Z2348⟩,Z3203⟩,⟨⟨(R u80 Z752 80),(R (R Z4866 u8 8) u72 72),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1560 27),Z5712,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u82 Z2586 82),(R (R Z7006 u6 6) u70 70),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3326⟩,⟨⟨(R u82 Z1016 82),Z5116,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1815 u97 97),Z5962,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2815,Z7655,Z2815,Z2815⟩,Z3633⟩⟩,⟨⟨⟨Z181,(R (R Z4007 u8 8) u72 72),Z181,Z181⟩,⟨(R Z1252 u72 72),Z5417,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2181,Z6618,Z2181,Z2181⟩,(R u121 Z2978 121)⟩,⟨⟨(R u80 Z602 80),(R (R Z4802 u8 8) u72 72),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1489,Z5574,Z1489,Z1489⟩,⟨Z2388,(R (R Z6901 u6 6) u70 70),Z2388,Z2388⟩,Z3258⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R (R Z4888 u8 8) u72 72),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1608,Z5752,Z1608,Z1608⟩,⟨(R u52 Z2650 52),(R (R Z7035 u6 6) u70 70),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3413⟩,⟨⟨(R u21 Z1057 21),Z5187,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1851,(R (R Z6053 u6 6) u70 70),Z1851,Z1851⟩,⟨Z2863,Z7743,Z2863,Z2863⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3756,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1152 21),Z5323,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u103 (R u101 Z2000 101) 103),(R (R Z6077 u6 6) u70 70),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨Z2893,Z7846,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z447 65),Z4719,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1377 27),Z5453,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2262 108),(R (R Z6729 u6 6) u70 70),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z4834 u8 8) u72 72),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1514,Z5610,Z1514,Z1514⟩,⟨Z2464,(R (R Z6931 u6 6) u70 70),Z2464,Z2464⟩,Z3279⟩,⟨⟨(R u82 Z927 82),Z5000,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u80 Z1652 80),Z5785,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u52 Z2672 52),Z7248,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1201,Z5370,Z1201,Z1201⟩,⟨(R u121 Z2100 121),(R (R Z6098 u6 6) u70 70),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2932 121)⟩,⟨⟨Z501,(R (R Z4766 u8 8) u72 72),Z501,Z501⟩,⟨(R u27 Z1395 27),Z5490,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2284 37),Z6840,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3186⟩,⟨⟨(R u80 Z710 80),(R (R Z4853 u8 8) u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1543,Z5670,Z1543,Z1543⟩,⟨(R u121 Z2529 121),(R (R Z6990 u6 6) u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3305⟩,⟨⟨(R u91 Z973 91),Z5083,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1762 u97 97),Z5860,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2779 u38 38),Z7351,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1231,Z5400,Z1231,Z1231⟩,⟨Z2150,Z6482,Z2150,Z2150⟩,(R u57 Z2949 57)⟩,⟨⟨Z560,(R (R Z4789 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1427 91),Z5540,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2354 u38 38),(R (R Z6884 u6 6) u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3207⟩,⟨⟨(R u80 Z757 80),(R (R Z4874 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u27 Z1572 27),Z5735,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2597 52),(R (R Z7011 u6 6) u70 70),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3339⟩,⟨⟨(R u82 Z1027 82),Z5144,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1822,Z5998,Z1822,Z1822⟩,⟨(R Z2830 u39 39),Z7665,(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3641⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4379,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5427,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2194 u44 44),Z6688,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u108 Z606 108),(R (R Z4807 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1498 u85 85),Z5584,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2395,(R (R Z6908 u6 6) u70 70),Z2395,Z2395⟩,Z3263⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z4892 u8 8) u72 72),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1628,Z5758,Z1628,Z1628⟩,⟨(R u52 Z2654 52),Z7051,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3434⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5214,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u108 Z1859 108),(R (R Z6057 u6 6) u70 70),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2867,Z7754,Z2867,Z2867⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1163 21),Z5336,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R Z6081 u6 6) u70 70),(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,Z2900⟩,⟨⟨Z463,(R (R Z4749 u8 8) u72 72),Z463,Z463⟩,⟨(R u91 Z1381 91),Z5460,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2266 108),Z6742,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z671,(R (R Z4839 u8 8) u72 72),Z671,Z671⟩,⟨Z1518,Z5643,Z1518,Z1518⟩,⟨(R u80 Z2471 80),(R (R Z6974 u6 6) u70 70),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3284⟩,⟨⟨(R u82 Z932 82),Z5037,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5839,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 Z2712 37),Z7255,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3833,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1206,Z5376,Z1206,Z1206⟩,⟨Z2122,Z6128,Z2122,Z2122⟩,(R u121 Z2936 121)⟩,⟨⟨Z509,(R (R Z4774 u8 8) u72 72),Z509,Z509⟩,⟨(R u27 Z1399 27),Z5499,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2294 37),Z6850,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3194⟩,⟨⟨Z724,(R (R Z4857 u8 8) u72 72),Z724,Z724⟩,⟨Z1549,Z5685,Z1549,Z1549⟩,⟨(R u52 Z2552 52),(R (R Z6995 u6 6) u70 70),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3311⟩,⟨⟨(R u91 Z982 91),Z5089,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1785,Z5869,Z1785,Z1785⟩,⟨Z2797,Z7387,Z2797,Z2797⟩,Z3604⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3876,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1238,Z5404,Z1238,Z1238⟩,⟨(R u108 Z2156 108),Z6536,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4794 u8 8) u72 72),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1446,Z5547,Z1446,Z1446⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R Z6891 u6 6) u70 70),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3211⟩,⟨⟨Z776,(R (R Z4880 u8 8) u72 72),Z776,Z776⟩,⟨(R u91 Z1586 91),Z5741,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2606,(R (R Z7022 u6 6) u70 70),Z2606,Z2606⟩,Z3353⟩,⟨⟨(R u21 Z1043 21),Z5165,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u52 Z1830 52),(R (R Z6030 u6 6) u70 70),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u103 Z2840 103),Z7688,(R u103 Z2840 103),(R u103 Z2840 103)⟩,Z3649⟩⟩,⟨⟨⟨Z300,Z4411,Z300,Z300⟩,⟨Z1307,Z5432,Z1307,Z1307⟩,⟨(R u108 Z2200 108),Z6710,(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R (R Z4811 u8 8) u72 72),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1502,Z5591,Z1502,Z1502⟩,⟨(R Z2406 u39 39),(R (R Z6914 u6 6) u70 70),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3267⟩,⟨⟨(R u82 Z910 82),(R (R Z4896 u8 8) u72 72),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1632 u16 16),Z5769,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u52 Z2658 52),Z7118,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3441⟩,⟨⟨(R u21 Z1097 21),Z5282,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1883 37),(R (R Z6061 u6 6) u70 70),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u52 Z2871 52),Z7770,(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1134 82),Z5315,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u103 (R u101 Z1987 101) 103),(R (R Z6066 u6 6) u70 70),(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R u52 Z2876 52),Z7786,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z4563,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u82 Z1344 82),Z5443,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 Z2253 108),(R (R Z6720 u6 6) u70 70),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3052⟩,⟨⟨(R Z639 u5 5),(R (R Z4823 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1507,Z5598,Z1507,Z1507⟩,⟨Z2438,(R (R Z6922 u6 6) u70 70),Z2438,Z2438⟩,Z3272⟩,⟨⟨(R u82 Z920 82),(R (R Z4901 u8 8) u72 72),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1643,Z5775,Z1643,Z1643⟩,⟨(R u52 Z2663 52),Z7144,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1183,Z5354,Z1183,Z1183⟩,⟨Z2054,(R (R Z6090 u6 6) u70 70),Z2054,Z2054⟩,(R Z2910 u116 116)⟩,⟨⟨Z478,(R (R Z4758 u8 8) u72 72),Z478,Z478⟩,⟨(R u91 Z1387 91),Z5466,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2271 108),Z6759,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3173⟩,⟨⟨(R u80 Z698 80),(R (R Z4846 u8 8) u72 72),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1530,Z5658,Z1530,Z1530⟩,⟨(R u80 Z2477 80),(R (R Z6981 u6 6) u70 70),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3294⟩,⟨⟨(R u27 Z941 27),Z5065,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1734 u38 38),Z5849,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2753,Z7267,Z2753,Z2753⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1216,Z5386,Z1216,Z1216⟩,⟨Z2136,Z6162,Z2136,Z2136⟩,(R u121 Z2941 121)⟩,⟨⟨(R u27 Z531 27),(R (R Z4781 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1404 27),Z5510,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,Z6869,Z2341,Z2341⟩,Z3200⟩,⟨⟨Z744,(R (R Z4863 u8 8) u72 72),Z744,Z744⟩,⟨(R u27 Z1554 27),Z5708,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u82 Z2577 82),(R (R Z7001 u6 6) u70 70),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3317⟩,⟨⟨(R u52 Z1008 52),Z5104,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u103 Z1797 103),(R (R Z5954 u6 6) u70 70),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2804 u102 102) u117 117),Z7650,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3619⟩⟩,⟨⟨⟨Z175,Z3885,Z175,Z175⟩,⟨Z1249,Z5412,Z1249,Z1249⟩,⟨Z2163,Z6590,Z2163,Z2163⟩,(R u121 Z2975 121)⟩,⟨⟨Z593,(R (R Z4799 u8 8) u72 72),Z593,Z593⟩,⟨Z1470,Z5567,Z1470,Z1470⟩,⟨Z2383,(R (R Z6898 u6 6) u70 70),Z2383,Z2383⟩,Z3240⟩,⟨⟨(R u80 Z815 80),(R (R Z4885 u8 8) u72 72),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u91 Z1597 91),Z5749,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2645 u116 116),(R (R Z7029 u6 6) u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3386⟩,⟨⟨(R u21 Z1051 21),Z5180,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u108 Z1846 108),(R (R Z6036 u6 6) u70 70),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2860 52),Z7738,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3746,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1148,Z5319,Z1148,Z1148⟩,⟨(R u103 (R u101 Z1997 101) 103),(R (R Z6070 u6 6) u70 70),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨Z2887,Z7810,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z437 65),Z4667,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1363 27),Z5448,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2258 108),(R (R Z6725 u6 6) u70 70),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R Z3100 u116 116)⟩,⟨⟨(R Z644 u5 5),(R (R Z4827 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1511,Z5604,Z1511,Z1511⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z6927 u6 6) u70 70),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3276⟩,⟨⟨(R u82 Z924 82),Z4969,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u80 Z1648 80),Z5782,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u52 Z2667 52),Z7186,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3514⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3818,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1198 u85 85),Z5366,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u57 Z2070 57),(R (R Z6094 u6 6) u70 70),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z2929 57)⟩,⟨⟨Z488,(R (R Z4763 u8 8) u72 72),Z488,Z488⟩,⟨(R u91 Z1391 91),Z5470,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2275 108),Z6823,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3180⟩,⟨⟨Z704,(R (R Z4850 u8 8) u72 72),Z704,Z704⟩,⟨Z1539,Z5666,Z1539,Z1539⟩,⟨(R u80 Z2481 80),(R (R Z6986 u6 6) u70 70),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3301⟩,⟨⟨(R u91 Z967 91),Z5076,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1759 u97 97) u102 102),Z5853,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R Z2774 u38 38),Z7334,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1225 u8 8),Z5397,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2144 108),Z6454,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z555 91),(R (R Z4785 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1424 91),Z5535,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2350 u38 38),Z6876,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3204⟩,⟨⟨(R u80 Z753 80),(R (R Z4867 u8 8) u72 72),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1565 27),Z5713,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u82 Z2587 82),(R (R Z7007 u6 6) u70 70),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3327⟩,⟨⟨(R u82 Z1018 82),Z5127,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1818,Z5966,Z1818,Z1818⟩,⟨Z2824,Z7657,Z2824,Z2824⟩,Z3635⟩⟩,⟨⟨⟨Z187,(R (R Z4011 u8 8) u72 72),Z187,Z187⟩,⟨(R Z1253 u72 72),Z5420,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2188,Z6622,Z2188,Z2188⟩,(R u121 Z2979 121)⟩,⟨⟨(R u80 Z603 80),(R (R Z4803 u8 8) u72 72),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R Z1494 u85 85),Z5578,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2389,(R (R Z6905 u6 6) u70 70),Z2389,Z2389⟩,Z3259⟩,⟨⟨(R u80 (R Z825 u72 72) 80),(R (R Z4889 u8 8) u72 72),(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1617,Z5754,Z1617,Z1617⟩,⟨(R u52 Z2651 52),(R (R Z7036 u6 6) u70 70),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3417⟩,⟨⟨(R u21 Z1060 21),Z5188,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u108 Z1853 108),(R (R Z6054 u6 6) u70 70),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u52 Z2864 52),Z7745,(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1158,Z5332,Z1158,Z1158⟩,⟨(R u103 Z2009 103),(R (R Z6078 u6 6) u70 70),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2894⟩,⟨⟨(R u65 Z450 65),(R (R Z4740 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1378 91),Z5454,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2263 108),(R (R Z6730 u6 6) u70 70),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4836 u8 8) u72 72),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1515,Z5612,Z1515,Z1515⟩,⟨(R u80 Z2465 80),(R (R Z6971 u6 6) u70 70),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3281⟩,⟨⟨(R u82 Z929 82),Z5014,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1654,Z5787,Z1654,Z1654⟩,⟨(R u52 Z2673 52),Z7249,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3522⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3824,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1202,Z5372,Z1202,Z1202⟩,⟨(R u121 Z2106 121),(R (R Z6100 u6 6) u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2933 121)⟩,⟨⟨Z506,(R (R Z4767 u8 8) u72 72),Z506,Z506⟩,⟨(R u27 Z1396 27),Z5492,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2285 37),Z6842,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3188⟩,⟨⟨(R u80 Z713 80),(R (R Z4854 u8 8) u72 72),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1545,Z5674,Z1545,Z1545⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z6991 u6 6) u70 70),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3306⟩,⟨⟨(R u91 Z977 91),Z5084,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1763 u97 97) u102 102),Z5862,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2790,Z7365,Z2790,Z2790⟩,Z3591⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,⟨Z1232,Z5401,Z1232,Z1232⟩,⟨Z2152,Z6486,Z2152,Z2152⟩,(R u57 Z2950 57)⟩,⟨⟨Z565,(R (R Z4791 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1428 91),Z5544,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2371,(R (R Z6885 u6 6) u70 70),Z2371,Z2371⟩,Z3208⟩,⟨⟨(R u80 Z758 80),(R (R Z4876 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1580 91),Z5736,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2600 52),(R (R Z7013 u6 6) u70 70),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3341⟩,⟨⟨(R u82 Z1029 82),Z5152,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u52 Z1824 52),Z6018,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2831 u39 39),Z7673,(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3642⟩⟩,⟨⟨⟨Z191,Z4383,Z191,Z191⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5428,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2195 u44 44),Z6702,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u108 Z607 108),(R (R Z4808 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1499 u85 85),Z5587,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2398,(R (R Z6909 u6 6) u70 70),Z2398,Z2398⟩,Z3264⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R (R Z4893 u8 8) u72 72),(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R Z1629 u16 16),Z5760,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u52 Z2655 52),Z7108,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3436⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5215,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u108 Z1862 108),(R (R Z6058 u6 6) u70 70),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2868,Z7757,Z2868,Z2868⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1164 21),Z5338,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R Z6082 u6 6) u70 70),(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,Z2901⟩,⟨⟨Z466,(R (R Z4752 u8 8) u72 72),Z466,Z466⟩,⟨(R u91 Z1382 91),Z5461,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2267 108),Z6754,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨Z677,(R (R Z4842 u8 8) u72 72),Z677,Z677⟩,⟨Z1520,Z5648,Z1520,Z1520⟩,⟨(R u108 Z2472 108),(R (R Z6976 u6 6) u70 70),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3285⟩,⟨⟨(R u82 Z933 82),Z5038,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5843,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2714 37),Z7257,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3835,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1208,Z5377,Z1208,Z1208⟩,⟨Z2124,Z6130,Z2124,Z2124⟩,(R u121 Z2937 121)⟩,⟨⟨Z510,(R (R Z4776 u8 8) u72 72),Z510,Z510⟩,⟨(R u27 Z1400 27),Z5503,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2296 37),Z6855,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3195⟩,⟨⟨Z735,(R (R Z4858 u8 8) u72 72),Z735,Z735⟩,⟨Z1550,Z5689,Z1550,Z1550⟩,⟨(R u52 Z2553 52),(R (R Z6996 u6 6) u70 70),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3312⟩,⟨⟨Z985,Z5090,Z985,Z985⟩,⟨(R Z1786 u39 39),Z5870,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2800 u102 102) u117 117),Z7643,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3613⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3879,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1240,Z5405,Z1240,Z1240⟩,⟨(R u108 Z2157 108),Z6538,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z589 u44 44),(R (R Z4795 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1447,Z5548,Z1447,Z1447⟩,⟨(R Z2378 u109 109),(R (R Z6892 u6 6) u70 70),(R Z2378 u109 109),(R Z2378 u109 109)⟩,Z3219⟩,⟨⟨(R u80 Z806 80),(R (R Z4881 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u91 Z1590 91),Z5743,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2639,(R (R Z7024 u6 6) u70 70),Z2639,Z2639⟩,Z3359⟩,⟨⟨(R u21 Z1044 21),Z5171,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1831,(R (R Z6031 u6 6) u70 70),Z1831,Z1831⟩,⟨(R u103 Z2849 103),Z7702,(R u103 Z2849 103),(R u103 Z2849 103)⟩,Z3651⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4415,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1323,Z5433,Z1323,Z1323⟩,⟨(R u108 Z2203 108),(R (R Z6713 u6 6) u70 70),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u108 Z611 108),(R (R Z4812 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1503,Z5593,Z1503,Z1503⟩,⟨(R u103 Z2417 103),(R (R Z6915 u6 6) u70 70),(R u103 Z2417 103),(R u103 Z2417 103)⟩,Z3268⟩,⟨⟨(R u82 Z911 82),(R (R Z4897 u8 8) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1634,Z5770,Z1634,Z1634⟩,⟨(R u52 Z2659 52),Z7131,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3443⟩,⟨⟨(R u21 Z1099 21),Z5293,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1885 37),(R (R Z6062 u6 6) u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u52 Z2872 52),Z7771,(R u52 Z2872 52),(R u52 Z2872 52)⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28048 ok28048)
