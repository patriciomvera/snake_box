import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s36465 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244321) (lf 1071941381092212762) (lf 57349)) (node (lf 6912548903) (lf 8486285986010308657180) (lf 129757137649734) (lf 6912548903)) (node (lf 56630687899719) (lf 8486529190285791756334) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104127639781) (lf 16577691736) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1812111379) (lf 3457383) (lf 1071977668331552800) (lf 1812111379)) (node (lf 61026184060971) (lf 7379472335485979164702) (lf 61026184060971) (lf 61026184060971)) (node (lf 53332287348809) (lf 8412724209487914467392) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007219) (lf 7305649318299359805448) (lf 2007219) (lf 2007219))) (node (node (lf 828750302635278472) (lf 6346436649659320827928) (lf 846770192460939306) (lf 828750302635278472)) (node (lf 2023575) (lf 9297969753449839362088) (lf 2023575) (lf 2023575)) (node (lf 1144036915530088606) (lf 1112477078017802248) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 14020102025499227619388) (lf 9445732839631948070920) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 35736342749209) (lf 9150539907251877609496) (lf 130849266401328) (lf 35736342749209)) (node (lf 139100906021037) (lf 7896017206044386557996) (lf 139100906021037) (lf 139100906021037)) (node (lf 9076843046387410583718) (lf 135804451323940) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304359002361) (lf 1071971070456479764) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1409359877) (lf 3178801) (lf 8560027928508030550048) (lf 1409359877)) (node (lf 57727112224777) (lf 7379562406379015110684) (lf 130855843250264) (lf 57727112224777)) (node (lf 57730333745161) (lf 7896071253637961613364) (lf 57730333745161) (lf 57730333745161)) (node (lf 1648386740367253606) (lf 1153049059969204328) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 83418980732527781374738436) (lf 3375481) (lf 891802890870849572) (lf 83418980732527781374738436)) (node (lf 62125695688745) (lf 9150422816960100646942) (lf 62125695688745) (lf 62125695688745)) (node (lf 103971162662587912732344344) (lf 8412679177889687191624) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389566517) (lf 8560054936911655288840) (lf 8389566517) (lf 8389566517))) (node (node (lf 981886983952621714) (lf 6641602569237720039448) (lf 114360618516522) (lf 981886983952621714)) (node (lf 16711622825) (lf 9150449844055423057960) (lf 16711622825) (lf 16711622825)) (node (lf 141302345375905) (lf 1112516660436992008) (lf 141302345375905) (lf 141302345375905)) (node (lf 139104664395965) (lf 7305631310497920057364) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10805813401) (lf 8855464059666025971736) (lf 936857586761252924) (lf 10805813401)) (node (lf 9298023808193998979228) (lf 7896107278036934131756) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129454227497) (lf 16577593392) (lf 62129454227497) (lf 62129454227497)) (node (lf 141303956250849) (lf 1062977065341222932) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1237127) (lf 3522875) (lf 1044923081459892256) (lf 1237127)) (node (lf 102816082665643) (lf 8265105201110486532124) (lf 1153052360450244718) (lf 102816082665643)) (node (lf 131956429430984) (lf 9372026952319524274228) (lf 131956429430984) (lf 131956429430984)) (node (lf 1144046262788374702) (lf 1062930885046861832) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7822230220957885309074) (lf 3178881) (lf 936857585150640164) (lf 7822230220957885309074)) (node (lf 1466531) (lf 9298194927933650157598) (lf 1466531) (lf 1466531)) (node (lf 121510733455517) (lf 8855401042256591503444) (lf 121510733455517) (lf 121510733455517)) (node (lf 974935) (lf 846751502642413576) (lf 974935) (lf 974935))) (node (node (lf 103914386186389) (lf 7895990173451506008088) (lf 8560289142783976652842) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 8486466136592473571368) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 1112477079225761818) (lf 1876069) (lf 1876069)) (node (lf 141304358887647) (lf 765693306419363860) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15235113123) (lf 7895918118056491204636) (lf 1044938474623008828) (lf 15235113123)) (node (lf 17114325179) (lf 9371954890327439704108) (lf 17114325179) (lf 17114325179)) (node (lf 132506789404873) (lf 120958896988220) (lf 132506789404873) (lf 132506789404873)) (node (lf 3547567) (lf 936838892781600794) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187370117) (lf 3391829) (lf 8781541979780278698016) (lf 110511187370117)) (node (lf 33538124898341) (lf 9298239962830412316700) (lf 1044957174105440350) (lf 33538124898341)) (node (lf 134705007206549) (lf 7896107289032050409536) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419347177) (lf 6051252706886319079432) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7895918115861830975622) (lf 9297861658262689251352) (lf 129753378652196) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 6862972514117985091624) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1576329145255452758) (lf 9298276029010826690656) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 1121531563521933496) (lf 1071971069651173384) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10805829787) (lf 7379562404179991855128) (lf 999907975236206640) (lf 10805829787)) (node (lf 68723839311917) (lf 9150666016837537234984) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443547813) (lf 98417028825120) (lf 16443547813) (lf 16443547813)) (node (lf 70927023808577) (lf 8191201126827155750932) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 99517413531813) (lf 8486258964412544385052) (lf 9445804925813288452156) (lf 99517413531813)) (node (lf 141300197695649) (lf 8265006131814288850990) (lf 141300197695649) (lf 141300197695649)) (node (lf 9150634525732254580904) (lf 1071965574978715718) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3277077) (lf 936857584479551514) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286727) (lf 3227941) (lf 1153042461221715994) (lf 286727)) (node (lf 11342766215) (lf 7896017197248293535772) (lf 1062971571138445382) (lf 11342766215)) (node (lf 12027736550504451858438) (lf 9298194936729743179822) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 132507057823917) (lf 16577822808) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403111059) (lf 3162479) (lf 8781650066171335786528) (lf 10403111059)) (node (lf 11142328850567594852390) (lf 7379481342685233922078) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48934106505241) (lf 9298167925027583557696) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023603) (lf 8191093033839028895752) (lf 2023603) (lf 2023603))) (node (node (lf 1270046982769180699) (lf 7084306412609045069848) (lf 1044928579018031146) (lf 1270046982769180699)) (node (lf 8120639541) (lf 8412553059507934543912) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329633) (lf 1112482575576023048) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224768237) (lf 1071986462813962248) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 53328528777241) (lf 8412679151501408124952) (lf 15839494192) (lf 53328528777241)) (node (lf 106115557073053) (lf 7084387488397454164012) (lf 106115557073053) (lf 106115557073053)) (node (lf 62129454243941) (lf 135805525065764) (lf 62129454243941) (lf 62129454243941)) (node (lf 141304358969585) (lf 129752304910356) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 2483200005) (lf 3309873) (lf 7305676353091263610912) (lf 2483200005)) (node (lf 128105521160357) (lf 8412580074508629049372) (lf 15839494352) (lf 128105521160357)) (node (lf 128107132035271) (lf 9298023803242437673012) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507192090855) (lf 1153052358504087662) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 83418980840616371656237060) (lf 3506553) (lf 999889283538354212) (lf 83418980840616371656237060)) (node (lf 62126769446953) (lf 8855337962174994251806) (lf 62126769446953) (lf 62126769446953)) (node (lf 16846135515) (lf 9298122893429356281928) (lf 16846135515) (lf 16846135515)) (node (lf 16712114405) (lf 846751500763267080) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537319477275) (lf 7822194189957278826520) (lf 129756332113962) (lf 33537319477275)) (node (lf 33539064422427) (lf 8265042157312772997160) (lf 33539064422427) (lf 33539064422427)) (node (lf 9445746397716005126304) (lf 1112519958971924488) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 9445872513900345000124) (lf 8191075026037589147668) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 123708011454621) (lf 9298194924635115274264) (lf 1062958376327626812) (lf 123708011454621)) (node (lf 8523358271) (lf 8855337969871575646252) (lf 8523358271) (lf 8523358271)) (node (lf 66528037642313) (lf 16577691696) (lf 66528037642313) (lf 66528037642313)) (node (lf 9482770506747171700960) (lf 6051252716781923729434) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 936852087323983904) (lf 13356032135)) (node (lf 102816082649251) (lf 8486511165991677591580) (lf 130856648556632) (lf 102816082649251)) (node (lf 14295916691) (lf 9298023806540972556346) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202601) (lf 6051225685288554807304) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 2080579607) (lf 6346382606463792283672) (lf 8560181053094384680996) (lf 2080579607)) (node (lf 93091568025198314593337380) (lf 6862963506918730334248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103322218653) (lf 9150666041026793046100) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023639) (lf 1062952875279745032) (lf 2023639) (lf 2023639))) (node (node (lf 121506840682645) (lf 7084360455804573614104) (lf 891816085010481200) (lf 121506840682645)) (node (lf 35738222026781) (lf 8486511172588747358248) (lf 35738222026781) (lf 35738222026781)) (node (lf 128108474425509) (lf 135803645935642) (lf 128108474425509) (lf 128108474425509)) (node (lf 9445881521099734106334) (lf 846758097833033748) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528894341157) (lf 9150296715071022415900) (lf 999920076172542012) (lf 55528894341157)) (node (lf 1581121) (lf 9298276000423524368428) (lf 1581121) (lf 1581121)) (node (lf 128108608430249) (lf 129754990010428) (lf 128108608430249) (lf 128108608430249)) (node (lf 3227913) (lf 765696604954247194) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7379454317793297612932) (lf 3162463) (lf 1044949473497514016) (lf 7379454317793297612932)) (node (lf 3288703013) (lf 9372080982320913285148) (lf 129757943136360) (lf 3288703013)) (node (lf 52232775721031) (lf 9150485886046581620800) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153054011731837160) (lf 7305631303900850290696) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 48929945329673) (lf 6641539518842936737816) (lf 1044956070835716132) (lf 48929945329673)) (node (lf 1564857) (lf 8486285992607378423848) (lf 1564857) (lf 1564857)) (node (lf 140202833862875) (lf 9150621013826612281444) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523833403) (lf 1044909887320686600) (lf 8523833403) (lf 8523833403))) (node (node (lf 14966595743) (lf 8855301930079440338968) (lf 1153030364848504880) (lf 14966595743)) (node (lf 68723570810909) (lf 9372062974519473537064) (lf 68723570810909) (lf 68723570810909)) (node (lf 57731273252903) (lf 999897534305124384) (lf 57731273252903) (lf 57731273252903)) (node (lf 70926889590897) (lf 936857584076898324) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 125905424130181) (lf 9371702679952213475356) (lf 1044949476047650886) (lf 125905424130181)) (node (lf 1153027620231119008) (lf 7896107279136445759534) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726115) (lf 14765654195) (lf 15906726115) (lf 15906726115)) (node (lf 3490073) (lf 1062958374045925402) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1153051257314738202) (lf 1204357)) (node (lf 11745419399) (lf 9150395794262824747036) (lf 8781695123058330501190) (lf 11745419399)) (node (lf 117661167575174) (lf 8264979113515059462196) (lf 117661167575174) (lf 117661167575174)) (node (lf 1080994218402152620) (lf 135805257089128) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1220629) (lf 3285391) (lf 9445777888822361391136) (lf 1220629)) (node (lf 16040452267) (lf 8264952079822667284510) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332377) (lf 9150666030031676768320) (lf 53332287332377) (lf 53332287332377)) (node (lf 1859795) (lf 9445471630853560107016) (lf 1859795) (lf 1859795))) (node (node (lf 120407194837147) (lf 8264898033328603856920) (lf 8191201138921783656490) (lf 120407194837147)) (node (lf 12953526453) (lf 9297996775047603634216) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490653) (lf 114361222889480) (lf 141302345490653) (lf 141302345490653)) (node (lf 139105067049149) (lf 693635709696950292) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10625756950164884652056) (lf 9371909843336049639448) (lf 129757271015472) (lf 10625756950164884652056)) (node (lf 139100905971885) (lf 7379562415175108132908) (lf 139100905971885) (lf 139100905971885)) (node (lf 66528037642343) (lf 135803646066730) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304358904001) (lf 1044956069761974292) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11074183301) (lf 3522869) (lf 8560054950105794822176) (lf 11074183301)) (node (lf 1044928033423917192) (lf 9298023790048298139676) (lf 129757271949406) (lf 1044928033423917192)) (node (lf 15638012041) (lf 8855446060660679245876) (lf 15638012041) (lf 15638012041)) (node (lf 132507192058031) (lf 666607514862911496) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283283) (lf 3391869) (lf 1153011673150652452) (lf 117110136283283)) (node (lf 11216124835161333678124) (lf 8265105202209998159902) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14967070875) (lf 8486529204579442917448) (lf 14967070875) (lf 14967070875)) (node (lf 16980549845) (lf 120955406254088) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214830101) (lf 8486276976612030644248) (lf 999892582073565226) (lf 2214830101)) (node (lf 103916399583387) (lf 9150485872852442087464) (lf 103916399583387) (lf 103916399583387)) (node (lf 6913040483) (lf 135803645886484) (lf 6913040483) (lf 6913040483)) (node (lf 2089087) (lf 9445453623052120358932) (lf 2089087) (lf 2089087))) (node (node (lf 15101075617) (lf 9298275989428408090648) (lf 120960239239228) (lf 15101075617)) (node (lf 4228243487) (lf 7896161321232462676012) (lf 4228243487) (lf 4228243487)) (node (lf 108807456308923179341512744) (lf 135805256138800) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 9482770504547611443392) (lf 936836693758312474) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 9740061028098481635332) (lf 3522881) (lf 8560136014899087638560) (lf 9740061028098481635332)) (node (lf 1053937981860438178) (lf 9371954881531346681884) (lf 1071978764487606360) (lf 1053937981860438178)) (node (lf 981902380739747986) (lf 8412724206189379584058) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1657395039200722992) (lf 936833394015420424) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 10671562903) (lf 7084252369413516525592) (lf 999913477492162596) (lf 10671562903)) (node (lf 103916265447573) (lf 7895981175048344272936) (lf 103916265447573) (lf 103916265447573)) (node (lf 1135030266232520860) (lf 8855473100950141190230) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 113643749955258445950943288) (lf 990900778800037896) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 990879889489084564) (lf 8412526029114077249560) (lf 999902477677985840) (lf 990879889489084564)) (node (lf 68723570860085) (lf 9371954888128416448552) (lf 68723570860085) (lf 68723570860085)) (node (lf 134706081112293) (lf 98417028497440) (lf 134706081112293) (lf 134706081112293)) (node (lf 9408965512754617893054) (lf 120956211560468) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414891845003001860) (lf 6420223628153316507676) (lf 8560289152679581302844) (lf 88255274414891845003001860)) (node (lf 70922862469153) (lf 7896017207143898185774) (lf 70922862469153) (lf 70922862469153)) (node (lf 136904835899561) (lf 114362498310214) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178765) (lf 129752707235866) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1433759) (lf 3318163) (lf 120957017194528) (lf 1433759)) (node (lf 130303739125925) (lf 7379454321087469649950) (lf 1153052361255551086) (lf 130303739125925)) (node (lf 1108007568553951430) (lf 8486457142587358347328) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153054011597586640) (lf 8191075019440519381000) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 88520954929301) (lf 7822131139562495524888) (lf 8560289139485441769508) (lf 88520954929301)) (node (lf 1564851) (lf 6862999535715749363752) (lf 1564851) (lf 1564851)) (node (lf 140202699612375) (lf 9298276032309361573990) (lf 140202699612375) (lf 140202699612375)) (node (lf 16980598971) (lf 999920072682881032) (lf 16980598971) (lf 16980598971))) (node (node (lf 14966579355) (lf 8265042148516679974936) (lf 127557308317744) (lf 14966579355)) (node (lf 95509714830349899516968988) (lf 7895990184446622285868) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 131407277777095) (lf 806237802793877540) (lf 131407277777095) (lf 131407277777095)) (node (lf 70926889525313) (lf 8560181044298291658772) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 6641602578041397330052) (lf 7379472334386467536924) (lf 120959567331398) (lf 6641602578041397330052)) (node (lf 15369576581) (lf 9150485876150976970798) (lf 15369576581) (lf 15369576581)) (node (lf 16846282987) (lf 127557308932200) (lf 16846282987) (lf 16846282987)) (node (lf 3293467) (lf 999913476821073946) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1335443) (lf 3359023) (lf 7305649331493499338784) (lf 1335443)) (node (lf 57727649128487) (lf 8264979100320919928860) (lf 14765654104) (lf 57727649128487)) (node (lf 1646665) (lf 9150422829054728552500) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 1153057309192093790) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 3441009) (lf 765702102512386084) (lf 46731190542357)) (node (lf 26941189365801) (lf 9297969747952281223198) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526963769417) (lf 9372062987713613070400) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389599349) (lf 936842190108573704) (lf 8389599349) (lf 8389599349))) (node (node (lf 837756402579759250) (lf 9150341748868272947224) (lf 936857585553293354) (lf 837756402579759250)) (node (lf 12953526441) (lf 8265006128515753967656) (lf 12953526441) (lf 12953526441)) (node (lf 141302345490593) (lf 135804451094536) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224653501) (lf 990876590349172756) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805829785) (lf 9150593950447406153752) (lf 1153049056546455600) (lf 10805829785)) (node (lf 9298023808194401697964) (lf 8855301941074556616748) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 66527500754985) (lf 103366105989168) (lf 66527500754985) (lf 66527500754985)) (node (lf 141304224751809) (lf 8560289130689348747284) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 114359947100192) (lf 4764803079)) (node (lf 32438613270563) (lf 8486403079600620503068) (lf 1071984268622545000) (lf 32438613270563)) (node (lf 132506252353737) (lf 8855473082258443518004) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773485231) (lf 666607517547266056) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136316053) (lf 3383707) (lf 8191201135623248773156) (lf 117110136316053)) (node (lf 417827) (lf 9298167906335885885470) (lf 417827) (lf 417827)) (node (lf 123709890978005) (lf 9150620998433449492552) (lf 123709890978005) (lf 123709890978005)) (node (lf 16443416757) (lf 1071931485487235080) (lf 16443416757) (lf 16443416757))) (node (node (lf 10478020867438799962132) (lf 9371720692151699734552) (lf 1153014971685863466) (lf 10478020867438799962132)) (node (lf 7010609527555859234970) (lf 8855392010868080934952) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15772475619) (lf 1112516661242298388) (lf 15772475619) (lf 15772475619)) (node (lf 115457138711704186634616894) (lf 990882087907393556) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11208532131) (lf 6346391615862070296604) (lf 1071971073140834364) (lf 11208532131)) (node (lf 12953575583) (lf 9150548925446248644652) (lf 12953575583) (lf 12953575583)) (node (lf 136904835916005) (lf 140749501890608) (lf 136904835916005) (lf 136904835916005)) (node (lf 3219847) (lf 8560009910810986151962) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205152083657170950) (lf 3227975) (lf 990900780410650656) (lf 9740205152083657170950)) (node (lf 1417261) (lf 8855473069064303984668) (lf 1153049056546455640) (lf 1417261)) (node (lf 121510330785941) (lf 8486529196882861523002) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507192107217) (lf 8559982879317617229832) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429642899) (lf 8264843990133075312664) (lf 1153035864823037988) (lf 14429642899)) (node (lf 134702859460757) (lf 8855211866882985787432) (lf 134702859460757) (lf 134702859460757)) (node (lf 69825498701911) (lf 8855473106447699329120) (lf 69825498701911) (lf 69825498701911)) (node (lf 141303956185273) (lf 120960238813192) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302559) (lf 8412553050711841521688) (lf 1153024867290284080) (lf 1302559)) (node (lf 35738221977645) (lf 9298185926231953539112) (lf 35738221977645) (lf 35738221977645)) (node (lf 15638241445) (lf 114359947124768) (lf 15638241445) (lf 15638241445)) (node (lf 70927023841377) (lf 1153002877057630228) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 125905424130211) (lf 7822176177757792567324) (lf 1062977068025577532) (lf 125905424130211)) (node (lf 106115691421857) (lf 8412553062806469427246) (lf 106115691421857) (lf 106115691421857)) (node (lf 136904835670185) (lf 135804451602502) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293453) (lf 990895282449776666) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1712289) (lf 3391845) (lf 1153009474127724576) (lf 1712289)) (node (lf 129753983303844) (lf 8855193846986918133790) (lf 1071986468585324638) (lf 129753983303844)) (node (lf 9076798001593970114710) (lf 8855401031261475225664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 9445453616455050592264) (lf 2023669) (lf 2023669))) (node (node (lf 6789122479188201341064) (lf 8486213926217247342616) (lf 8781695104366632828964) (lf 6789122479188201341064)) (node (lf 1564823) (lf 8264952085320225423400) (lf 1564823) (lf 1564823)) (node (lf 1144037465621479638) (lf 9372081032898448162936) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16846250171) (lf 1153042460013756424) (lf 16846250171) (lf 16846250171))) (node (node (lf 1318945) (lf 9371846792941266337816) (lf 14764671024) (lf 1318945)) (node (lf 103916399665325) (lf 9150368781461153497132) (lf 103916399665325) (lf 103916399665325)) (node (lf 127008828350631) (lf 135803646017572) (lf 127008828350631) (lf 127008828350631)) (node (lf 70926620958785) (lf 120960238911508) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8412526040113556504708) (lf 9297933718055750565916) (lf 1071965570348023878) (lf 8412526040113556504708)) (node (lf 15302459524) (lf 9298122879135705120814) (lf 15302459524) (lf 15302459524)) (node (lf 9224444023324234498218) (lf 130855843815534) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3440927) (lf 1153035864151949338) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3277089) (lf 1153006175592841242) (lf 155653)) (node (lf 6912598055) (lf 8855220867485170778140) (lf 1071977670881689670) (lf 6912598055)) (node (lf 1468229559387750471) (lf 9150611976940543574062) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 130307900350637) (lf 127555362160728) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10134659219) (lf 3539303) (lf 1153042461624369184) (lf 10134659219)) (node (lf 11142328842871013457958) (lf 7895981169550786134046) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 66526963769431) (lf 8486511185782886891584) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056439) (lf 936838891573641224) (lf 2056439) (lf 2056439))) (node (node (lf 828750302635262088) (lf 6420223625954293252120) (lf 114360618188842) (lf 828750302635262088)) (node (lf 9076653869361316282518) (lf 7084387486198430908456) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1843297) (lf 806234502379896840) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227619388) (lf 1062977064535916552) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 53328528793625) (lf 9298113859841822457880) (lf 140746079010864) (lf 53328528793625)) (node (lf 139100906021021) (lf 8264952087519248678956) (lf 139100906021021) (lf 139100906021021)) (node (lf 9076870068535266164902) (lf 1044933530847346724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304359002353) (lf 1153035863749296148) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 2483101701) (lf 3211569) (lf 1062939682750627872) (lf 2483101701)) (node (lf 57727649128457) (lf 7822284264148849655836) (lf 140751448047704) (lf 57727649128457)) (node (lf 14027399367) (lf 8265006135112823734324) (lf 14027399367) (lf 14027399367)) (node (lf 1648379043718676526) (lf 1153057309863182440) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 83418980840616371656237074) (lf 3408249) (lf 114360215535652) (lf 83418980840616371656237074)) (node (lf 62126769446959) (lf 9297996769550045495326) (lf 62126769446959) (lf 62126769446959)) (node (lf 103972048137830297449857048) (lf 8486466154184659615816) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7852564565) (lf 1062942979674947592) (lf 7852564565) (lf 7852564565))) (node (node (lf 1286173) (lf 6862963498122637312024) (lf 120960239091754) (lf 1286173)) (node (lf 16711622809) (lf 9298023796645367906344) (lf 16711622809) (lf 16711622809)) (node (lf 1153045214564942032) (lf 129754385678344) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 139104127525053) (lf 936836693355659284) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 106113677893785) (lf 9150611964845915668504) (lf 990900782289698876) (lf 106113677893785)) (node (lf 4362592315) (lf 8265042159511796252716) (lf 4362592315) (lf 4362592315)) (node (lf 66527500738633) (lf 12013207600) (lf 66527500738633) (lf 66527500738633)) (node (lf 141303956250817) (lf 8781695095570539806740) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1368199) (lf 3277117) (lf 129753109889056) (lf 1368199)) (node (lf 129204361732267) (lf 9298122869240100470812) (lf 122060555403352) (lf 129204361732267)) (node (lf 5839167571) (lf 7896071256936496496698) (lf 5839167571) (lf 5839167571)) (node (lf 1144046262788341934) (lf 8781316786604770230280) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7822230218758660702340) (lf 3277185) (lf 891802892078989348) (lf 7822230218758660702340)) (node (lf 1466515) (lf 9298275992726942973982) (lf 1466515) (lf 1466515)) (node (lf 139103053766813) (lf 9150548947436481200212) (lf 139103053766813) (lf 139103053766813)) (node (lf 2040055) (lf 990895281241817096) (lf 2040055) (lf 2040055))) (node (node (lf 121506572230805) (lf 8855220865286147522584) (lf 9445732858323645743146) (lf 121506572230805)) (node (lf 1548349) (lf 8855401018067335692328) (lf 1548349) (lf 1548349)) (node (lf 13134604255219359170596) (lf 846775146571595802) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 141304358887615) (lf 990885386442326036) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8338730055520019054755) (lf 8264852999531353325596) (lf 129754989264956) (lf 8338730055520019054755)) (node (lf 12819226783) (lf 9150666019036560490540) (lf 12819226783) (lf 12819226783)) (node (lf 132506789404841) (lf 135804451520572) (lf 132506789404841) (lf 132506789404841)) (node (lf 3383707) (lf 738675007189975066) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11342651529) (lf 3539287) (lf 114359947427872) (lf 11342651529)) (node (lf 3020251173) (lf 9372026939125384740892) (lf 129757272047710) (lf 3020251173)) (node (lf 16443416725) (lf 8265042170506912530496) (lf 16443416725) (lf 16443416725)) (node (lf 132507057856721) (lf 6272613635771236352008) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1253401) (lf 9371648634557661675544) (lf 1071946878650351652) (lf 1253401)) (node (lf 9002857884217955877012) (lf 7084333443002902364200) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1576312652513853470) (lf 9372063005305799114848) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 1153058410315186360) (lf 1153035862943989768) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606352326811) (lf 7822284261949826400280) (lf 1044943972181000240) (lf 122606352326811)) (node (lf 68723839311901) (lf 9298239969427482083368) (lf 68723839311901) (lf 68723839311901)) (node (lf 9003074085041039229092) (lf 135800424169504) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70927023743073) (lf 1062952876085051412) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 95119098552453) (lf 8855193845887406506012) (lf 114362497564742) (lf 95119098552453)) (node (lf 869299194305118368) (lf 8486367060699206123566) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9150666052579047833768) (lf 1153057307581481030) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3293461) (lf 891797394520850458) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286739) (lf 3260709) (lf 8781650062872800903194) (lf 286739)) (node (lf 15503532199) (lf 8264952078723155656732) (lf 8781650087062056714310) (lf 15503532199)) (node (lf 127008023060679) (lf 9372026949020989390894) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091565) (lf 130853897093208) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161207443) (lf 3211631) (lf 9445732852826087604256) (lf 14161207443)) (node (lf 11745452199) (lf 8264925058224903012382) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882073) (lf 9371954901322555981888) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056419) (lf 8560027915313891016712) (lf 2056419) (lf 2056419))) (node (node (lf 1270046982634954770) (lf 7379454317788934766616) (lf 129753780977706) (lf 1270046982634954770)) (node (lf 4362543129) (lf 8486340035802906968104) (lf 4362543129) (lf 4362543129)) (node (lf 70925010280481) (lf 98415417884680) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304224768221) (lf 1153051256106778632) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 53330676293661) (lf 8855401009271242670104) (lf 130856648556592) (lf 53330676293661)) (node (lf 139101174472877) (lf 8264979109117012951084) (lf 139101174472877) (lf 139101174472877)) (node (lf 66527500755045) (lf 98417699586090) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304358969569) (lf 1071938082557329428) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 10000343173) (lf 3375413) (lf 936842191719186464) (lf 10000343173)) (node (lf 128104447385737) (lf 8486367050803601473564) (lf 130856649359470) (lf 128104447385737)) (node (lf 128106595147913) (lf 7896107282434980642868) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203907735787) (lf 5682263782215928414216) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516071190675) (lf 3539321) (lf 1044925280483147812) (lf 99516071190675)) (node (lf 11215908654132681343016) (lf 9298059819944828796958) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832853147) (lf 9150593976835685220424) (lf 14832853147) (lf 14832853147)) (node (lf 16712114389) (lf 891787497708060680) (lf 16712114389) (lf 16712114389))) (node (node (lf 1946378261) (lf 7895981166252251250712) (lf 1071971071932874794) (lf 1946378261)) (node (lf 94905178124558541550665770) (lf 8412616109902717845544) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1153045214564843680) (lf 1153057303420731400) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9445872513899808129212) (lf 8560009907512451268628) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12953329817) (lf 9150666008041444212760) (lf 8781541995173441486908) (lf 12953329817)) (node (lf 4228341807) (lf 9150485875051465343020) (lf 4228341807) (lf 4228341807)) (node (lf 66528037642281) (lf 122057803939888) (lf 66528037642281) (lf 66528037642281)) (node (lf 9482770506747171700928) (lf 6272613645666841002010) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1122313) (lf 3408193) (lf 846764696781946912) (lf 1122313)) (node (lf 129204361715875) (lf 8855446047466539712540) (lf 140752253354072) (lf 129204361715875)) (node (lf 14698602707) (lf 8265042167208377647162) (lf 14698602707) (lf 14698602707)) (node (lf 62129856913457) (lf 693629112627183624) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5838675991) (lf 6420169582758764707864) (lf 1062958374717014052) (lf 5838675991)) (node (lf 93091568025198314593337364) (lf 7084324435803647606824) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 139103053717661) (lf 9372026969911710318676) (lf 139103053717661) (lf 139103053717661)) (node (lf 2039929) (lf 8781496930589865377800) (lf 2039929) (lf 2039929))) (node (node (lf 121508719763613) (lf 7379508360984463310872) (lf 114361826246704) (lf 121508719763613)) (node (lf 68723839311931) (lf 8855446054063609479208) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676963) (lf 1112479278651703328) (lf 15906676963) (lf 15906676963)) (node (lf 9445881521099734106302) (lf 891794094777827348) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88253503491431971867082756) (lf 9297870667660967264284) (lf 1044956072446328892) (lf 88253503491431971867082756)) (node (lf 35738221944865) (lf 9372062976718496792620) (lf 35738221944865) (lf 35738221944865)) (node (lf 136905372803301) (lf 135805525262396) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260681) (lf 114359544447002) (lf 3260681) (lf 3260681)))) (node (node (node (lf 147337511141380) (lf 3211615) (lf 129756332032032) (lf 147337511141380)) (node (lf 4094042157) (lf 6346436652957855711262) (lf 1153049062720667752) (lf 4094042157)) (node (lf 103367511432038939215151126) (lf 9298059838636526469184) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367919587536) (lf 936836692550352904) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 48930482233353) (lf 6862900447727854010392) (lf 129757137371172) (lf 48930482233353)) (node (lf 1515687) (lf 9150368779262130241576) (lf 1515687) (lf 1515687)) (node (lf 140202833862871) (lf 9150666049822886068324) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114833147) (lf 129751499603976) (lf 17114833147) (lf 17114833147))) (node (node (lf 122608365609119) (lf 9298023787849274884120) (lf 13959364656) (lf 122608365609119)) (node (lf 68723570745373) (lf 9372080988917983051816) (lf 68723570745373) (lf 68723570745373)) (node (lf 108203214782563847118798886) (lf 1044933530578911264) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70926889590881) (lf 891794095985967124) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 99517413499013) (lf 6641602571436743295004) (lf 129756332343366) (lf 99517413499013)) (node (lf 1153027620096901280) (lf 8265042160611307880494) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 16846266603) (lf 16577691856) (lf 16846266603) (lf 16846266603)) (node (lf 3162395) (lf 8781541976481743814682) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 6272631663363885400096) (lf 1335429)) (node (lf 15503581351) (lf 9297969746852769595420) (lf 9445777909713082318918) (lf 15503581351)) (node (lf 126457260597382) (lf 8412553066105004310580) (lf 126457260597382) (lf 126457260597382)) (node (lf 1135039063399415980) (lf 15839494323) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 29138736029715) (lf 3309935) (lf 1071986464424575008) (lf 29138736029715)) (node (lf 16040452263) (lf 8412526032412612132894) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865737) (lf 9298239982621621616704) (lf 66526426865737) (lf 66526426865737)) (node (lf 1859763) (lf 765686706665242632) (lf 1859763) (lf 1859763))) (node (node (lf 120409073885339) (lf 8412471985918548705304) (lf 8560136020396645777450) (lf 120409073885339)) (node (lf 12416622761) (lf 7379562412976084877352) (lf 12416622761) (lf 12416622761)) (node (lf 123710025212065) (lf 135803645788168) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224719085) (lf 7305604288900155785236) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10625756967207516225564) (lf 8412724187497681911832) (lf 1071978764487606320) (lf 10625756967207516225564)) (node (lf 139100905971869) (lf 7822284272944942678060) (lf 139100905971869) (lf 139100905971869)) (node (lf 62129454243913) (lf 135804451373098) (lf 62129454243913) (lf 62129454243913)) (node (lf 141304358772929) (lf 129757137240084) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1220741) (lf 3359031) (lf 1062942981285560352) (lf 1220741)) (node (lf 1044936279962468488) (lf 7822320292945868685340) (lf 1071978771064406110) (lf 1044936279962468488)) (node (lf 1044949476249747592) (lf 9150593965840568942644) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 140203907735727) (lf 6936642379230459625480) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516339658901) (lf 3416479) (lf 936852087592419364) (lf 99516339658901)) (node (lf 11216124835161333661736) (lf 9150548917749667250206) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14698569883) (lf 8855464086054305038408) (lf 14698569883) (lf 14698569883)) (node (lf 16980549813) (lf 999873890375565320) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537319477269) (lf 8855211858086892765208) (lf 1044928579018358826) (lf 33537319477269)) (node (lf 138001394393259) (lf 9298059825442386935848) (lf 138001394393259) (lf 138001394393259)) (node (lf 15504023779) (lf 98416223518740) (lf 15504023779) (lf 15504023779)) (node (lf 70927023726687) (lf 738671705970737172) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8265006124671624773784) (lf 9372062965723380514840) (lf 999913479102775356) (lf 8265006124671624773784)) (node (lf 8523341855) (lf 8265096202707324796972) (lf 8523341855) (lf 8523341855)) (node (lf 108807751488355205487591464) (lf 15839158320) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 9482761497348356702400) (lf 720660608680460314) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 9740205143286557491204) (lf 3547567) (lf 1062952876890357792) (lf 9740205143286557491204)) (node (lf 1053944579064430763) (lf 8486529180390187106332) (lf 1153043558988234840) (lf 1053944579064430763)) (node (lf 1744981) (lf 8486511182484352008250) (lf 1744981) (lf 1744981)) (node (lf 13577380161132323209264) (lf 693629115311538184) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10268893319) (lf 7379400274593406222360) (lf 1044949473765949476) (lf 10268893319)) (node (lf 101716973625493) (lf 8264916056523206393896) (lf 101716973625493) (lf 101716973625493)) (node (lf 1135028616763703452) (lf 9150621006130030886998) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 113643749955258445950812216) (lf 1062958372837965832) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 990895282853224602) (lf 8486313005409049673752) (lf 1044938474622779440) (lf 990895282853224602)) (node (lf 33539064438813) (lf 8486529186987256873000) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906709733) (lf 135800423841824) (lf 15906709733) (lf 15906709733)) (node (lf 2105473) (lf 1044916484390125588) (lf 2105473) (lf 2105473))) (node (node (lf 88255274414894044026257412) (lf 6641584557038233780252) (lf 1062971570467356732) (lf 88255274414894044026257412)) (node (lf 96718788228421268288241712) (lf 8264952088618760306734) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136905372803273) (lf 135803646296134) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195149) (lf 1153006175592513562) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11678236806) (lf 3342687) (lf 1044923081460219936) (lf 11678236806)) (node (lf 130304812884139) (lf 8264898036627138740254) (lf 1062977070307278942) (lf 130304812884139)) (node (lf 1108007568553951382) (lf 8855392024062220468288) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007733) (lf 8560009900915381501960) (lf 1007733) (lf 1007733))) (node (node (lf 84122774184073) (lf 7895918115857467949080) (lf 1062971568856743972) (lf 84122774184073)) (node (lf 1466535) (lf 7084360464600666636328) (lf 1466535) (lf 1466535)) (node (lf 122610245099679) (lf 9298276037806919712880) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114816747) (lf 1044956068956667912) (lf 17114816747) (lf 17114816747))) (node (node (lf 14966579351) (lf 8855337958876459368472) (lf 15839395888) (lf 14966579351)) (node (lf 106115557187757) (lf 8264925065921484406828) (lf 106115557187757) (lf 106115557187757)) (node (lf 131407277777063) (lf 98417296932900) (lf 131407277777063) (lf 131407277777063)) (node (lf 70926889394241) (lf 1062958373643272212) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8412526040113757855906) (lf 8264916049926136627228) (lf 999907975236354118) (lf 8412526040113757855906)) (node (lf 15369674885) (lf 9298059828740921819182) (lf 15369674885) (lf 15369674885)) (node (lf 16040943787) (lf 135805256990824) (lf 16040943787) (lf 16040943787)) (node (lf 3326235) (lf 1044949473094860826) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 89070240841860) (lf 3440943) (lf 936838893184253984) (lf 89070240841860)) (node (lf 26940786647049) (lf 8486340029205837201436) (lf 122059750096984) (lf 26940786647049)) (node (lf 57730333745223) (lf 9297996781644673400884) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826572574823) (lf 129757942800488) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46732801155093) (lf 3457393) (lf 990885387516067876) (lf 46732801155093)) (node (lf 35737416622125) (lf 8264979101420431556638) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287234073) (lf 9372081002112122585152) (lf 53332287234073) (lf 53332287234073)) (node (lf 8121131109) (lf 765686709349597192) (lf 8121131109) (lf 8121131109))) (node (node (lf 981871590655615122) (lf 9297915701458217795608) (lf 891806190613872682) (lf 981871590655615122)) (node (lf 12953526425) (lf 8412580081105698816040) (lf 12953526425) (lf 12953526425)) (node (lf 141302345474257) (lf 999897532694511624) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224522429) (lf 1062934184387100692) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12953329823) (lf 9298167903037351002136) (lf 130857722298416) (lf 12953329823)) (node (lf 9298023808194401697948) (lf 9150449846254446313516) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 57731273269289) (lf 135802302988336) (lf 57731273269289) (lf 57731273269289)) (node (lf 141304224686305) (lf 1062971567783002132) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1122439) (lf 3522871) (lf 87966836195360) (lf 1122439)) (node (lf 1342097980676988962) (lf 8855337961075482624028) (lf 1153049061915361384) (lf 1342097980676988962)) (node (lf 15101206729) (lf 9150620987438333214772) (lf 15101206729) (lf 15101206729)) (node (lf 140203773452463) (lf 990873291008933896) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136348821) (lf 3408255) (lf 8560136017098110894116) (lf 117110136348821)) (node (lf 417811) (lf 8486529181489698734110) (lf 417811) (lf 417811)) (node (lf 139103322218715) (lf 9150666034429723279432) (lf 139103322218715) (lf 139103322218715)) (node (lf 991351) (lf 1152996279987863560) (lf 991351) (lf 991351))) (node (node (lf 88521223397525) (lf 6862972505321892069400) (lf 999920074964582442) (lf 88521223397525)) (node (lf 9224227824150620029098) (lf 9150539916047970631720) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15504007331) (lf 129754385776660) (lf 15504007331) (lf 15504007331)) (node (lf 141304358985967) (lf 8560027921910960783380) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 11476967587) (lf 6641539521041959993372) (lf 1153035866433650748) (lf 11476967587)) (node (lf 17114341567) (lf 9371909854331165917228) (lf 17114341567) (lf 17114341567)) (node (lf 128108608659657) (lf 140754065293360) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227907) (lf 1062937483324686362) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205152083657170948) (lf 3260743) (lf 8191246169420499304480) (lf 9740205152083657170948)) (node (lf 26941055131685) (lf 9150620974244193681436) (lf 130857722298456) (lf 26941055131685)) (node (lf 14295916693) (lf 9150611983537613340730) (lf 14295916693) (lf 14295916693)) (node (lf 141303419363561) (lf 1062934183581794312) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671546503) (lf 8486204919017992585240) (lf 120957285629988) (lf 10671546503)) (node (lf 6936804533563976614036) (lf 9150359772062875484200) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332690001951) (lf 9150666047623862812768) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153058410315284712) (lf 999913475613114376) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 52229017165851) (lf 8486340027006813945880) (lf 114362497417264) (lf 52229017165851)) (node (lf 35738221977629) (lf 8855473075661373751336) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443613413) (lf 114361223086112) (lf 16443613413) (lf 16443613413)) (node (lf 70927023841345) (lf 936852086518677524) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 99517413499043) (lf 7895963154052764991516) (lf 9445777904215524180028) (lf 99517413499043)) (node (lf 141300197744829) (lf 9150422825756193669166) (lf 141300197744829) (lf 141300197744829)) (node (lf 9150666052579048063176) (lf 999907980940656710) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178773) (lf 8191201130125690634266) (lf 3178773) (lf 3178773)))) (node (node (node (lf 14027071625) (lf 3359079) (lf 999920074293493792) (lf 14027071625)) (node (lf 129754989961386) (lf 9150341752166807830558) (lf 1153051261878141022) (lf 129754989961386)) (node (lf 53332287348821) (lf 9150548936441364922432) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056437) (lf 6272631650169745866760) (lf 2056437) (lf 2056437))) (node (node (lf 720660063086346376) (lf 8855148807692109463576) (lf 9445777891021384646692) (lf 720660063086346376)) (node (lf 2023615) (lf 8486313014205142695976) (lf 2023615) (lf 2023615)) (node (lf 1008928926708973726) (lf 806229004821676040) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 16846119099) (lf 8560289124092278980616) (lf 16846119099) (lf 16846119099))) (node (node (lf 18144022470681) (lf 7896161310237346398232) (lf 122052099637296) (lf 18144022470681)) (node (lf 103916399665309) (lf 6862999537914772619308) (lf 103916399665309) (lf 103916399665309)) (node (lf 131407143297191) (lf 98417297260580) (lf 131407143297191) (lf 131407143297191)) (node (lf 70926084087873) (lf 999913476418420756) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 8412526040113757855876) (lf 6862972507520915324956) (lf 1153030364848652358) (lf 8412526040113757855876)) (node (lf 125358554284164) (lf 8486511175887282241582) (lf 125358554284164) (lf 125358554284164)) (node (lf 132507057873125) (lf 135805659644014) (lf 132507057873125) (lf 132507057873125)) (node (lf 3490079) (lf 120956614541338) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 286725) (lf 3178789) (lf 1044956070164627482) (lf 286725)) (node (lf 11342766243) (lf 6862999529118679597084) (lf 1153042464174506054) (lf 11342766243)) (node (lf 1468220762355195910) (lf 8855473078959908634670) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 139104127639725) (lf 135805256138840) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10403094675) (lf 3228009) (lf 8560289137286418513952) (lf 10403094675)) (node (lf 11142328850567662002218) (lf 8264916051025648255006) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 53332287348761) (lf 8855446067257749012544) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023651) (lf 738665111585325064) (lf 2023651) (lf 2023651))) (node (node (lf 32437673631771) (lf 6641584554839210524696) (lf 93464394334250) (lf 32437673631771)) (node (lf 1515577) (lf 7379535391378320605224) (lf 1515577) (lf 1515577)) (node (lf 70925010329689) (lf 1112479277041090568) (lf 70925010329689) (lf 70925010329689)) (node (lf 1711438235534573628) (lf 8781695088973470040072) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 53330676293663) (lf 9371900836136794882072) (lf 122060555403312) (lf 53330676293663)) (node (lf 106115557138605) (lf 8855247897879028072492) (lf 106115557138605) (lf 106115557138605)) (node (lf 9076870067985174806694) (lf 1112516662316040228) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304359002337) (lf 120956211888148) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 172037) (lf 3244337) (lf 8781388857392947822624) (lf 172037)) (node (lf 92919941079177) (lf 7896071240443822080028) (lf 122060556337246) (lf 92919941079177)) (node (lf 15638012103) (lf 8486367063997741006900) (lf 15638012103) (lf 15638012103)) (node (lf 1648386740367253550) (lf 130857722863726) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 83418980840614172431630340) (lf 3424633) (lf 90165859450916) (lf 83418980840614172431630340)) (node (lf 35737416605737) (lf 7379562407478526738462) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967087323) (lf 8855401035659521736776) (lf 14967087323) (lf 14967087323)) (node (lf 7852564533) (lf 8781415865796572561416) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143888236565) (lf 7084324427007554584600) (lf 999913477894815786) (lf 18143888236565)) (node (lf 9150449853405299277976) (lf 9371810772940340330536) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1013431976714698912) (lf 135805524836360) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9445872513900345131228) (lf 720657310145576980) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12953329821) (lf 8855473066865280729112) (lf 8191246184813662093372) (lf 12953329821)) (node (lf 4362592303) (lf 8412616112101741101100) (lf 4362592303) (lf 4362592303)) (node (lf 66527500738601) (lf 16576610352) (lf 66527500738601) (lf 66527500738601)) (node (lf 141303956119745) (lf 1071986463619268628) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1630343) (lf 3309885) (lf 1071944679626768416) (lf 1630343)) (node (lf 102815948431523) (lf 9371909845535072895004) (lf 127558113624152) (lf 102815948431523)) (node (lf 14430150867) (lf 8265006138411358617658) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696983726) (lf 9445399573259522048008) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230220957683957892) (lf 5829873772398985314328) (lf 990900780679086116) (lf 7822230220957683957892)) (node (lf 1482805) (lf 6420241649148895789096) (lf 1482805) (lf 1482805)) (node (lf 139103322218709) (lf 9150593983432754987092) (lf 139103322218709) (lf 139103322218709)) (node (lf 2089207) (lf 8191201120230085984264) (lf 2089207) (lf 2089207))) (node (node (lf 121508719730843) (lf 9150368770466037219352) (lf 1062977066817617962) (lf 121508719730843)) (node (lf 35738222026805) (lf 9150548923247225389096) (lf 35738222026805) (lf 35738222026805)) (node (lf 130307766132963) (lf 846761400327438362) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358756543) (lf 8560054943508725055508) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1351717) (lf 8412426952121298173980) (lf 1071960072789884988) (lf 1351717)) (node (lf 17114325167) (lf 9298239971626505338924) (lf 17114325167) (lf 17114325167)) (node (lf 136904835915977) (lf 999902483382517820) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178761) (lf 8560027925209495666714) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13490135177) (lf 3227993) (lf 120960239009824) (lf 13490135177)) (node (lf 4094009387) (lf 9298275991627431346204) (lf 1071978771869712478) (lf 4094009387)) (node (lf 1098999269653364884) (lf 8486403099391829803072) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419347153) (lf 720650710391455752) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 18143619751945) (lf 6198817661073102192664) (lf 1153011673150980132) (lf 18143619751945)) (node (lf 93696104730989123072213014) (lf 8264925063722461151272) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1576329145255452702) (lf 9372081019704308629600) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 8523849851) (lf 120955406581768) (lf 8523849851) (lf 8523849851))) (node (node (lf 10805829783) (lf 7896071238244798824472) (lf 129755660206128) (lf 10805829783)) (node (lf 33538661785629) (lf 9372026945722454507560) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892455) (lf 120958292852768) (lf 1892455) (lf 1892455)) (node (lf 70927023743041) (lf 8781496937186935144468) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 125905692598437) (lf 9150341751067296202780) (lf 120960239321158) (lf 125905692598437)) (node (lf 1153027620231151800) (lf 8855301942174068244526) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9150666052578913616040) (lf 13960110168) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375385) (lf 990900780007997466) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1161947396767268868) (lf 3309861) (lf 9445732849527552720922) (lf 1161947396767268868)) (node (lf 11745419427) (lf 8486313007608072929308) (lf 9445732873716808532038) (lf 11745419427)) (node (lf 127008023044231) (lf 7084387492795500675124) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127590573) (lf 140754065293400) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161240211) (lf 3244399) (lf 1062977066146529312) (lf 14161240211)) (node (lf 12819226795) (lf 9150368773764572102686) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332425) (lf 8855464081656258527296) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056403) (lf 1062939681140015112) (lf 2056403) (lf 2056403))) (node (node (lf 87421711769747) (lf 7822176175558769311768) (lf 936852087995072554) (lf 87421711769747)) (node (lf 8120705081) (lf 8855274917277769089064) (lf 8120705081) (lf 8120705081)) (node (lf 1585337444088872992) (lf 135798813229064) (lf 1585337444088872992) (lf 1585337444088872992)) (node (lf 139105067180253) (lf 9445804897225986129928) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 53330676293657) (lf 9150548914451132366872) (lf 140752253354032) (lf 53330676293657)) (node (lf 139101174472861) (lf 8855274919476792344620) (lf 139101174472861) (lf 139101174472861)) (node (lf 57731273498697) (lf 846775147645337642) (lf 57731273498697) (lf 57731273498697)) (node (lf 141304358969537) (lf 1153002877057957908) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 765699903489130528) (lf 11074084997)) (node (lf 828755251310133384) (lf 8855301932278463594524) (lf 140752254009472) (lf 828755251310133384)) (node (lf 15638077641) (lf 9298059832039456702516) (lf 15638077641) (lf 15638077641)) (node (lf 132507192090799) (lf 5903624711100845686792) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626131) (lf 3187075) (lf 129753378324516) (lf 99516339626131)) (node (lf 91882494649641645491191848) (lf 7896161313535881281566) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14967070931) (lf 9298167929425630068808) (lf 14967070931) (lf 14967070931)) (node (lf 16712114357) (lf 114358336487432) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537051025429) (lf 8264916047727113371672) (lf 1153035865225691178) (lf 33537051025429)) (node (lf 105016045559979) (lf 8486403086197690269736) (lf 105016045559979) (lf 105016045559979)) (node (lf 1153045214430625952) (lf 846775146168942612) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 9335178535360133824700) (lf 1062937482922033172) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15100813465) (lf 9298239960631389061144) (lf 9445624781828193304636) (lf 15100813465)) (node (lf 4228341791) (lf 9298059827641410191404) (lf 4228341791) (lf 4228341791)) (node (lf 62129453998121) (lf 135804584968240) (lf 62129453998121) (lf 62129453998121)) (node (lf 9482770506747171569856) (lf 720660605996105754) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 40133852209159) (lf 3440961) (lf 990895282852429856) (lf 40133852209159)) (node (lf 129205167055019) (lf 9150593952646429409308) (lf 1044957166320730200) (lf 129205167055019)) (node (lf 14430134419) (lf 8855337977568157040698) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202545) (lf 6936669400828223897608) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 5838725143) (lf 6641530511643681980440) (lf 114360215863332) (lf 5838725143)) (node (lf 93091568007182266614972436) (lf 7379472340983537303592) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1135030266232520916) (lf 8486511197877514797142) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926621024345) (lf 9445579717244617195528) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 121508719730837) (lf 7896017195049270280216) (lf 103359999082544) (lf 121508719730837)) (node (lf 33539064504365) (lf 9150593959243499175976) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307497681061) (lf 806237802525442080) (lf 130307497681061) (lf 130307497681061)) (node (lf 9445881521099733975230) (lf 114359141793812) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88255274414894044227608610) (lf 9371657643955939688476) (lf 129757137567804) (lf 88255274414894044227608610)) (node (lf 70922862567473) (lf 9372080991117006307372) (lf 70922862567473) (lf 70922862567473)) (node (lf 132506789388489) (lf 1153024870713393212) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293449) (lf 84668301312026) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1302663) (lf 3244383) (lf 1071971071261786144) (lf 1302663)) (node (lf 4094009381) (lf 6641584558137745408030) (lf 130857723199598) (lf 4094009381)) (node (lf 122609976631495) (lf 7896161332227578953792) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153054011731837136) (lf 720650713075810312) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 84628054252200188107210772) (lf 7084261376612771282968) (lf 1071977668599988260) (lf 84628054252200188107210772)) (node (lf 1515671) (lf 9297942731852075089960) (lf 1515671) (lf 1515671)) (node (lf 123710025162911) (lf 9372026978707803340900) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980599019) (lf 1071931485487562760) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671579287) (lf 9371810764144247308312) (lf 14765654064) (lf 10671579287)) (node (lf 95509714830349899919622172) (lf 7084333445201925619756) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 131407277777123) (lf 129754385874976) (lf 131407277777123) (lf 131407277777123)) (node (lf 70926889590849) (lf 990900779605344276) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 125906229502117) (lf 6862963500321660567580) (lf 1071971073811923014) (lf 125906229502117)) (node (lf 15369674953) (lf 8412616113201252728878) (lf 15369674953) (lf 15369674953)) (node (lf 15906726059) (lf 122059750793310) (lf 15906726059) (lf 15906726059)) (node (lf 3195163) (lf 114359544774682) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 738678303040503840) (lf 1204359)) (node (lf 15503515783) (lf 9371756723147742019612) (lf 1153051260267528262) (lf 15503515783)) (node (lf 1035945575462789254) (lf 8486340042399976734772) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1135037413930598572) (lf 16577822940) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 29139004465171) (lf 3342703) (lf 1153051257717391392) (lf 29139004465171)) (node (lf 16040583343) (lf 8486313008707584557086) (lf 16040583343) (lf 16040583343)) (node (lf 48933972287513) (lf 9372026958916594040896) (lf 48933972287513) (lf 48933972287513)) (node (lf 1728691) (lf 6936741458422261956616) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776339) (lf 8486258962213521129496) (lf 1062952877561446442) (lf 102815008776339)) (node (lf 12416622745) (lf 7822284270745919422504) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490641) (lf 98415418212360) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224719069) (lf 936833394820726804) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10625756967207516209176) (lf 8486511163792654336024) (lf 1153043558988234800) (lf 10625756967207516209176)) (node (lf 139100905906333) (lf 7896071249239915102252) (lf 139100905906333) (lf 139100905906333)) (node (lf 62129454243881) (lf 1044933531249999914) (lf 62129454243881) (lf 62129454243881)) (node (lf 141304224751857) (lf 1071977667526246420) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1351813) (lf 3424567) (lf 846764694902800416) (lf 1351813)) (node (lf 1044936279962452104) (lf 8265042150715703230492) (lf 1153043564357222494) (lf 1044936279962452104)) (node (lf 1925339) (lf 9298167918430513791028) (lf 1925339) (lf 1925339)) (node (lf 140203773485287) (lf 7305577260705321746440) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117108525703317) (lf 3539325) (lf 846766895805202468) (lf 117108525703317)) (node (lf 434227) (lf 8412724190796216795166) (lf 434227) (lf 434227)) (node (lf 16846119067) (lf 9150611991234194735176) (lf 16846119067) (lf 16846119067)) (node (lf 16443547861) (lf 1044909887320358920) (lf 16443547861) (lf 16443547861))) (node (node (lf 4093911069) (lf 9150359763266782461976) (lf 129753781305386) (lf 4093911069)) (node (lf 138001394393243) (lf 7896161319033439420456) (lf 138001394393243) (lf 138001394393243)) (node (lf 15772459235) (lf 135799618863124) (lf 15772459235) (lf 15772459235)) (node (lf 115457138711704186634747998) (lf 936838892378947604) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1335331) (lf 9372080980121890029592) (lf 1044949475376562236) (lf 1335331)) (node (lf 12953575611) (lf 9150539918246993887276) (lf 12953575611) (lf 12953575611)) (node (lf 108807751488355205353373736) (lf 16577822768) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162371) (lf 990879889286758426) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205152082650513412) (lf 3162439) (lf 936857584882204704) (lf 9740205152082650513412)) (node (lf 1053944578930204834) (lf 8855464061865049227292) (lf 129757942186072) (lf 1053944578930204834)) (node (lf 12544308436063486623764) (lf 9150593969139103825978) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507192107241) (lf 990876589543866376) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429659287) (lf 7822122132363240767512) (lf 129756332064804) (lf 14429659287)) (node (lf 103915996881045) (lf 8412490009113151242280) (lf 103915996881045) (lf 103915996881045)) (node (lf 1135030266232471708) (lf 9150666042126304673878) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 113643491687329514818043960) (lf 8781541966586139164680) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 990895282651873428) (lf 7896044216647034552344) (lf 129754989035568) (lf 990895282651873428)) (node (lf 68723570860077) (lf 8855464068462118993960) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307766132901) (lf 891811143248035872) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023841401) (lf 129752304582676) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88255274414894044227608580) (lf 7084306414808068325404) (lf 8781650081564498575420) (lf 88255274414894044227608580)) (node (lf 96718788228421268288241696) (lf 8486313017503677579310) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136905372803241) (lf 108863664357446) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244301) (lf 936852086921330714) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1319049) (lf 3440993) (lf 129753110216736) (lf 1319049)) (node (lf 130304812884133) (lf 8412471989217083588638) (lf 8781695136252470034526) (lf 130304812884133)) (node (lf 1108003719927611542) (lf 8265105220901695832128) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007715) (lf 1062937482116726792) (lf 1007715) (lf 1007715))) (node (node (lf 101715631349909) (lf 8264852997332330070040) (lf 9445732855025110859812) (lf 101715631349909)) (node (lf 1466519) (lf 7379508369780556333096) (lf 1466519) (lf 1466519)) (node (lf 140202699612319) (lf 9372063014101892137072) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114816731) (lf 129757137141768) (lf 17114816731) (lf 17114816731))) (node (node (lf 14966841503) (lf 9150485864056349065240) (lf 130855843250224) (lf 14966841503)) (node (lf 106115557187741) (lf 8486285994806401679404) (lf 106115557187741) (lf 106115557187741)) (node (lf 128108608413863) (lf 135800692277284) (lf 128108608413863) (lf 128108608413863)) (node (lf 70926621089889) (lf 8781541973183208931348) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 8412490009117514285188) (lf 8855211860285916020764) (lf 1044943972181147718) (lf 8412490009117514285188)) (node (lf 15302557896) (lf 8265105211006091182126) (lf 15302557896) (lf 15302557896)) (node (lf 15772442795) (lf 15839396019) (lf 15772442795) (lf 15772442795)) (node (lf 3490077) (lf 129756331982874) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1089541) (lf 3457327) (lf 738678305724858400) (lf 1089541)) (node (lf 57727649128485) (lf 8855274910680699322396) (lf 127557308317784) (lf 57727649128485)) (node (lf 48933166964745) (lf 7379562419573154644020) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856897071) (lf 135805525622888) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46732801187861) (lf 3482023) (lf 8560054952304818077732) (lf 46732801187861)) (node (lf 62125695688749) (lf 8412553054010376405022) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526963769369) (lf 8855392028460266979400) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121131061) (lf 990885385637019656) (lf 8121131061) (lf 8121131061))) (node (node (lf 981886983952629915) (lf 9371702677753190219800) (lf 990900781081739306) (lf 981886983952629915)) (node (lf 16711688377) (lf 8486367057400671240232) (lf 16711688377) (lf 16711688377)) (node (lf 123709890896033) (lf 1112511162878771208) (lf 123709890896033) (lf 123709890896033)) (node (lf 139104664527069) (lf 720657307461222420) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15100813471) (lf 9371954879332323426328) (lf 140753327095856) (lf 15100813471)) (node (lf 9298023808194401632412) (lf 9298023798844391161900) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 66528037642341) (lf 108863664209968) (lf 66528037642341) (lf 66528037642341)) (node (lf 141304224686273) (lf 8781650059574266019860) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 120957016866848) (lf 10134560903)) (node (lf 1342104577880981547) (lf 9150485866255372320796) (lf 130857723101294) (lf 1342104577880981547)) (node (lf 16174948553) (lf 9150666023434607001652) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788374758) (lf 8191020976244990836744) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 6641530511650192507012) (lf 3473791) (lf 1062952877158793252) (lf 6641530511650192507012)) (node (lf 1482931) (lf 9150611968144450551838) (lf 1482931) (lf 1482931)) (node (lf 123709890977949) (lf 9372026963314640552008) (lf 123709890977949) (lf 123709890977949)) (node (lf 1040503) (lf 7305757404690416893960) (lf 1040503) (lf 1040503))) (node (node (lf 103914654638235) (lf 7379481339386699038744) (lf 129757137420330) (lf 103914654638235)) (node (lf 9224227824150620029082) (lf 8265105207707556298792) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772442787) (lf 135805524934676) (lf 15772442787) (lf 15772442787)) (node (lf 141304358985951) (lf 1062939681945321492) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15235063971) (lf 6862900449926877265948) (lf 120958896242748) (lf 15235063971)) (node (lf 12819325103) (lf 8855446056262632734764) (lf 12819325103) (lf 12819325103)) (node (lf 128108608659625) (lf 114361827221564) (lf 128108608659625) (lf 128108608659625)) (node (lf 3318163) (lf 8781370839695903424538) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001325703) (lf 3293511) (lf 8560181050895361425440) (lf 92919001325703)) (node (lf 33538393350187) (lf 9298194926834138529820) (lf 140753327095896) (lf 33538393350187)) (node (lf 16443482325) (lf 9150620990736868098106) (lf 16443482325) (lf 16443482325)) (node (lf 132507192074449) (lf 8781343808202534502408) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429708439) (lf 8855139800492854706200) (lf 999889283538681892) (lf 14429708439)) (node (lf 9002857885867424759972) (lf 9297933724652820332584) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701855) (lf 9298240000213807661152) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445854497302812360888) (lf 1044949471886901256) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86441664369572614550798358) (lf 9150422813661565763608) (lf 108857557303344) (lf 86441664369572614550798358)) (node (lf 68723839311925) (lf 9150620980841263448104) (lf 68723839311925) (lf 68723839311925)) (node (lf 134706081079461) (lf 114359947681824) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023808625) (lf 846758099712180244) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 125905692565667) (lf 8264898035527627112476) (lf 1071986466303623228) (lf 125905692565667)) (node (lf 106115557171361) (lf 7379562416274619760686) (lf 106115557171361) (lf 106115557171361)) (node (lf 9150666052579048063144) (lf 1112511167039520838) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195157) (lf 8560136011600552755226) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13959954568) (lf 3408231) (lf 1044956070567280672) (lf 13959954568)) (node (lf 129754989961380) (lf 9297915704756752678942) (lf 9445804944504986124382) (lf 129754989961380)) (node (lf 66526426882133) (lf 9298122889031309770816) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007267) (lf 738665108900970504) (lf 2007267) (lf 2007267))) (node (node (lf 828750302635278484) (lf 9150296712871999160344) (lf 1071986464693010468) (lf 828750302635278484)) (node (lf 1368215) (lf 8855247895680004816936) (lf 1368215) (lf 1368215)) (node (lf 1144037465621479582) (lf 1112473779482869768) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9372081034554964132026) (lf 1062971566977695752) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 35736342749213) (lf 8265096191712208519192) (lf 127550328864816) (lf 35736342749213)) (node (lf 139100906021045) (lf 7084360466799689891884) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076870068535266394310) (lf 135800692604964) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 116061638510497148659695680) (lf 1044949472692207636) (lf 116061638510497148659695680) (lf 116061638510497148659695680))) (node (node (lf 1368103) (lf 7084333436405832597532) (lf 999920076843630662) (lf 1368103)) (node (lf 15302557828) (lf 8855446057362144362542) (lf 15302557828) (lf 15302557828)) (node (lf 139104396091627) (lf 140751448465536) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178785) (lf 1044919782925336602) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 129757137289242) (lf 155655)) (node (lf 11745435815) (lf 7084360458003596869660) (lf 8560289158177139441734) (lf 11745435815)) (node (lf 1468229558448218118) (lf 9150620984139798331438) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 139104396091621) (lf 15839158360) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161191059) (lf 3309929) (lf 1062971568588308512) (lf 14161191059)) (node (lf 11142328850567662002214) (lf 9371720695450234617886) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 66526426882121) (lf 9150593972437638709312) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023635) (lf 990882087102087176) (lf 2023635) (lf 2023635))) (node (node (lf 1270031589472165906) (lf 6862945483724127797272) (lf 120957687955498) (lf 1270031589472165906)) (node (lf 4362543157) (lf 8264979106917989695528) (lf 4362543157) (lf 4362543157)) (node (lf 53332690018337) (lf 806237800914829320) (lf 53332690018337) (lf 53332690018337)) (node (lf 1711438235534524476) (lf 9445777875628221857800) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 35736342732825) (lf 8265105198911463276568) (lf 127558113624112) (lf 35736342732825)) (node (lf 139101174472885) (lf 9297969755648862617644) (lf 139101174472885) (lf 139101174472885)) (node (lf 1908841) (lf 129754385907748) (lf 1908841) (lf 1908841)) (node (lf 141304359002305) (lf 1044916484390453268) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 303109) (lf 3260721) (lf 6936741471616401489952) (lf 303109)) (node (lf 101716168319113) (lf 8265006121918684200988) (lf 127558114476136) (lf 101716168319113)) (node (lf 13490512009) (lf 8855301945472603127860) (lf 13490512009) (lf 13490512009)) (node (lf 13503584177088541540398) (lf 140753327513728) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 83418980840616371454885892) (lf 3449251) (lf 120957285302308) (lf 83418980840616371454885892)) (node (lf 62126769446957) (lf 8265006123018195828766) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832853203) (lf 9150548940839411433544) (lf 14832853203) (lf 14832853203)) (node (lf 16980582645) (lf 9445498652451324379144) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214830107) (lf 7379472332187444281368) (lf 1044949474168602666) (lf 2214830107)) (node (lf 1531963) (lf 7896107275837910876200) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 1071955126732570632) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872513900345131196) (lf 990879888884105236) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15100813469) (lf 9150620972045170425880) (lf 8560181066288524214332) (lf 15100813469)) (node (lf 4362592287) (lf 8486403088396713525292) (lf 4362592287) (lf 4362592287)) (node (lf 57731139051561) (lf 14765416496) (lf 57731139051561) (lf 57731139051561)) (node (lf 141303419248833) (lf 1153051256912085012) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 1153009474127396896) (lf 13355901063)) (node (lf 129205167038635) (lf 8412724189696705167388) (lf 15839494232) (lf 129205167038635)) (node (lf 14698586323) (lf 8855301948771138011194) (lf 14698586323) (lf 14698586323)) (node (lf 1974385) (lf 5903651732698609958920) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957885309060) (lf 6198808653873847435288) (lf 8191246171619522560036) (lf 7822230220957885309060)) (node (lf 33538661720085) (lf 6641602578033813061672) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709890928797) (lf 8855473099850629562452) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023655) (lf 8560136001704948105224) (lf 2023655) (lf 2023655))) (node (node (lf 103914654638229) (lf 6862999526919656341528) (lf 1153051258388480042) (lf 103914654638229)) (node (lf 35738222026797) (lf 8412724196293774934056) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638241507) (lf 114361223036954) (lf 15638241507) (lf 15638241507)) (node (lf 140203773386943) (lf 1062942980480253972) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 55528894308389) (lf 8486213928416270598172) (lf 1153024867290513468) (lf 55528894308389)) (node (lf 17114325151) (lf 9372026947921477763116) (lf 17114325151) (lf 17114325151)) (node (lf 136904835915945) (lf 1112511166368432188) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211529) (lf 936842191316533274) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13490266249) (lf 3277145) (lf 999913477223727136) (lf 13490266249)) (node (lf 33538393350181) (lf 9372062967922403770396) (lf 1153043565162528862) (lf 33538393350181)) (node (lf 1761367) (lf 8855337980866691924032) (lf 1761367) (lf 1761367)) (node (lf 141303419314385) (lf 6936696422425988169736) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 48930482233365) (lf 6346391613663047041048) (lf 999920074561929252) (lf 48930482233365)) (node (lf 1515699) (lf 8412499016312405999656) (lf 1515699) (lf 1515699)) (node (lf 123710025195735) (lf 8855473108646722584676) (lf 123710025195735) (lf 123710025195735)) (node (lf 8389615675) (lf 999873890375893000) (lf 8389615675) (lf 8389615675))) (node (node (lf 12819112095) (lf 8265006119719660945432) (lf 1071965570347876400) (lf 12819112095)) (node (lf 68723570810925) (lf 9298275998224501112872) (lf 68723570810925) (lf 68723570810925)) (node (lf 61029942616135) (lf 135804451291168) (lf 61029942616135) (lf 61029942616135)) (node (lf 70927023611969) (lf 9445579723841686962196) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 125906229469349) (lf 9297915703657241051164) (lf 999913479773864006) (lf 125906229469349)) (node (lf 1153027620231151776) (lf 9150449847353957941294) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040960235) (lf 16577593432) (lf 16040960235) (lf 16040960235)) (node (lf 3408153) (lf 8560181047596826542106) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 1062977065743876122) (lf 1106053)) (node (lf 15503515811) (lf 8855247889082935050268) (lf 1062977068696666182) (lf 15503515811)) (node (lf 126458200129735) (lf 7379535397975390371892) (lf 126458200129735) (lf 126458200129735)) (node (lf 1135039063399416036) (lf 127558114238568) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7748434236364146507923) (lf 3260783) (lf 8781695102167609573408) (lf 7748434236364146507923)) (node (lf 131404458746027) (lf 6862999530218191224862) (lf 131404458746027) (lf 131404458746027)) (node (lf 66526963769429) (lf 8855473088855513284672) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056371) (lf 8781388844198808289288) (lf 2056371) (lf 2056371))) (node (node (lf 102815008792731) (lf 7895963151853741735960) (lf 846770194340085802) (lf 102815008792731)) (node (lf 8120639513) (lf 9150422822457658785832) (lf 8120639513) (lf 8120639513)) (node (lf 123710025212113) (lf 891811141637423112) (lf 123710025212113) (lf 123710025212113)) (node (lf 139105067180221) (lf 5903651739295679725588) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10625612834976808796184) (lf 9298122867041077215256) (lf 1044957166320730160) (lf 10625612834976808796184)) (node (lf 103915996946589) (lf 9297996777246626889772) (lf 103915996946589) (lf 103915996946589)) (node (lf 57731273498665) (lf 114361223168042) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304358904033) (lf 999920073488187412) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1122437) (lf 3506485) (lf 990885387247632416) (lf 1122437)) (node (lf 1044936279962468516) (lf 9150449837458353291292) (lf 1044957173300133982) (lf 1044936279962468516)) (node (lf 14027399305) (lf 8855392017465150701620) (lf 14027399305) (lf 14027399305)) (node (lf 140203907735783) (lf 6272559592575707807752) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108525670547) (lf 3219847) (lf 1071946878650023972) (lf 117108525670547)) (node (lf 11216124826914795126824) (lf 9150539910550412492830) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16846151899) (lf 9371954905720602493000) (lf 16846151899) (lf 16846151899)) (node (lf 16980549861) (lf 74772696662024) (lf 16980549861) (lf 16980549861))) (node (node (lf 4093878299) (lf 8412490000317058220056) (lf 120957688283178) (lf 4093878299)) (node (lf 105016045559963) (lf 8855337967672552390696) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859683) (lf 114361222987796) (lf 1859683) (lf 1859683)) (node (lf 9445872510601273245884) (lf 8781370836397368541204) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 123708011454617) (lf 9372026936926361485336) (lf 114361826476092) (lf 123708011454617)) (node (lf 8523341883) (lf 9371846803936382615596) (lf 8523341883) (lf 8523341883)) (node (lf 66527500509225) (lf 127555362160688) (lf 66527500509225) (lf 66527500509225)) (node (lf 9482770506746634698944) (lf 7305631313796454940698) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 40134926082057) (lf 3473729) (lf 8191201133424225517600) (lf 40134926082057)) (node (lf 837765199746654370) (lf 9298167905236374257692) (lf 129757271015512) (lf 837765199746654370)) (node (lf 14698569875) (lf 9150485882748046737466) (lf 14698569875) (lf 14698569875)) (node (lf 70926084153393) (lf 7305604282303086018568) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10268893331) (lf 6862891440528599253016) (lf 120960239042596) (lf 10268893331)) (node (lf 103916265447589) (lf 7822194198753371848744) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008927827197329564) (lf 9150593984532266614870) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 113643749955258445950943320) (lf 936857583271591944) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 846764701413228692) (lf 8264952076524132401176) (lf 120958896013360) (lf 846764701413228692)) (node (lf 33539064504349) (lf 9298167911833444024360) (lf 33539064504349) (lf 33539064504349)) (node (lf 15369789605) (lf 1112482577186635808) (lf 15369789605) (lf 15369789605)) (node (lf 9445881518900173848766) (lf 81369766428692) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88255274378863047984037892) (lf 6346436651858344083484) (lf 1153042463503417404) (lf 88255274378863047984037892)) (node (lf 70922862567457) (lf 7379508373079091216430) (lf 70922862567457) (lf 70922862567457)) (node (lf 132506789388457) (lf 1153057306910392380) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326217) (lf 120956614213658) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1433735) (lf 3277151) (lf 1153035864554602528) (lf 1433735)) (node (lf 103915460059301) (lf 6862945487022662680606) (lf 140753327849600) (lf 103915460059301)) (node (lf 122609976631447) (lf 8265096213702441074752) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153054011731804368) (lf 990879888078798856) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 84628054252200188107210760) (lf 7379409281792660979736) (lf 1153042461892804644) (lf 84628054252200188107210760)) (node (lf 2023609) (lf 9371729708147047514152) (lf 2023609) (lf 2023609)) (node (lf 140202833862815) (lf 9150666050922397696102) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980599003) (lf 1152996279988191240) (lf 16980599003) (lf 16980599003))) (node (node (lf 12819095707) (lf 7896107267041817853976) (lf 122059750096944) (lf 12819095707)) (node (lf 95509714816837451367415836) (lf 7379481350381815316524) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 128108608643271) (lf 135805525032992) (lf 128108608643271) (lf 128108608643271)) (node (lf 70926889525345) (lf 8191246162823429537812) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 125906229436549) (lf 7084324429206577840156) (lf 1153035867104739398) (lf 125906229436549)) (node (lf 14295834757) (lf 8486403089496225153070) (lf 14295834757) (lf 14295834757)) (node (lf 16040943843) (lf 135804585902174) (lf 16040943843) (lf 16040943843)) (node (lf 3277083) (lf 120960238960666) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335431) (lf 3326251) (lf 6936714450018637217824) (lf 1335431)) (node (lf 1384489) (lf 7084387479601361141788) (lf 9445804931310846591046) (lf 1384489)) (node (lf 126458200121478) (lf 8855274923874838855732) (lf 126458200121478) (lf 126458200121478)) (node (lf 1135039063399366828) (lf 1153043562411065438) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 29139004497941) (lf 3408241) (lf 936842191987621924) (lf 29139004497941)) (node (lf 1071961176664260774) (lf 9150395795362336374814) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526426865689) (lf 9298276011418640646208) (lf 66526426865689) (lf 66526426865689)) (node (lf 9224480056518695862450) (lf 7305676339897124077576) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073901723) (lf 8855193843688383250456) (lf 9445579735936314867754) (lf 120409073901723)) (node (lf 16711622837) (lf 7896071247040891846696) (lf 16711622837) (lf 16711622837)) (node (lf 123710025113761) (lf 120958292656136) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304224653533) (lf 693635712381304852) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10805829789) (lf 8855446045267516456984) (lf 129757942186032) (lf 10805829789)) (node (lf 7084401006900703232156) (lf 8265006130714777223212) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 66527500755017) (lf 129754385956906) (lf 66527500755017) (lf 66527500755017)) (node (lf 141304224751841) (lf 1153042460819062804) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1105927) (lf 3473719) (lf 891800691847594016) (lf 1105927)) (node (lf 1400875) (lf 8412616103305648078876) (lf 129757943038056) (lf 1400875)) (node (lf 1917146) (lf 9371954894725486215220) (lf 1917146) (lf 1917146)) (node (lf 131407411994799) (lf 936830095480487944) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 99516071190661) (lf 3359103) (lf 990895283120865316) (lf 99516071190661)) (node (lf 483379) (lf 8486511167091189219358) (lf 483379) (lf 483379)) (node (lf 9224371956933029675162) (lf 8855473093253559795784) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443547829) (lf 129751499276296) (lf 16443547829) (lf 16443547829))) (node (node (lf 4093878293) (lf 9297933715856727310360) (lf 1071950177185234986) (lf 4093878293)) (node (lf 138001260044443) (lf 8265096200508301541416) (lf 138001260044443) (lf 138001260044443)) (node (lf 15369789603) (lf 1044933529773604884) (lf 15369789603) (lf 15369789603)) (node (lf 115457138711704186634747966) (lf 738671708655091732) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 2885984291) (lf 6198817663272125448220) (lf 129756332261436) (lf 2885984291)) (node (lf 12953575599) (lf 8265105209906579554348) (lf 12953575599) (lf 12953575599)) (node (lf 132506789404901) (lf 130853897093168) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195139) (lf 8191075029336124031002) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605869319544422404) (lf 3211591) (lf 891800693055733792) (lf 79791760605869319544422404)) (node (lf 1053944579064422562) (lf 9150611967044938924060) (lf 1071984262045827160) (lf 1053944579064422562)) (node (lf 14832804051) (lf 9298167921729048674362) (lf 14832804051) (lf 14832804051)) (node (lf 141303419363565) (lf 8191047997842755108872) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671546515) (lf 7895909108658213191704) (lf 1071971071530221604) (lf 10671546515)) (node (lf 134702859460773) (lf 8486276985408123666472) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826911) (lf 9372026971011221946454) (lf 1826911) (lf 1826911)) (node (lf 141303956283625) (lf 114358336815112) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 990895282853224596) (lf 8264979098121896673304) (lf 1071960072789655600) (lf 990895282853224596)) (node (lf 68723570860061) (lf 9150611973642008690728) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443580645) (lf 1112497970349654048) (lf 16443580645) (lf 16443580645)) (node (lf 70927023841393) (lf 1071938082557001748) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 95119098552483) (lf 7379454319987958022172) (lf 9445732868219250393148) (lf 95119098552483)) (node (lf 96718788228420168508112928) (lf 8264979110216524578862) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 132506789159081) (lf 135802974306374) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260685) (lf 846761398247063578) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1712265) (lf 3514795) (lf 1071944679627096096) (lf 1712265)) (node (lf 103365704237220) (lf 8486258965512056012830) (lf 9445777922907221852254) (lf 103365704237220)) (node (lf 1108007568553853078) (lf 8486466149786613104704) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 811091) (lf 8781370829800298774536) (lf 811091) (lf 811091))) (node (node (lf 101715094446217) (lf 8412426949922274918424) (lf 1062977066414964772) (lf 101715094446217)) (node (lf 1564839) (lf 7822230227550390878248) (lf 1564839) (lf 1564839)) (node (lf 140202699579551) (lf 9372081028500401651824) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816699) (lf 1071977666720940040) (lf 17114816699) (lf 17114816699))) (node (node (lf 8191210140627843104918) (lf 9298059816646293913624) (lf 140751448047664) (lf 8191210140627843104918)) (node (lf 139101174472891) (lf 8855220876281263800364) (lf 139101174472891) (lf 139101174472891)) (node (lf 131407143526599) (lf 114361223118884) (lf 131407143526599) (lf 131407143526599)) (node (lf 70926621089857) (lf 114359142121492) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 8412526037914533249156) (lf 9150359765465805717532) (lf 129755660353606) (lf 8412526037914533249156)) (node (lf 14228717700) (lf 9150548926545760272430) (lf 14228717700) (lf 14228717700)) (node (lf 16846250155) (lf 16577822928) (lf 16846250155) (lf 16846250155)) (node (lf 3359007) (lf 1071971070859132954) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 73733) (lf 3522863) (lf 990882088712699936) (lf 73733)) (node (lf 31338833158153) (lf 9297996768450533867548) (lf 15839395928) (lf 31338833158153)) (node (lf 57729259986953) (lf 7822284277342989189172) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574767) (lf 1071984266676387944) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 83417800140907063963435012) (lf 3252619) (lf 1062942981553995812) (lf 83417800140907063963435012)) (node (lf 35737416622121) (lf 8486340030305348829214) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426767385) (lf 8265105225299742343240) (lf 66526426767385) (lf 66526426767385)) (node (lf 8389566549) (lf 8191120055436793167880) (lf 8389566549) (lf 8389566549))) (node (node (lf 981886983818403986) (lf 6420241640352802766872) (lf 8191246174918057443370) (lf 981886983818403986)) (node (lf 12416524441) (lf 8855301938875533361192) (lf 12416524441) (lf 12416524441)) (node (lf 141302345474209) (lf 1044933528968298504) (lf 141302345474209) (lf 141302345474209)) (node (lf 139104664527037) (lf 6936696429023057936404) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 123708011454623) (lf 8486529178191163850776) (lf 1153052355081388080) (lf 123708011454623)) (node (lf 9298010295745849426076) (lf 9371810775139363586092) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 62129454227529) (lf 13960110128) (lf 62129454227529) (lf 62129454227529)) (node (lf 141304224555201) (lf 9445732846229017837588) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13355786375) (lf 3440955) (lf 999887084515098656) (lf 13355786375)) (node (lf 1342104577746755618) (lf 8265096193911231774748) (lf 140753327751296) (lf 1342104577746755618)) (node (lf 16175079633) (lf 9298239976024551850036) (lf 16175079633) (lf 16175079633)) (node (lf 1080995317913796782) (lf 8559955857719852957704) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822122132367603810436) (lf 3539327) (lf 9445579732637779984420) (lf 7822122132367603810436)) (node (lf 1532083) (lf 9150620975343705309214) (lf 1532083) (lf 1532083)) (node (lf 139103053766869) (lf 8265105231896812109908) (lf 139103053766869) (lf 139103053766869)) (node (lf 974951) (lf 936852085713371144) (lf 974951) (lf 974951))) (node (node (lf 121506840682651) (lf 7822203197156533583896) (lf 1071977669002641450) (lf 121506840682651)) (node (lf 9224218816401005428890) (lf 8412679160297501147176) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1053968771944571042) (lf 806232304564568090) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 141304358985919) (lf 936842190913880084) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 11476983971) (lf 7084261378811794538524) (lf 999902477678215228) (lf 11476983971)) (node (lf 12819325087) (lf 9150593961442522431532) (lf 12819325087) (lf 12819325087)) (node (lf 136905372803303) (lf 135803646214204) (lf 136905372803303) (lf 136905372803303)) (node (lf 3514795) (lf 9445453626350655242266) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261111943) (lf 3342663) (lf 1062958374448578592) (lf 110512261111943)) (node (lf 3288703019) (lf 9150666010240467468316) (lf 1153052355081388120) (lf 3288703019)) (node (lf 14832803989) (lf 9298194943326812946490) (lf 14832803989) (lf 14832803989)) (node (lf 141303419363537) (lf 9445426594857286320136) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14429642887) (lf 9150287705672744402968) (lf 1044925280483475492) (lf 14429642887)) (node (lf 9002857885867424759956) (lf 6641611585233067819048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825364418591) (lf 9372026976508780085344) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153058410315284664) (lf 129756331835400) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10551960982613844549654) (lf 9297996766251510611992) (lf 120959567183920) (lf 10551960982613844549654)) (node (lf 35738221912093) (lf 9298194933431208296488) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906676901) (lf 135803645984800) (lf 15906676901) (lf 15906676901)) (node (lf 70927023808609) (lf 990895282047123476) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 125906229436579) (lf 8412471988117571960860) (lf 1153051259596439612) (lf 125906229436579)) (node (lf 141300197728417) (lf 7896071250339426730030) (lf 141300197728417) (lf 141300197728417)) (node (lf 8855486620552901755048) (lf 129755661099078) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227925) (lf 1062952876487704602) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204243) (lf 3424615) (lf 129757137338400) (lf 1204243)) (node (lf 1433647) (lf 6420241643651337650206) (lf 1153051262549229672) (lf 1433647)) (node (lf 48934106603545) (lf 9371909865326282195008) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007251) (lf 6936714436824497684488) (lf 2007251) (lf 2007251))) (node (node (lf 828746454143238280) (lf 9297870665461944008728) (lf 1153051257985826852) (lf 828746454143238280)) (node (lf 2023591) (lf 9150395800859894513704) (lf 2023591) (lf 2023591)) (node (lf 1144037465621446814) (lf 806232303356608520) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 2072701) (lf 8781650052977196253192) (lf 2072701) (lf 2072701))) (node (node (lf 53328528793629) (lf 8855392002071987912728) (lf 15838412848) (lf 53328528793629)) (node (lf 103916399599773) (lf 7379508371979579588652) (lf 103916399599773) (lf 103916399599773)) (node (lf 9076870068535266394278) (lf 120958292885540) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 116061638510494949099438144) (lf 129756331933716) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 3154452519) (lf 8264925057125391384604) (lf 1044956073117417542) (lf 3154452519)) (node (lf 1630279) (lf 9150593962542034059310) (lf 1630279) (lf 1630279)) (node (lf 132507057873069) (lf 140754065948800) (lf 132507057873069) (lf 132507057873069)) (node (lf 3211553) (lf 129752707563546) (lf 3211553) (lf 3211553)))))))
set_option maxRecDepth 524288 in
private def p36465 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11d2a03c2c501851fae3f580a1115a1f6aa02c5f70d2d21fe453887ea807111434b54018cfe1c9a9ffc55907f94ff632d86d90f554fee11192b0a7f309f413d8291270b17cc9c253f78be619029facff9065244b29f9c01703e94fc614885f327851fee43b87faa7df122c51253ed8c7210da9f5c43126e54fa644887caa7cf088c9f2c0eb00b11f7628380eb0321016e45787dc80b3016c0008058a7c710b49e653e185f20f8a9edd3db09994f7e22e8457278d4f761e3874ca7b711749ecc45727914d263649348a7af197422053d589f21b2406e84748fbf227c3ef4875914a21d29e9c1bb03ed4f462fa8436a79f17dc2fa8696a79b199c22053cb831e1fac45687fca6b712949ad53c9886e4f1e2f885ef0d2d4f161e58192a787095c00b8072a62b07dc169830290c34c544305325894a4e7c99284fca783070412b53bf8e8e13f29dec62d086d4eee32f93b98e8219029dbc6b10d2d4ed6378833aa76706ec0f8535d86520db2588cb11068a2c02407d35d101d4ec618d83e2a75f03dc18148439122210a9d6c65b0e7619029d5c89110054ea640788ad10414e9e2f98436a74b129427e53a3807601f29cfc4a50e824e7a9d0c4a5273f144427e539d852217cc97e539b8d621c9a9ccc0850e5d4e5e2f98256a72b02149c9c4b102354e4636486c50a014e3e36486c509f14e3617986930afd4e2e16281f6a713007c02a47ef91221fba9c3c1bb04f94e160dd8256a70700bc0345381807e109c209537f84de06ec0fa537d85860b0400d536fa6de01ca9bdc571084a104a9bcc7b30c661eb2414c87110514dde0b484faa6eb48b42829224a6e700cc22f83f6a6e317b421b536f82ca059c181536d805e0fe2941c20125054dae18f8100a6d310d427d53678c5610da9b2c0d908e520ce36283c110651d36362874ca6c7021400d5361864208ca19cc2bf06714d7e22d8696a6bb22b43e2535b8a26134219cc3bf06711b7e36186dea6b31f549abc0550f93227c3e446e38d860c742e986e2a6631b0c37148b7a66222da956c6c32559212e42582caa6ab15dc209535386464ab29a8c2f907d14d3e0d483e6a69b06941f3534ba53a1f429a4c0dd268f111423a485190a2214c45a483d917220f29a2c20b0b014d0e2a28696a683228c165530f8c9a48f23fcc6c3261d0c3e15b83ad020a1aec18780c90ff14cfe1dc83e8a63f1aec184931ea67b1a34394533b878a18fa991c6af26454ce618c933787760f9296dc55307f120c635982e08ff3057417292db0ff11f063e0883085970ad416553358d8a1bac3a45333857a0e1c18886b305bd4cc645c88a0a65f02740828f18a65b2134452c8a711494cae855826b21754ca63578728915303bc3dfc7bf11510b8e15e82e28b9b1734993c43d0ce14c963758726a647181c39353218d8a0eec3a5531f8daa0b24451c82d11454c760c8931b8fa622bc3ff53198d661ca244ed005024e41f2440c89d11014c5e36186ad062e1b72989d31301d94c5645987e6a62720b43f352a58a661602425c84b105b22cc41648338dee1d323e1c7c310660b9243dc8b910f51f9617292a50fc94c4610986310b054c3e35386dc9137227444d530d8dd61a5a985c6b705c14c2607083028fd3049c79347bf8f7e1fa2983c2bf0d8a1bdc34b42dd857a0b72170c2bd05c14c16131910aa6071b9c195c2b706554c06375874aa5ff17b497ec1bb04a14bee49a848f12514be606a80fe8fc322443f0472f8956046a16dc2bd05b51cae397867b0e554bde15f86f1067d4bd636480d5088a11ca979c6c30d5226ca978c68b0ac54bbe15f8338a5d31b0c97452ed8d621cb2968c2e5254a2122590c6c325a12c56363820f0a7615fa1f5cb21162e11f458a41038cf61a3423240fb82060bb407d43e787d60ba41f352eb964a2c643af8b20a5d30c8435586e0a5cf322c66f877719c54b966488cf30eb633d2971c14908be133a443c31f04651ef63de8886a5c30c6411992df85ee0f9296ec31d0dc50a1e14382e510364b6e4538834a5b31b0c19086e2a5ab4b5417c874e903b227440e52d78e821454320843509f14b5636284730d1a1d2211ac20b0b0508c611882eb046926ce19086e0930326cc4c0898d08f62662969c3230dc54b4619186e0a59f4b3c5a28b4d08f62cea967d2cf167a11f459b52cf8906123c59a49b39322261c23e897c9323120c247897a930b26cc4c8847d13094b3610985330afd4b2e35486daa5931f4c4578822a563107c95852c7915a203a408c223055d1ee63dc881104754b0e2f392c30026070c2c0855f0c7a0ff430786f50d624b162238696a587083c106863ea5831abc34b52bf8046088402a48158f7a205295ec5e7086d2036438880ca57712b434b52b98cb2179c30852b7915e204295ac4b1086d4ace3318610a56300e402a52af850208ea956c6a70dbd4aae18f822ea5530c6c1f44855915a2152953c2e510564a9645c8832a54715c420952a180260fe294fc80f115a1f4294ec8ad0fd54a6e3ea8809913e202294cc6c704160c0a94bc3c10dee0cf20f4c1d903d2006a94ac31b03560402949c2130b094a469488cef0b422d72948c5890b1e2d82947c5890b1a32ea946c20b0afd4a2e0d08156a513035423952878d7e1b046695285860e0d141e952838a6215aa940c1d703c6006a367c6bb0d9d) (ReplayFast.packedGroup 6 0x526e04087b50fa201aaa36c31305bd22c618986b905bd204675f946d024646dc6de8dbf003e22c440885ed04e2452c859821b00d61f64414949b23420114a47827f05220abc8dc86470c9646d49dbc4250aa610dc209841107ea183c2b784450dde4edaa4dd46d0246007c03587d50f92086ca499422902322c475f949b236e20448dc85e7294120468db8045291e09fc00f946d0246452c13b80350abe01ac1fc87d9084a20a48da864b1021528e21091aea937526c8dc91b70bce22c4a50c43723621304a4fc277293b00d42af83fca93744348d088b11d7e007ca368123236e452c13b8281006a157c03583f907fa1f643ea841908a620543e487df284608ec10b800b036a07dc16280bb014e3d6aa4bc6eb0ea1523e0cb8072a8f30f0437b8750a68715449a148818a6615fa41ac881106922c675f801f28da048c8db88b1221a17b4a3c90b3292e452c10d806b0fb220a44068045086e526c13f8291055e46e4323948f0c21526e129807302265192a47c21b0bda154ca4791b5036a192c128949984fe0abaa4bd1b711624434a3c90b31d7e007ca368123234200e48a5821b00d61f543e48055292710748d748b1a36e3afc00f946d024622c485981b72926452c10d806b0fb220a44068815291e4abc8dc85e70c22191c157827f032e4a0aa4ad435086d524e45890b3036e46dc75f801f28da048c8d0914b043601ac3ec87d5101a20543e4948f255e4ac48dc948b236952460208302a91f15042a981cf044246d2458d1b71d7e007ca368123006a157c1fc8419116210948da91af2296088c03587d50f9201640748f5b029246c2a46c44508e522c601a91b70abe0fe420c83fd1d7e007ca368123234200e403587d50f92508c029821703e602ec458548b8bce1954308546da8da42cca44c269229551b6a3691b6a8f300d42af83fd0bda06eca3d81f903ea0c4ca3c54878aaa1842a42c1bb04a951b68d8825928e651b2a41d2ff221952061de940aa8ff138ca3ec86f10b551ee2ad86150d620ff2a3cc0bb05bd51de3588728a8eb12949b854739b7a36fc2f685eb0bd2443413190b3006a513c2af869728e3115c1fe546f90aa1f12a36c0350abe51ae30a84cb07f951a6224808ea8cf1d0427c54658df60cf2a31c30301b7035c06d801aa8c3020408348b191623d6aa2fc1b70475025604a81caa8bb502c9e0545b8d6a158aa2cc03f0035515e0da832704ad51562a081cea8a71f1442a84048a9306f42a45451808a09fc03948bf8372006a420c841117d506601983fca76b153c2b08696a75b00c4a2853878102042a98fc567080d4b56203862311262172947c08502354a16019845f07f903d6212937281e303c407a83028a9315242b6853ea50701140394991810a02fa461c4a70952153c34b48b98be64e5c9c382529167144c9d248b181d246ba457c04526f50c3e0bd830e915b1a7498f48a78be24eb244fc6bf25051fa609587e891231b1496a4739893a26422b5c6bf0ad511ae360846a8da71aec36946d18d761b4236ac6bb0da91af635e87388e6b1af439a47378d7a1cda444c58b251d0b2615a82c8859b0ad4166487787464a12429c13b2831211e15f93b49083214c420481f90a6207a3dbc8a70f6d205e42388168fe7211c3f9400d915e0032403c8af100d1fd643b87f490f322cc4584871916621e240cc8b910311fde45c87f6908b21c442248859122230a433c89110cd1eee44f87ba90d3227c4424865913e219242cc89f10b11ed645687b4907322b44444837915a21a2172c83905c920d641b82e48f6f20d4172400d8f6e00323ddc7bb00191ed63da800ca6a71b0c9a946e38f461b8a9a2c6c726894d962269364a6031b1498053118d8e4c42952c6c725494ce63c89338a5a71b0c96952cb8d864b2a96ec6c325b926ce36189b2a59b1b1c96642358d8e08d23a4c6c50e910d0615f8340867f0afc19f47518d8a1d423a5c6c50e950cee15f833a8dc31b0c37046dd8d861b7236dc6c30db51d3e362874e811f0b0c04742df857a0b7a2c0c6c70b014a4e36392928b0b1b1c2c2457d8d8e15f2946c6c7251915fe363857e8b071b1c2c141c38582070a944c6c9251111c6364847088f31b2423c44738d9211ca23bc6c908ed4e36344938ca5ff09c497f52f38ba24bca943c6bb250d223e447886f912221baa28c30301ea0b4c05e544f806a1174a26c56107f950d62549434a89700b4a24c1bb0035224e4388892a88f151c2ab8696a88b10cc1fc54438e661892a20c46708d246cc9bbc4a50a264ddaa1fc03103e950f601080e900a550ee02987cf908e1f3aa1cc6af0e4d508e01c938883f700e4a1141f383f6004c0f95437888e12daa1ac4a70d2d4a5e94b93e925de0cfc2f89410a86704d40978fb0a7ef20543f8483b85ca214c41d47ed915e1fb29f4c29127ed200e9f48802a86341940948feea85f0c641f153c18bea4f02a16c5e50bc614cc2c2542b83f64f4c13d5429a09a049c7ec542784460162a12c7c70fa722bc3e941e583ca08c2a11c0eb083a014aa10c03507f1507e00f93faa83b0afc94b541b894a133aa0cc1612731505e37a874ca82b4b241594b4f96ce2d3c3af8b6aa8270a3418154118e860a54320433d857e0efc19e540f81d6014aa06c135025e3ed29a3c6c9268d502e15f833ca8130ca481944758d92)) (q (ReplayFast.packedGroup 6 0x32e42c78cb4ab170e9c3b6830d0da64cb41ea55898bce184aac3c6eb0e99561621483f507ee16dc0078412ab07198c22055818ace55fe2d887bd10b955f63788254aaf70f1c3a85579a6d213e41e3874aaaef179c3075575894a13eaab9c4350c2155c638b87b2aadf10d4267556d8a22519a9afc46326bd55ae22e8457094a5362ab4c4ab023d559e09d8163251d559636185dca9a3185c30886ed29a1558e2a99284aac30ba4423548b8aa6522aaafc405091a12140505471806a513ca38555d8e2e147c26884350c1d4ffe34885f8a71700d49ff40a5a7160292aadc4cd2ab317ac2f4955788ba555622b8696a80f03a405041d1900e00340e8807f280d554e38b84ccaaa306dc0e7554fa9864f1aaa6c5330825552e41482b2aa9314442685513aa2610daaa3c5e70c8155161fb84112a87115c239539582e24e52a51c5f3294508961138225250255060418302aa7f002402a553d86761be421b5453883a514aa9dc00700a154e625785f7086d54de25784ad209154d641d88aa963b159c58e5533895e10daa6fc43129bd54c62f992b4aa5f002c11d551786121b42a44d4890141539639988e2a957134426786b10dda1a5aa44c00700a546e60409502a36f1bdc1e0874aa367056408346fd866e1bf28d8c86710b5468622284649007200c0c8510d886e42ce25a84b32093152c2ad86969fab00e4010841f263e51bca724f5b8a0e11a43f694aa891b123423d84049b7f15640fb4dbd884e4dca063d1b1018e545c01d8dbd1b7e00bc213841307ee4db4299845d08ae50d434b84370bd646da063d517018e412488681311eb6049c7ea80852362048c85981c5229700ac22f9285017e031435b80f705b944368d095171b7a36fc8a591b7236246cc9b992850ab6152ca1a843726e2179c8869489237154b62348bb6a9530b140e551af81ba11da8a5d1af216646dc8d891b3095610dc9b885e7221a46e494f914aa91352a48a551af9eb6031c7ea814f235d46cea4490b2a35f54b48d89517005e02048598027018e41246de8dbf26da0fdc8d786b508a6115c07380a10fb64a74a8191b3094a53648db552da362020485980272a2e031c8248dbd1b7e00bc8d780e7236e52f41fe845308ba115c05094d30fb610dc94e84a52a0646caa95c6af0ac554a6093815b09c621ac43687ed10b2041c0038404aa4f114434b5473862a0b7a859d4732165549622c94d2aa471f4442a87d9102a4c7c00492aeaa4306ec13881f4a8270a2ca09551f82e605d41815473a8e646c2a8ec44d08e9542e14f8ad2a8e7545c016803b018e4124a398123024e04c47ea8f5b010a117c94294ed8036077c0625473a9da545ca27802d1b7a36fca39950b095610dc8db855f28e351c4a69551b800e0282a39d517005a01ac12c91b70abe51cc1fe8615097e10daa85d50b0faa1f7c3e8929d1faa545c8d7944f005a031c8248f5b029e039c0409503014246cc22984a5099e134c1fe84370a221bb42af8726a9db53b48db55198286021408f5517818e01f2a8ac5b911bd514e0fd803908d2514aa89c11f0df20ceaa88c4a5099911be2378450aa17542c942550f810e54362368450aa17157c8db5509894a10daa83c1df003554161748176aa07056c08355018082010c18154ff810a4a3c269811f02de211aa7ec3c10dee0ceaa7dc01703ed53e632085b70c8953de2468495032126460a18990a9eb020405054f38e3a118426954f18bce4ad2a77c1c10a7d53b601280271eb642cca75c55f250953a611092b0a9cf109c019845f017e031406883150201539607280528f77081c14b4093836e096c0e580930f75538e3f087d6a9c31ab418b86dea9bf154c9b654dd88d2100a651c5671945536e22b94c6a9b3534c21b54d78a3e1342a6ac31305b9031e03a80c68807159c20154d38bd653462f48696a99f02f405f94cd8d720b72a65c6b705c5518625584369d7f20a4157481188d21012063cebf018e20448d891b71b7a36fca3094c9808a104c2b7855307ea115c22e94c7a86a1a5ca60c5eb086d524e32a85e70aaa5302a30d1a1292651848d74811902246c2a62c5a313c9528e1488256a36b184430a87170cdd204675f91b5018e452c11194a3102246dc9b9943f1eb642cc1188269159a275c13b812b26e212ac7ea54c3810e1142a41c01903e950fe2af9420a87750fc16f40c7a8761094a4140c1818e004406054c18a9252c2a5ac4a90956502aa41d1b528763afc8d78045229646c411191b70832007c4088dbd1b7e52f49428f5b01d201643e387d3290646e42f3843709563f54095806b04d252d48595483844603a402c87cd10521f1c3e9801f236e192ca4190b304d201ac157812b04fe3f54a5fc16100e552f62a5855b07da50d426994bb8c0210daa41c55f250a3d6c07480590f9a20a4a5a82af04fe0a04a4154b58abe00d41fe9473296952e6a1a9370a96f12cc34b54b584b2097c30a910d097e4dc2a59c29125fd52c630794af8e3a5252a1dcebf234210648db84330aa650ec8d75461a36e154ca1dd43b236151060959460a87700e400f928528823d6c20280e92876217aa56c55f006a5112a55c86b09c5204603a8810a9530a0420c8431236a192c2b386231116223495b8859255e529e0048406a94b1c5c30754a1884e157c9b6529f804e06dc035929f255d) (q (ReplayFast.packedGroup 6 0x1aa43fc14d0181213e26288498d621c9240fc41308e920769da881b806a0ff240cc35f06ca0d4c606465b8cb61fdc4f5834513dd1fde32d8349069e2df23c1d5d916621644596465b93da2dec1ad8b888a5f0994135910a87c30afc15e930687af29fc5b884db16e50a3e1478b9d170e0d145c7428f851e2e241a88b7c851f0d2c1ae8b7a85130ad41a788ac85075074320415f903a213a069c223044235d2030c0b9199d0176aca805d131a10d406984bf08ba01841f9815f05de0c6ca1a87b30f5a18bca77415f81a601841f9800f00ba12fc22f845d00ea56544c6843501fe0bf4180943529de26049b7406181a6117c22e84bf00ea01744c6806126f20f8407f83012b92033a030d59501a6117432d805d097e117c252898d25ea01d411b84a9095610d43a986192bc632fcae494352be6033c128852f06860f7c13980ff04b209bc03083790f661eb4182831f0c5e53bc1f6840f250e12940bc81990506330c76e900f02be0ec414780cd0f060f5c101856b0512207c44143d787ae07fc5a4478389021e0a1ebc3b10512206c40c87b710920ad4ac88c24851f0ec414782891036206443f88490ad6564463b428f83fe080c5a0415f82be2fd45e88bf917be2fdc35084992b15057e0af8be717c22f8c24c840123e9057e0669591074e213442488a50fee057c26d8bd3116a2ffa141d287051e0a0c5ee8bf117d62fa45e78a890d3a120cac54283a50e0a0c1eb829f154a318c6348c6518c21664241878389b649321ebca7116262bd45938b2d0762564415a80cd04064b42141d287050629c457a8b27165a0ec415a80cd04060a1a141c1ff0506206c40c88a510920f5c60e8c6918ca166445a428f98d62aac6168b3319522fcc1d282b503fe0a7c066828681a70a3cafd40cf81a6033c00d428fab2a1c5432d87172bbe129c25484ab086a0a3c1fe8783276a0a44af1465b886a196ca2595d528690a3e38b84a9095610d40098035051e09f4128428f851e57da3c1c563038214cc3c1863d283a57d23c1c78304fa191412a828f281557eeaef805d131a12a425584d52be6068c3d993790cae22e2acac2bf0d020a44aca55f98292117c01980c480c3197c0d587b30e3609f202ec98d0646018402e81490dc257e422f84d4abf3196c3c093e8abbf052cae3c71b09a94c1e0a583df0e360e6a02ec061131a0c8c36184a7086a1b8432d805d02960f7c38d87af289650d498382bd0735512e2a3944a80bb01844c683230dc2196c36195c9095610d402e85b90c7a507412a85530ab209f202ec2df2b9210d4a25943505860afc17a825501fe017413e87172bbd512e2b694ee80c3263419187150d561aa426a95df02960524030405da8960174ae34061895212ac21a944f07ea0ff4009806101fe0be4afbd40b2beb09f412a55f3a83a565c3d655f1843a0b1c0ea52978cae56224c6c435095612a44c6814b02924a5aaf7c545286957b63e9806a8fdf00943f755eb81b2006aaf3c03503ed572616081c12869571e0dd802d03ed5656af18cbea52f0a44a47800f002e011401d804304a24e5c15f941d28164a5c32282e90cae196c952827d0b0208cc0fb867d05bd263625484ab0522578caca95c92b8e1c5caef9465131a32faacad59507be1c6c0d984d500f201b40ac816508ba1c6c26a82730522578c12c8cbf048a579a807c01f095610cc9b98fa10fde403aaf4c577082d579e25384ab08be023c00d801d1fea3dfc3f7d44102561fbcaf2c7d700d5578e21a86c70d8a1912acac291094e12ac21a825104a6005c16081c100e6066ca32871b0742135435c9435260e1b0c3d64ccf8d720b82653cca722aa09b48564ca784d609a485e498d8e2a1ad426a47038dca56543818879117525be4c6896f194e25c42418974994f122c2428caa92df263464f896f093a329a4c6d5e3199e261c24c898c999f127c24d8cceabc7120424384891331573617386e0ab975734ae555e18446087474655df886a577632b860eaa2f13541f695c4916b1a74a8b47c18f8222d244cc8a51131576e2cc8a58abb316ac2ca8cb8abaf164c2d485ad16b9575621a95d38d8e1b1431e55d1808e104a662c0310179330e661841b083e3b5a661d1e308423b3a2e2c5c50dc131364e589bb06a226f2554cc4d147604145544cbfa72e4f041609434930318ec31887a88e73260439c8cbf090a11fc6624cbf998612446674739892e1ce42458cbeab9f16ec95255418062030405f82bd2a815736ae695cf0b5a167c5ab55cfab9a2d842d38ceaab9b16a42d785a316a9572eae595cd1966169465d55cd8b4216ac65a55cb965e2cc42ce8b2a81c3004400780e0ab9312a425582912b8e519445c55c78366565c9f855c58cbe1102ae1c435022e095aae0c469094156fe09f872eab7b17b412a55bb88d254a2adcc0f705a202f2adbc11f2b6b006412a55b380721012ad8c0852b5f0cc408f55ad8bb226ca367c69b0d9d56ae31895a9842615fa2e8c5d1045d569e258811cab4b006c9be820d06051bb637686ef086d568e007801703f15686140823cab3f10ac01f92a2ab3b4bcc97483faab371ec43d786a71365566634e86d4ab2f0ed4a0555958dca1cdaac9c6b30de2502c97b82e9077a4bfc16e5591874e0f52ac7d3670e955636ac68b31165a162c595558dab1a16942cc8cb0ab1b) (ReplayFast.packedGroup 6 0x7e4ac98614ab6b17b4ada494980620b544a456af886a1852b0cd39902865862251c6cd09455ab616781f2ad57021409042dd8d6e0b72b54c6c901ba0c0ab53c399021e0e82b52c7192b0d55963639564acc31c8c0a5935aabe70b540f955f1805257c2a73d4e726e5206699a966087ab1db41ea47f790321fda94fc25f253d228e18488a282d714640b5510b803e442a3c1d5d70f0556e601595b880bb147c02e48ad856a22b296bc65f25ad3b361398ecc8d7b00acaf943a987521af2b1fc3af2c7d53ee34e94fa997f09bc65f45c58d561712a25c5f52895577e28f95deab270df4ac955998612566244fc58f113d5a8e0ba83c500e54c1e2f69306ad431e5c9a954ef8bea53ba030c31500c15a7e06a93468a9317bc2a453658d924d92a1dd43b03e55a76255813f09a15a6e18883e8ad331c8c8dd55b5866256d408c5697906e1392b4ac0f101794cee99d863cad2714cc2de928cad231294b47c513099d57f601895fcad1b1994309539982864e62b45c42726d95a26217936c8f6b146c22042bb8952412215cc2bb05721ed28ddc4ab028a134a766c5ed065a094a5f4d1bb17d201dc76656878a0e11a427156858b0a177a191c3230dbd5a0e0738190ad032024409567da84a0162055c0ab0035559e25d8436a9eb17b430851e1a7a21a5a8dcc1252371477e2f98252a3b70494a7a51d78d561b6a8e7c051238f00240e751ad88ae12e49e45159885a42fa5f4cbe923bd42fe2ac94209ecf15041fa4dcf806651126e6c4b12acd2fa606391cf17d246b46e691d71b9e217c3e78f6723b6507c8ac4f67acfa2fa48d68039085a4dcc7b3943d238d373e5f491ad2cfa00e440891c69b9b473c00f8be9235a1294287967f23b6373485f82212c024af48f04dcd894a373c6e6855f289e206c22b94d8acff10b4ac152db885a4b6ab3ecbe9235a10748e356798dda1ca2b3bc5ed04a12fa68e796771b9e37345f4845d29a6031c2119679088259ee25c8436acf3031c211943f217e456410d967708be373c6e68be908ba534cb3c8f67238e03a402586630c12476c11883f90842003c13b890b082251d497a5679a17e471c02596790cc6456411891db044610841348accacf311042628612a9931094a645677acee333c063567797d2373c6e6855b222f152ca634be98d22115c253949d217e59d48ed82212376108c5fa8ccf26e2003c88b8413257a10dc946860304c62fa48e35675884a59ce2a983f4ace300bc21383f6acdf108c220566d80e6519608b9464acd711142385669883e4c7ab33c26900d559961c082412cbb0ef442348a3acba228c45a5663810a046245fc049117d59863a7883307760e72b2fc6a505955036a069428a8e71ae405c9472ab5b1aacad648518d420b2a1eac30d0d320d2c37383d510a21c022eac5d525b1597634e82c8acb71acc16e56598f32595e18e92acacab052cb2046d38d3a1b4ab29c6a70db559461e2874e8d7b1d6c37286bcac9f0e6cb26c3bd0681592e1de8640ac93157c0fc56478d522c82b22d2c70479590e28981b2ac831c6c268563f8dd21af2b1ec659088158ee2af8610ac730e1413d5637803e57b2b1ac42925451f96356963481df1f940775635862e1b82b19c3170d5a0b72b18c55f04ea1852421c8430fad3fee83881271ff53c5e78b812702563c9278bcf1702623ecab17c7190c254cde39186128f1b0c743c69336911f0ac43a2d2c900d505ae3a2816b09f9189e313888f09c158b61c483e6ac5706dc95755af895656ba390c7210d2d58862529620ac3f12ac0a2961eac53086c13482b2ac3703a4b0d562786620cbc14b55b1828256c2b12c0450035588e167822903e1588628784fcac3f0cc408e561d81d6586e2108058ac3305bc0429512ac2f03941e58194ac2b0c64b09c2070465584618f822cac1f0bf4116560d862a0b6a3dcc1b70f71582e0e1801a8f730abc3dc8822847f0ca411f53f3801e4fcab04c017162a104aa74c02329d1581e2be85830d164f049e882f70962502a44ac623102f205c44a5605807e104ab01c5330af9015ea378056850f0e9414356018072107c958946f263d1fc63f88815047d57fe18982daabfb0b540f855fb84de4bf2afbc045254557d60a09394abe7020c07980c2abb309d42f68cbeab2b15742a68696ab1f0674039558b805e0feaa7dc309059951fe15b83ad10754de60dc93aca6ab01149aa536f8662094a983c27129094b462f39509282e10da943c41d007211a4a3f8404a21704d4035500f8bf6180c56c4d7588624db2667c42307e932fe0dd833104a932a621a85fd09a531ae01c8406985b0f442858194984b181c60fc54b0ab650d42664c1d8e46053a5ffc6f32b1d2fe62aa861697ef16dc9664bf588460fda5f9c08d08a12fae28a866508812fa62108acc97cf1ac42324be3894a1444aa947358dca1cd2369c3090da52f7e031831f01f12f760b8812097a7003c0394bd1858e309a5e7c065034203ea4c6c1370262414a4b1c0190026030a4a4c1bb03f1115613d93d304f9110e2218454813b263404e8099012e307a04ec09d11a1233616388cc813b252404e8962971f01142084b8981aa11d25bdc2f905d204025b8c03910212aae00794fa954b0efc19d4a89803207da53fc0e5031d288e01783fc931b2344503809b1445260609b88a584da)))) (q (q (ReplayFast.packedGroup 6 0x10cac04d4fd0a01601e0b88072b00b1064a1f5803896205c427d58018e2e5aea15dc4a705755ffe38b86168c3b1874a2f5669807259a2b98c4a52e6113960ad84e523715f66bec84d4affb056c3f7486f88d22dc4399885b90b621bc270423f84c208fabfdc4b102e2046ab55c1712d55529e01194a6aaff0214b8a54a78442580298fd57f18d5015e20f80390442015c98f488d919258344f548598d660b8a311c6231116223495b8859294e08eabfcd4d32f755fde24185b2afeb0c9cbb855bb883656ea7add1b902b63d6a271c4e323715fce2a09550999b00bc9be48738a0e11a466647f3a56e517a271c4e30fe621caa6ec41b29b9225644a945eaf9716840e54c9f8d1a1c9a436c0d508ed1fc66578891193d04b60968329036e09843f8938683a70b1c0e941078a0e11a40ad84e3025221ac43687ed10b25f2c08357f19a7a34ec1814cd3968233442d58cd2afdf159c366864919dd13963f6886b09c9202e3f0880a9fb304ac7ec55bb8a0e56eabf6c605086d444e889909d04ca42ea99ec67f26793c667af812f1e313c6e09381311e355fae6b68d6f06055fa62f5874aafcf4c2c1cc57e581a205dabf1c7232f051c8638d97828e231c4439057ddafba04c40938f12afc304c47bc57df944e293c3ad8a50afbb3ebc0958f20afb70d744fc57d98956053abebc31b01f95f5622c8087017d5f4e73781271ca95dde3c18cbb196e166459756bfad7e39340958e3282134a740844fdfaeee3f7c09a8fba871f0e3c061498d931a3cb409a8f62afa30dd4090511384c609b488957cf90b2204abe6c2fd05d603f25bfcacd038e2dfabe5c00710210846ad28211060555f6abe9480af93125c2488bbeaf8f1a9c39457c58032004c4b181a1018908fe0db823ead1f12940a4968eaf8710d426957c184fe517abdfc50f2835401e0939006af7b084c2ee437d86fa0312bddc7230c2932a63918ca8af730eec32056d9adb2031abb5c2c32ed54a3e0a0928e8bc71b1c36185e2af6f0af416081f0ab5f0514ad757b5826238eabd9c1351d855ec69e686df0bc95ebe08f808d0d2d5eb61109550af5714e421b57a9a55a1b7c35584d2a62b00c4b8d801700824c52bacc2bd2eb15e9e2148440af4b051439757a38f2e5382b40d6812aa15e8642a95b2af3f0afc1608256af3b04bc7f753ad82764eb2418c831072d5e6e2bb94eeaf33052c1cd57979a42347c18157958032004c0625793857a0afc1cb53ad810a4eb2bc8c6c30d8a1ec2bc7c6ab16415e36b588120af1712d434b5789908e53f43d757878a365712b79c12702b65bcabc2c973087e25c2bc1c4ab028a1342b73c2d52dcd53fe0a184ab29fd4f3628d93ccaddf050cb77540584ae4f04a0255118a1e5442bc0d41d27e15dfe0a680f2aefb141cb8940a5801606d4052564586525912b65c4b12d955dee0a684d4aef3050c9ca5777825e049c82955c7829a571abbac3bd04820a5abb9c14909a95dc609f84ab2d855dbe1119600aedb06f400d576b857a030abb4c33104f95d9eb938d90aecb0a440394a558b4a2952bb1c2130b055d862558120aebf049ca81575d859e0c92badc2910be618fa430c14b09a9110e076886108855d661888302a13f09a412f909eaeaf049c0958f2caeab0b44060575386525682ba8c16900e55d3e16980c0ae9b1b2436284feac3f0584b0f574b8f0e4c02adfc1612b7d5d261208278ae8f0f3483757458fda540a9e5c15b279646e2ba1c13301415bb607396ecae830eec3a7573f886e5cf637c833eae77056c2725739a9de1a5aa9fd53f0395552638d9548ae6f06f429f572f87965cbab75c2812dd555262529548ae6b0564084573380e2190ab98c51109995cbe140825d05615cb643d972b91421b52b94c1bb04de0b3c0fc57278d8a1b1c14885f30c895c962b287310c895c8e1c781f6ae430be417e829691470d74451571f85d60a5ab8ec08900355c6e15e82c103ed5c662b396e081e700ac0798083017d5c5e17b8176ae2b050408f571388d2138ab88c2a505362b92afec1bb2bf95c3e00d80832825045606b8114abfb09bcafe53c582b64f12b86c14d099d5c2e137939cae130ef414b570781ba5232b75c25d2dd55c160ac9450929309bc4a4570380ca262ab80c2d510fd4f1609493c4adff05d4b7ec29525055bee9b2801a8c4b0a0431256f9901a473e3e491ceadef002c05356f5852a05d403956f387a214240c956f181120482b77c4ab09a55bb609981948fd703948dc812501021faa313c7330c4d138e0ad84e2add70f2c19482b12c8a2082b74c73319295b9e042814119895aae25896aaadcb52ac21b56e3828a0472b70c2810c4504561df811502ed5b7e1e882b2adbb188c41c8820adb704d40c9561989565862a8cc4ab2a315b6609a81371e455b5e01d802d26f95b567f791b91ef11fa63f496d502623ed2b6ac7e91e31541e0f79506a9070044a4156d1ad6e5b4408f56d382420b0cb68c08d29a55b3e09a9064ad9b055cb558152ad9705c4b64c073002a0482b63c6c70d925b160228416ad87058408e4ca98c2e32a430a5429824604d4098942923924e547af56c1a09a04dc79356bf825e04dc71556bd8d8e105ab5dc60f086a1332b5cc2bd057e0e7ab5bc2c3057e047ab5ac0d701a23312b59c1bb29015ac625a94b6a9030954a408250ab27) (ReplayFast.packedGroup 6 0x155c2bf5111882611148e986f90bce4dc4b3a833b05ee607a044c079209e50046e28dc702863d8421184ab01123b148df80e70246056406e84732a8a00d485c981d0a0606443ff87d3311a098c888937123a560762228ccf08821334ac28607303902262558437005e00fcc55954508221be404480dd024150066e38dc52801544e0238089082203743975401895610dc211988f0a36629c37c98ab0022003c3978411077e544c9b880dd291a11cca0084d2b157108c1fc8bf50d6a14d4aaa58a78956047408f8011002a035caa25895881e5744a46588f884610dc26884cf0d621bb422b86970a7261babc5c4ed2919327664e897f093e3322a42c26f29095c8e2458972ad075c8c0fa534b8c6643ee1e2874aa1f30e84120839aa1ef071c878c75921e943a613490eaa1bf42ac97290d3a156434a864d0df25ca42ac86450df8eba1d943ab8c96a1a71dc467c50ab8eee1d8485550c98eba1d5464950ab8eda33da84ec7550ebe3222810c2f50d2a11ca7e2c5072d053cee20e8e8b80722dc46c2d46f2879360e8698d8300f240826c1d0f72156427486998ab1d16007c87890df28a643242118b8f26ca01142098d851b064d2c7e290e91e7600cc1fb801b2df6118c22d853b2f164af2874d0d3213a43c49a58fc531563a2c00f90df28a643242118b8f0a0e03ac0bc809101f6623c22090e90956146c95e90fb21f21d4c399864d112226bac47d0d3213a43c4332865921f6224487c8733087e2672ba1c4ab0286133ab8ac6370426607ab66c4b52e295a1eb458427007e5534c4a547d902251f4b4354e7810a539a8a5c02f010a050c22f914b06fb0df48dd54d78e2e535a995c5350ac5444e19395a0a13b43dc87484a521a642747e28d851b0601e421b90212ab2623c995509d89624dc484e90e92fc6143c869509da156427487450bbad9a569a84ed0bb222640841e58171213a3cecc5387d727561f543ef97431d1662ae03b90d2ae8704cc258802101ca065428184fd29fa048400a807f2d4653c421b97430bd6114c5f1874aa22701e4869509dabea62ac84e98a70fb22054b55832722264ad42f3823d21f20a0485558ab89624dc2c53d0e93156007c0128e8b1e76629c9b958abb156434ac56c2eb303d62aec5590e928ea427412f90aab15701ac09190e9094a143c26784d108be1c8c79d8137217562a6aac8436ae1b143cb8658a7885e434ac52c45f2d1d628e007804911020fe2c50c6ab0dc1627e0b884fcb13b179cc48589ba7be5422c4cc719252d625e28a95c4b12b5a2ca2d9670b12713d43205891aa6e10dac47c7232a214d2e995934b23723cec6c28d83302643a29a5c127253a1ff403b8e8b0fba437a995d0bb312243c499598932696623ac48d0e9094a437c85d812721564cac1e598930fa21f543eb87c92756624400f80eb03f6063c864815925064dc413f96452139624e885989180ee3a2ac47c1272a06000c03590ab0fae4eac9e2850721bd5fb628784a52fda1342b9fc33f0df65cfac46c01f00d55c3e01d8072a343083c29d858086fb0534042837d2a3120be0dd970e8feb1aac8d04139859604e43fa882ea9f7025ca7d588b8492070a451c76d114556460c09590b11316fc36d93310cfa0bac2bf47f78b964b2a32dc65b0fee62245028347140d62261ac834d142d621ec439889190e1d94671510184da098c88058898ec61dec64c58878eee1dd43ae8c8ab10b00c416a81f8b10717a429f588185fa0bac07f5467a0925a2a9a4c4a528ce4d249cf587fa0fa04c47c846e98dd20caac3ec4e9086d61ee2af9879806a07d2c3bc717252d61d6097826b00d51f760ad87dcb0e7113406c808eb0e31aac36f586f808a104ac36c5652dc161ae00292aeb0d30b0415e803103ed619e110821d1a15619604d89d2b0c70b1c57e4d959b5e097c6ca562585820b0cb1258618bce5422c2fc2f305ce08ccc2e584d84b2060cc26585d85820af42af81f6b0b7154c21283f8af3f17b4bcf58598e3209dac2bc2c7158d61569579853850261469d482aeb09f086c1408ac4b09b35c46b982631b1535c6134825f1ae1612e34a82f51baa11cc5c75849806a07e2c23c2c1057e528a9d1c7510f5137069d180729a87154c3074d2d857e04c40938dc11a5a54646a158458986610e0888152b083053439184a509a560fe01a82752c9160f6139818385820afcade417f82fe060c0bd8a2682ff259c0bf88d0b07706dc0e9c02903a55dae019845f2ed55ae60a696b8ac930b0415e96489b7f0b0415e8dbeb073048c0958d652d6e34fac1bc0e501d634cab5cc7232d71516616082c328b121de16082c300565162425c307068a212c43b583594620d4450b5833828a5adac18c2e705ea0402c17c03f199960b608080bcad6f12acb5b582b80763332c14c0bf062a0312a68d4d10e3a185ab05c045171e104c9b285752c15609ea3292829fcb049c7f256fb808a2e3cb0496fa9007200c02c550f88be4a140a684a52a1e10dc26985350e215c5604283352e29609621290bea7ff1a349ff582381ba11caa97d52f014160862858996b03f14e42bf581d8cfe1a44222856307e957be41b87fc8aa31544af7581b846a580c58a81f4b03310cc9b95817810e0312c0ac43307ed604e0a69373302352f4942580f86360402c06c41926e5602e9b992850ab2)) (q (ReplayFast.packedGroup 6 0x1dc75d435fa33a0094612904706be108c216918322d2466479d8fd5232a61848cf435fa08e039402580910882445ca1f918301f64654858945322d22e3c1af9675233208c421082211215445e2878440984b411c0488db91b7610f4a4b8c252d120fd475d845708ba04c407280fb11a6130421b94d32339309621f8db91b76445c612919ca22f36e46dd845708ba445c8ce5497887a525ca6d86632339536e8c18db91b764664334842108363aec8b4936d2ce200fcaa694ab8d6a536aa4bd1831b7236ec32e91990842106c75d916926da59c401f954d0d6a4a8a7e9c0e723b52e1e2f696b291330064090436b852a01ca08fc449088e047a1afc35f06d63a2c2228db91b7662549b2948d081a0bf444c86b507e614cc34b801b038617dc21b95c9231922661fc968900663aec7ac88990a3a463244cd19508a6411c29387eb098e1cbc7e9436b8a1e46321afd43f23390d6e1ad835f06d60d94614435f86b62e741b48b7c86b70d7c1b1835b170d1c1e44c86528e0b102c2c182fd268d19ce38286730e0d522631d92cca8370af41898302a7b30f14a4b435586aa0d341b38365143d0d561aa8a0506d6306a1aac35506a6284a606c36706aa30329bac1b107c54c1619b9404a5cb1074615c46918552eee3c9874e916b1a749a088b4976f1d843b28b60950f4dd490c4a85a60a42b2541ca83176e2a1426f8bc095072eec54184d9150d2eee26d84dd17750d661a3836106b2306a855d0c925ca42ac64a53d785d60bf408052a3a86a4f628eec0452ea201f28ecc02f084e00fc03451cda39a475610d91d18446360a8e6cec7043a39fa8e1c1311ebd14be29791d4a1931cc4864509d8ec242728d4c03530bd455618595908fd700843f543d584e656d21d1c3a307a9445612d962aa17b15348e84d2d826a34b2829c131307136fe01a8dbe9ec700d4c2e46e9806a59221d7c3af0dd13b26106988a9d170374bc540d981b254726e5c0212911372621a94aa979f12a45b8c6f3086d123620e8b708813503c76480c722aa470c6e58dc9003e5454204848d22b215842a791d90842088c5e780590f8e1f4c0358123239a50d4745842307da46a426793d70a1e011a745c48d281e3b2400f91552a2a031c8ac91d90446470c2108bcf00b21f1c3e991cd00d64dcc03c898c891b12345e7d1cd281e3b248e180e91ec603ac82980c726e6117c211968f23524f5c023448da81e3b248aa90bd043609f4a8a91c3018e2f3c8e6937308be1064211842d00b246a411887c500722b3c42a848d08762b4a5e7d40f1d92455485e821b04fa1024a8a80c723862f3c1f69611083a10848d491d91d1616f4c374e8b920203ec0d6844115a6172c24c8ada979f3d8ca078ec922aa42f410d827d0812545406391c3179e10b41fb9611001e10748d492a308265614b498441120206b407d4bcfa81e3b248aa90bd043654548e180c723b208c4210961b159e2b343e2843b0846215456991a908f656ca204d51522aa503c76480c72386551485e827d04361024a0c83f5199e3d8c20c842d235203a41188e8b1202011c8e6843b179e506a204c40908ba4732204d40f1d924554aa290bd0436545406391c31b963724204842d07f2003c0198f6301d2584420e91a92546104420991dd088a15bc23294350d2e4f3421b8be90bee193488a98532c555846566892731025842204d40f1d924554aa290bd043654548e180c723b208c42108acd15aa10ec21e842315a62b648d485890b3a508c01c8adb0f8a2c8442a8901090a1022aa2d40f1d92007c8aa80c72386372c6e49159103650848ec84190846088c8d494232c0200e43e291dd10aa204402391cd08ae1294a2793c8aa2b503c063825923aa329c8ac8035037654541fe81f503f20c4c35c823305be0824aa1c0b1003554560638ca722b2476401a91d504b2503c764801f22aa372c6e485610a9e4e748ee976f2352108c5c78bf52df61114a9c8696a81f01dc06340578046015aa00c45b288d328e234841b19450fee017855904560fec0f9947327054f5e00f91c328a601e482951d5a22a097c8aa4047808e031a113c5ed037659dc016803b30f6157ca4e947b0036089c8da8449105e11928e9c023043601528e8c1bd0aee620a8e4d37b001e616a8dfc6910ac546963259854a2a318f499d9416a2230f445f451018c9e5b7a85cc6910cfa1192023c0472391413e96591d72831011e0238079209d3f6e21693d69ec3117c762c03317e9371e2169372808f011c7ed81271b8e01dc22f8033237e3b145fa801f234a07ec3e387d3217245426e3c0471fb605e40a78dc7237d2fde3188bf69b8f3d84012812502f2039c03b8ec501f645446e387e123b6114c85c87d50f9207ec8d280450846333c20988d30842124ca8a91d0a17301ac13491d3293a42e26e3c125004a1f5c3e5806b03f609a48e991a521723716211943e808f12ac21b804723aa179c8e9404780f2413c8df8dc51d8a03ac02391a500721074255801f281e1f1c3e287d310aa59a48e89159085a4f3485c937317d23d8407d850b23a604c4bc2937100d619348804dc5895610dc6e38dc5005e10bc1fb955923a50226303952a808f108c5c78089001e011caa18bf481134d9425584370846371c6e284130a72022409086f9222211cc34b82f905fa117419d8ccf274e) (q (ReplayFast.packedGroup 6 0x2bbe6fe8d9f05e20b9c15f82bd307a060c1f280c70c160f345798b0306a22c8a576c5b50c8e0bcc17882370502445414b8ac515de4b1c305882115da1d6c15657ad887a2cb2571c3cd15c5402601a971a8b6b16d480486591b6540266cf85b5a012191c34982f305e20b9c2da86590bce195c6f8982b04665eb411197e5008a16046e8941f0f9a20a4157827f1bd24b4432257e58446611c6c78f6326fa35dc0198d2f2fca604613f87b8afcb01cc03e815902c21fbc6a345b5b08e402432382f305ce386c6fa865f1c4e60ac1198d2304465f9401a96252e36377c2a0941f083e1f343de85b50d9a381abf2d0091c36088c17386811bea197c36e8693057a158c6c3827915aa2b6c21e85a316fd5eb668886591a455e5e8ea82f305e20b9c17a9797043a340a8c1d021082d402632a865d1be91f0e1d880c90f8528f62ad91829477049c80445ad9476279451e85ad14bd28ee51d89d70b52278a51dc5af0b5628ea995c5fb26555e2e33785550cd95dde78d8fbaaec35f0c99b51078eae299a853c3b707d1426e853826904be426a853d0a704c6441a7f2cfe520b15d165b884f8aacb1bd495d50078d0e119243ac7a70ce11b3e803907e8a1b1b3c43a850c9c231b1cab2889b1c2155fe3b58759179552deabf96cd296d4a662f292990bb55c4e1db95a4acbf12ac253808e950b427c542560fa31a0fa2aedc5ed052d27a64f489dcab53179c30a4cb980ca32e245ed4c5117a295aa62d4c513be162c4f054c58b3216945294cb9835610f403e4b578dda4c624f4c9e909ba26da522c76b0eb2299a51bca45146d222665c8888948b29142d394c4948b295c2d789de946f2d5c51b459f8b3e2912ac6c1bd0d2d50ce1ab8fd8a81f0ee40bb4a698ebe29a29bdca4d149e1d545285291996e1da43aa8a629fb31dac5f44f1989561332658ccb11fb23c628abd433018d454e8a98fdd026a3ee28a9c12f024e41428a7c6c30d8a1ea28a6c5550bc932de5308a650eba29a23c1ccb72eee1e0c2cb85af16b5452645f857ea06b40d48a489e10b22278a8a4c5ab2bb540d64f28a5f0b2a296a6e1c4ff09b6011a65cccb90b2e16bc4f04cb993ae166451c4cb7aeee1e0c677859b16c1222651e89e50b36296a2cfc8890b3e32e42ce8cb699d7055cbb0814e996b50d42674cb1826e3c625abc9d70b4a28f2596d58d16572cac2c685a70b462d72595cb2b0b2e166c5ab4b2b96a616bc6744a45948a2cac67385a919d12cae2cb859319d5291665a8cb10b2232ca2cfc59f0b4633ba45eca5b0b1e279244dc89b252233ac45e8ce8939b27345ad858d165d27362c785a7196d27064e089cd0b2a16b465849cd93822cac2c98b52938316242d0859f1659137e6e181351acd136e4e084db1482137c52844db89ba136c52249c19386270426c89cc9e93170433540b7aa0e0b72055c0b701553aa6104965e97bf0c7c5ef80632c1d174619085d09b374a743fe8fc49b3310d428093690c720f1428a874a92e317c421b4405880a453a448c51527c51016a0780c71d52366c6cc8079206a224402384a50a1e453421b84052292108c7b0988f222e61bc0a786290a7205c4b1092830de64d2c9e695a89123031c03c90351d5222448a487cf2299224626b80c700f240d47548423008a3d84c378b8f1e9204c40728971229a03ec283842122a64dec9e6915711222fa41f3873312da238c4ce84c7087e132466785b921bd25c681a8ea91ec23d2407281310846453428380fb12e2234cbc2851b09922fa41f389770ee22582202c41d0072143c6cd8d99003e45340fd87c510aa129421b84050812119c95e95590bd62f8cabc56df901a1f34a7456b3a676561aabec5ed04e24c1c0dd86110c2615742a6957d0de21a5c259843690d7141c435568f8db64b2c353860eacbf081400d45378a6e006ab24c69b0b3a1b42b15d1af26ca11c42258120ac230d3c04b965eab6b1bcc3a44ca9829a32a2ac8d3b5103a1a5c35c81f8aa8b147c38b84d4aa7f0c74bd4551d8046208c41288070f9254fa0eac5ed04a507360ea80050399520637d9480a3a351f485391d11d0d51f6a3e918704363bcaa3ec21d04423ac2435c15b08365c4ca3e886b000e5d12978c67b25e1545629b81c2986b30d41a28c88a9b713b48d754d98d221a2c25b549780465eb2a04c40928123eea921c50b0a12490a4d8c7a50a4d260e4d8898308fa263a641c30d0eee1c1a58dc5950b122c6a638cc8318e211ec63b48bd8b2a2d5a44dc89b117a2d542c58b5a917b16942cc8ce68e0f1c1c368489b8b5616442ce8b528e6f186c329440da6ca006c20680df08ed194e39b8653113622f28cfc04b02014676107853b038546662d39195838e360a8c6c2f705d208b28c1d53729b145dea9b9572a2d354dc858c603086d411e2fe84369eb3190431e82130b013aee252928508be5c34a88835f886e1abc37686010e4d01ee03d919506be3d648ce918d22ee117c94284a52976544203dc35f1eb201ec8b4918d1ec245da6ddc03320920fe26dcc03330b530965bd97e490bf0524c08407ba2ee460c03d9047184a1f3e00f945280f745dc8c6918306be3d646dc8dbb08be4dcc94281490a3a01ec26a84cf083210b475d86ed094e467c8cc8039276a217c85887cf257d467e2468c2486bf0d7c03c917686bf45dc8c6835f184b) (ReplayFast.packedGroup 6 0x3ec47dd85e70caa154c96d842d1a8659fc1fa80332ace4af4641c6b1088e1192601c54129492fbec28911496df3eec5b78fbb1f622fbc7d786631f5a350469f967530b636e400793b70bda55647d587e9253d2fbe7dd8fb10cc6012c7d692db085a00cc7878bef1f7e193422085031f6603ec20e80e92f092fc621b86ed096d2fbe5f58fb71e763eca5f6c431217d2f7626384c109964f6a5bcd49d2ab25eea5bac45d23592dbea6f8e4696d310847d94b67885a0fe25afd46708b659c25a7d76d0d2d2cb601985ed28f6154c1fc83fd0c22185422d85c10e1e5ce2595c657277120be02c848b0b65110e018882e819711fc065852b02f2110a369c49d012e03b43df86d2963b0f14375958726021ca4c30872695eb0c7436e4aef8df6044cacb4aed8776505a574d8612fd261f2191c6ab06451ab60878338862f1ab418b82e081bf037caf54ae3888a207a44bc25d2b4121e605f80c305aa054a380c5050e0121be6b084691ad11c0620e886e8dcf0afc16184b117b9194698d818e89cb1ccc272442f885e367a30ec4e7291910be2178d7322b218748d48db28c3b10bcb6b8d72885f60ac2178d9e8a2f432486f8c9a885f18742178d9d0a2e40845c745178c3a03e488b8da6885f368c30e842f1b5e0bcc0e282e7045a342c07c868105e21a2417a82bd07fe10743288dab0882140c28a85170dbe0fa46a88101285a03ac30c9785129625d44b0869d1905194617a869507fe11d46d18d0b083a18742178daf05e60714173822d057a4b942348b27038e32842a98db28c3b10bc2168dae885f0bcc0e282e7045a10bc07c86930d021a5417a858730ce18742b1860d0c06367c32884232b9e0fb46d186e108ea367496786e700f61b345ae8b4515d211a431e987d1b551b9e6d18d0b05ce0bd429085151aa204046d580eb08d2243a328c58705e60b9c1168d0b01f20afc15e86e90f064e3430c8da308422bd45828b2f16662cc435086e706a21da4328870110f2225a374c6812b9918762c382f3038a0b9c11680f90d02367c30e86e12b9518762c380f90d261a0417982e708461b842c0889a885f36cc17381c505e61ba41178d9f0c3a2b8c6d780f90d020b9c21786e10f052b8e34982f3305e160230ec1c5309a367c17382f30dd208bc6d780f90d26619c30e85e72b1210dc5718ad70b02108c22084bb1b4d2b8e07c8ad90d020b9c2c886e115b518763748daf1a160714c2681831b160b9c179822f30ce2b8c2a09497100a4b1c07c8ad9271a36dc30e8ad695c703e456c82f30c222b542f3981f158b162456b46e99b66537c6d98d9f0306071417982f105ce08b4a458297158a367421486e8958b367c07c869305e60ffc2c2842d0aa6177a374c0f91b3e11045c792831d1659d207cc0f91b661ba407c8daf0cc6367a07ccac501f209a4c268d86958b2b8c56280f904b20b0415e8aed0b9e6122576cae31b7e2b1607c825905e60b9c1198ac495c71ba407c8259005a5edc1158e1b0dd203e412c81831b291ba607c825915c61ba4c264ae39b66161c07c825905e60b9c1348d8715c62b1616082bd006a07c22dac51302d24e92156c045171e170420b40f9b0562bbc2da8ac51bc20ab407c86631c3e199471482e70d021b74178868f0e964e3457682f31a4e08cc111841f163a10e470586cd15b62da45a6860b0eb22d3a58ecb2d0c122b32577c5b5055a03e43318aee958b0bc434785b5055a03e4332874b0cc62bb417982e7163a0fa421f807704662b145958f632f2d2b1617382f3055a03e43318077046610f41788665163a0fa434086dd0b6a4e3457682bf057a2cb4304860703060e6414782971b1a0a045624b2b85ce1a0436e8d6b1c420f449754b1d80f20ab253fd2eb169e1d6c3b6877319c503e615680790b6a38945768a7f1bbe03e470d8b113056348a588c01f2edd03e657682f105ea0bcc17397eb055a199c71383e907a20bc417a82f305ce5fac709982b085a45649b98d231b0e08b469d80f9043603944844a7f95da0bc417a82f305ce5fac2da8e25055a191cb12801d1622199c2148e2730de0f442db85c314fe01ac709905301ea5fc253fc2c1057e1f643eb882927560ac413f828100ee4a0c6cb8d2302b2093cb148d8730d209bc69d8d2d14fd2c4615685b515df4e345814aedb0560ab457686631b652bb66858aed0b6a0ab432382f305ce4e346d7823315de35ccc338b031b3a2ba420f931e9607108cc374aef9ec636ca576c2ad0b6a1a0417982e70a8236cc3318665271a36bc36e982b04665eb2574cdb70ace3672562cac515d22dbc5f886090b162fb2574c58d0b2e2de43048c02958b2fbc5ba8c070c12168c60042ad855a2b1417982e70bae08bc571d6d704652b1615682f305ce60ac119822d0b9e5082156cd9f055a60ac6888223043637c46df8d76855b367c6fa85b51bf22b8c32382bf0cc24e346f88ac51b1e60f4bcf8183260e031c13f860b0c1235dc57482ad15da2bbc20c8b2b30de1e8c58e8dd095df60ac41187d3004e344403583692a392bb65918b5916be1e8c2c58b6695d30afc15e8b11057e0af41a5835d15e12b162da8661271a1a0417982f105ce08dc1408297158a2ba43048ae70b161b845754ae38b6a1a3c17982f105ce1d2c3368df91b3e37f457782971b1e0a045768ac51aee09d41f28ae3018d))))) (q (q (q (ReplayFast.packedGroup 6 0x26ec991943315310a262c7889f10fa21ec41688a1051223a454b8a910d36127436a42898d4a071c164834f13862724462849d2b3107fe3a5862f0e9a569c26b934b059a07fc55f88f914ee2adc54a89c71576169424e81c7051107fe0ff8b4913c22bec5ae891516a6127404b961101924c4a0ffc7e703fe33a44cf8c010da6294a0ffc3ad056e1aec6038a5b134e07fc1a781052c2203246a292a68d77071c2d286bb11b622b61a781051fba197406346bb8d760eb415b80c9115a2924500849d03fe254ea9a9598915b0d3c18788ad03fe12745fd47e797aa30ec50689530da707fc18742cd953e30544ad8c5d14362c2c62980c9093a1a7404b86d301da1dac3f38c5f105a1bac99182cd038e316237bc6f7106650743a584b126cd2a7e54f86f7106653f4a0e95310e954136188838507c9409e04b86a106d204e2812c63d0426190280fd53923c140668d0801aa02f179c32a863ca02715644a44fbf8cc25ffa7dec6610e12183a7ddd68122292f361a889ea973b2e745e64fb98bce574c7dbd43525793ece2a892bc9c4f134cbe18e269f5f01547158e511f5e3ecc72a4fb584ea185a7d9ccfd19f6396c28e928505764b8a461d28525c6513c4614faf80aa101cbe981351f5d2da63918b689f6309d4bfc4faf9c56393467e8cfb3026396a7d6d28508b24ed27d5c4a90dda134a5b4d33716d25d827b3c16903653656387871f293a157c22d958d1b291db623187248477336c66e876d1909015602a812b04763d9c7284fa98a3e5902714d4d70cc238a27b3c12b026201d42034f5d8ea21eb2787d67108ae1174b45803f084e00bc2548dab28b2553434b4e8b8c5e1eb2723d2cb23ae0ff2714c5512ab9389e2a8860e80ab04c4095840700f201540958fec9c4317b413993369c1750d4b724dab8d921b1c2074b3184e22cc26c2c2bb2d5d0156095805504763f2a29dcd852cd11356391871b0cd1015602a823b826204ac03c840680ab08ec70581310256101c09b8123018e3fd46a48d47004a0244b3087231fe23cec7f0804509aa09fc29d8ff30446108402a87cd1052388412c8dab04be2dbc7e34e219a92351c71082af086e191c25384a91c4b4124307423b9c1604c40958407026e02440918009006e00e403c8d471a92031c7f0823b1fe638947fa872309a938967fa853b9a92351cb3087230a76388421b84a70aa2183c32a82ad2e4211ca710cd491a8e5564be1453b84e617b49b885512f7508ee6a48d470122088cb0d87c70f9a4adc4148ff50e46135413f823b04b236ac12f8b311f8d08ee7fa82af0476192c3278fc71fee368c7fc44d5a506563c0b284d509a2115c22e965f1ad250d45c784170a760fbc00d4e1f8cc65e9a705c1310256101c03c8fee9bc355646a14dbf894e12a4a2383f508ba10d4a1a856f0a7e005c2094ce599c633943b68c8a9b6f00d4a2785590a924a8c1fe4db38f92586a5e4c399051e10125cecbc9173a1d545cd4bc98ec21d6c5e44bcd979a2e7c3b68bca9b5f1c8cbb04dab9f9609a47e0438f871e02fa6d3c03308be0df26d1c71904e64a5a6cfc4a50a224d242664d9d87fe159cb018cee9b2f0c4418c81f69b2b09d4c4248b5861222d20dfc1bf051659da6c6c6b305bd362e376939a9ae70bdc1748232937326e419c89ec9ad313ccc1140b3816658321eac13d07a935462f386592d1d353e25296549a97114c7b34b7981ca3d72594d559294908265948b791a9608226a6c697011a5e326a5d68920d50b5e0a2956884132ca412c825f206609ac204826920462de4104915920d5082673a908d1a96417c16b85f304110b5e97e80352e52584c9bf42099ada35bc01a85f50bee06ecb94937f03f208cc94682d71d52082434b844d082d2de612f8b29206609ac2048269204617dc6b68d6f04b22de401a9159276a423403b8e751a96417c2118bf5088a111c224840f274e10dc45f981e9a97007cbb7939d21252de6594906a8bef17dc1999484965309a45948b790abe406a22cc08708b134feb638d5688b300c40a682d508b203125bcc25916f22ca413582690abe34fa6a0c4ad086d34fe80b81830aa6360c6a585ed00ee398421b801f2a6e34fc812976f20322c0c58a92cd2ced34fe32c82912b124fa476696a496f3097c59482690abe404a594c26b04be09a412c8b29205e0964134825f04d62ca45bc901e9a5b0cc412a81c1296d2de612c826904d6097c594904d16df57645984b29965217b430a97bb0e3a405c01a9285037661eca3681f896d310d4a7995249653353480990271a9e2de2203cb291f56101c12c8fad04d23ea45988fba9667111c21b4b318bda4c1c0dd855f006a564a594c40704be3eb2203cfbb1f622dbc7dc8fad1a8234fc03b8e47165219642f392bd16623ebca0f841f00721f1442a84071f6a159425484a70c7a4cec82494a525a12cc67d88b29257a2dbc7dc8fad00ee391c111842300922c0c5c79355287e58f4225823109ce4a247d9847308420374485928301d20a4478781c300661032594cfb100ee391c5b78fb916d23ec403b8b6f1f5a391c7dc8fbd16223ebc211943f0462192c111804508262cbc566843f0cca182c5948fbf16661dacc448b30809301242bd84129a17196432048958ace0a0444a46238502188a5b7cb6f1f5245647d84ca1902e4aba5b7cb6f1f7a) (ReplayFast.packedGroup 6 0x26a60a58fa8931314446a749718d8638424afc03f082125761b08c0c91ff1d9447f495b894a5c324acc27516dd255e1dd8bba8d3b1a9c34e495586ea2bba4a9c44b1ad125461dd974a844f4e741134947abaa4b0a049c809012524ee021931487f710c41fd48ff8c8e434a092c125279523e621a96d291ef10d4b6848eb84ce57c2474c1b107d1233e2e991d6915b0edcbdc417b820a05ec20348ab876e0a5a454c3c7260122860cd8072913f0bac96f489985ce1a0436e488da686183a441d10b284a508a43ec20b0b0921ee18c960e90e31ae417148638016072a428c491092e2d3241fc855091920f62b3927c907712bc4b841eba8260ad20edc1db03d6006a41ac2ed26a120ae8d884a08ff72844507876914251fe6c1a834506ba287a3f3cb9d17d20d6c4f797db11191f0e4f597db13dd1f0625592bc8f7f129422e8457203d1e3633f8c9e8efb17b419882731132095237bc33104e656da0b1c13d02c6569a378c5e71a151b56a7e832a8da73cfc12f8f4c86af5b0409a83568d7f4094952863c8d771b1c36187828d3b1e6457a4673895e5652315c62b0ce62f043ae8bbe8cef4b2c3c1467597d209ac03d46738ec61dd45e5462b97862f1c3af8bbc8b9b1e043fc82e926011696c4e83f88b37030c1c796328b2f0e54235456b939a32cc5aa859b19cd150e13e853184ee12762f6860e8937018c9b5446b899651da1e9c30d2c924cb40ae43b183564ec21d6c6f10e590eae97d8491093a2ed21b4c20920850d5e8e196c0807b00f4b8e432b8962627a187c5bb2c050b9633987c105910b2e35586a907e90a2626592ec8347068c9d8415d874a0f4a076c4a509a1025e04b815d07ba0a243c886f501da4d2c16542cd8d562bd2165c3bb0d8a03e415a42b780aa3e1215ad50100e50a269b383bb0f222dc43a5420189a2040a0e3d28308e905763c8815d15da4d9cba0415d87761e4407681ff0dea4d2c5e983bb0f22025c07683e9038e07fc37a874b0c5e19649a584ad086a0dcc36280f902ba01cc9f88697002e09e42a7853e82bb01cc9f8801704f215840ae41ff97fe10da0e3c3bb0f220fa417580ed012e01f40e3866d2e1e09cc14b41c78c6637020aed3971b2e09e2076c3bb0f2203b43a6874b09ea4d9a09cc1ab255103be37a8436812f025c076c6f516e1025e1dd8791209a4ce49a683e70356066c37b83e5060a06c40bc878d0e9a4d2c3a584d70c5e03b416681ff0a82182499180ef038e30ec52d89a7157e33c40ae86a1020a025c09c41c7838e10241ab83511419071e52e8ac118121b4c4d4415d869e0d4452e40ef96922bec5ae83ab059503b61dd8791209a4ce49a683e70356066c37b934b0e961d341f28305036205e43c686bf02ba071c30493230b9a03bc5828a6f120e2c3c5788ae10b2e080c07640ef8d7e080414482b7189e30644ae8c5517b6013c24d82b501920ec407742b784021afc2cc82b7181e251c60d849f009e032434c88a90da90ade0768957119e0adc4af40ed856a0324172849d2b3203b445080970f8627ea172ca191896025c24f80edab321efc0764289951e2a8454d89bd11d62a8c2cc83690d75071e30c82e505122a3c5508a9d137a23ac44f81c710fa20b4a7d42898512080435f8619061e316c60c895d17b6227c15a80c907590c3e30c830f1822251c609849d113e1a6cb96430f84021afc30c82b5065603241878c5117ae227c1d6c3b110690cae10086bf0c32256449d889f07624d9c44184f1107603344aa430f856a080435f849d2b32228443d87c3113e2f62172c6bf14de241c5838b0f16122bc4570869d093a162c15a82030f865caa144c5990b1e316a0aec3bb0f22413499c934d07ce06ac0cd86f726961d2c315862f0c321d34ad384d707ca0c1417581b102f21e34362873101f20f24144830f05ca18240ae93672aca5cdca77827682bb1d3437b934b0e96182c9ad860902f21864144862b2b4e0eb413b8257002619f4304860b040218bc30c84d70032070c05e9367046e32c427888bd0a620cac0ae43ad955601ca172c79107764d2c3a586f7117209ea15bc76b06d22fa20aec951075a0adc35f80c910760b9444188630ff615ac0ae8677020a2824505848508d50cae1d682b70d7e150c064883b05ca1edc44188ab0ff620fc2b5815d0cea04141958351149e299452184832b31150e1d682b70d7e150c066883b05ca1edc44187fb107e15ac0ae8675020a0cac1a888e08a87262446b86b5265e25ea298c2010d7e227c441947f019203344a6889f10fa21c4298858f038e1a942a1430f875a0adc35f830f0b4a1df44f28aeb1232080c06492a72c211df61d682b70d7e162c45688c713a22774064849d0406254a187c9d3120a2bfc1878ade8b4b096432383ab17d2101415988270b4a22144f289190efa041481345a5859627744888ae5061f080c18743ab869e0d444f3932313bd0b2e5f4876b0812182c3048b5885130a244db8a7b14da29cc472834f17d21aec3b5858b14fa4c8c53a42898512169416588fd151a2af44e4809707561824991834f158620ac42842cb8d3a16643f389c3156a23d4545834f0c124c8c04b83ab15720b2c415c82b107a4c0c11b827a8fcf1f9c4e29323139631347ec47e7869e2fa43b586bb11ee4c8c47f46bb8d3a127404b93412b31169654b8a911526)) (q (ReplayFast.packedGroup 6 0x272c6b992faa6bb097c891532fa65e1f629acc2ef0d865d9c6ff95e3214e097c5ce53518c6613d4b87534b889e006a9a4d2e328ee527256fc087010a12da394c6ed15be1ca29a0ccdb087632ea99dc6bf0c1d15ae4e0856aa673191caa5532f90524402576c64f15d947368e6840497c32f840635303a6064cbc76e4be1879e5d1c81c49e588d2261a056c46918e902ae0de803112765db40fb80ab015a02c45f049df93c6277c2ce89e4a65f4c0c756821d1d054cb6227808ea64753c43a6816f06d6005408c531f8abe5274641860ea62b5b7ca4b4a91952209da989c7410a2a13f2981d1d522e20884851530185ce0bcc11997b6a5fb18cc54a83c71b812f665ff801317b14beea0d81f8a5d70bdc952933aa27b4e7489e52e5a1523ec2971c5e704ea58ea96fc55f1f69280696f8a011d254b7e135825f1d294b0e2aa8c58a57753f43d8421184220ad21ecc14b07b206ca954d5fb28394a9e04180b680bf50fc0dd8271166261ec02f8abca52f04c47c94c9f837a327a5f7d49d08c6116ca69855f17dd0896a4e84630076179c2af802d0dda1ca49af8657282206f4bb6963b044a02c40fb4fb58e463ed2230c4612a49319e36683d119764b7463351e188be50d4aa78436a38712ac0a284370bde4f1c951808d08a246bc08d51b1829a117c7d58faca35b01944d55149894a2bbc288871b0d924f6a888c2752f75437e3919630a1a7179c32b863c822b00ec01681bb1d7e5c2c9ce801b022a4fe2628c65718a10cd6a27803507fa5cdcaaa413d827a0cd408e50a988ae5272544c0111511414e2f59532a09b17a4b9b5027a87e00d42aa81bb04e217b40fa85d72c7540960fc89cb2835405e22584709fbb245c03389729fb35c9c5ec8a909f9f17b4139936e9f7f42e41fe4bd98bce2f627dec4ab274d3eceb5582492e1d3ea682492849d7f00ecbb24e8ba34218fa708c3c706d5367e25589a89b2b0b1c09b80a29ad35e049f44d4f8e121eaa1eac16107a9351623884a70999342e35c846499e300bc21883f707f211742a392a299d351bcad94b2b8bce2caa673d723197532ce2628d428e8f1d1c3204c9f8bde14fa12ec4a5271e626a094c3cb04ba04a2311c5670c4531a630a87190cdd318675f87cc98bf0ba416d483f907e1f125fcc717229e38a25f0d74f2a810a6614c8be087f700b42ac822b0862562c9c18bf929be09ec1fd4c5dabea5aac25881713011316e13a95f297f34dfca3993d2814b00140524ae18bce195495e95d315c215445fc4c558956315262cc5ed04e65eea62ac1450ded314e3a09733273d31462f394a496ab179c32a95d316a9313e1e596ec989b152ca554c4ba6e6558c2194c3ba71e55621e7cc0100f60f3c2024c1b8aa63efa40bc281222a205ca214c1986220b6a60ac45b2d9a511a5fdc5f32a722fea099c02904ce04ca609c00b03a52a8607d80e711b904ce0998aa0981f57549c74c0d89fa5aa427c4c0981ca3e12603c02328a52cb62f68273066251eca5b430384e62cb207bc56d310503ce079830301ee5d52600c3cb22212ffe148825097f7574c95d8436825304a49ae4bf98e46183a5f7c2751b2a18525edc6c70d861782196c32d051a094a5ecc27328f609cc6d185e7257a0a4476691df2cee0ccc0e091a10d2e19142568a949523179c01d92bd05225d94a329397234218fc32286571521089e138822697af12c4be8939297ab09d45fc462384ba188a570c6550bce4af457085512ae619f42b6853f2b9209da5e5d7cb30752f06107858084ab520412a4bbb8df60cfa5b7c567043a2d6a5aec66129492d66a2783f907ee153c9514b558bce4af432a986115c215442b6860f294a5acc80b4b538e36367a587c26130752c2e1dd87872b0d2c26a8f82b4960f129c22b8bf295df1294ab64aed879a0aca575d38727ee26ea572c55f0c2d2b862f38fb329612b7e33f84b6958715b480b4ac18502086c12d8bee957f07d40f981bd0d721a5a55ec0850066006a55dd6dd055d2ae609d9662956f17b412b4ab58d720c4c170417f82fe06140c0817d11b11136225844d257a4522551c6b528052a8616396f703a512065508aa3190e120463d4aa38932121c63a4aa198d2318c2418c608153131c26283a0814702a400180a2953f0e4443f4a9da9fe1c8cb774a9ba36e618441943d38eee0f4a10ac457099d083e107821500352a663c09300952f1e0c96695ca952b505c5b8874c9527572c952878289c311a42704a8b9e0a08747474a7594ea2a2c1398eb6952313d437a93dc951f40f40938fce951701dc5454a8d9d161eca545c27322e529f62138b8e94eb09cc13791d514ea465a53dc4f5282d29de21184113146103a53ac26f23aa09cc539c221215929be3df97be94db47548c78223044242a21bcc25706f2094252ec2132ee922de21e866a8da30f7c3d94699803e4d64c4643a9834a2972186c699061a1b4445b83a894bb0e240ab4a5ba4d24624325926c94a70bb49f04a4fa0ea03947c44a4980ce08ca521c32b029d287eb198147062d286ea1880c6941b0bac17b937494170bec1f4415d85460572504c2ef05f60f8a3cec79d07cd2806132840493f70ed419d49e7a03218f24e6c6c30d8a1eaa4e5c2ed05fa08ca4e4c47501ba13f24e3c4352af127160bc94288def17b437b49bd8bd63ef24ddc25d2ea5) (q (ReplayFast.packedGroup 6 0x3ea46f68bfa999b3ea42f38ccca6df4dbc7d453759f5201d46ad8bfa9f5302548ad90c11ba2374c13493750f82618495e8fe123ce12a4253807520aa056c3f78fa91ed14dd604a91e497f72fec2d2c02f0b494dbe78792bca167096430b4ccd807e333485984368b4b109c6d585a4a1675a2c2138dab21654d76015936297f7567c01f9671084e1044024844517f54d6609a91a2a6970f2cb6d532385d60f8a98ac82915d94b46a0a806aa12f61dc13b805d26e13a2e1768cc38d521b82431c2c7026e218a5e5c26d17952fee97a91d9045e0bb42394bcb84d21012475c277165d09860db8261058e00a45e5480b827e12ac5488a0e814f00a416388eb1016029a5eccea9045d2f4e7458cc290c7218c0534bbf804e009479a4b2797a60ff2548c2e30d721c7426949b985860af417a82e73059209e2f382910c8a18fc32b8a9b25a20f1c9f845b380aa04bc78a43719e6a3df47c1821d15d90dbe866921d1eee488c013821d026e4c5204ac82706e202541b785e7257a542425584a90b6600b4b6b94b3177e2c9c0639157067e2f841f394df293a391c29584bf0982289c5188a17145e1dac9fa45b3812a0dbc95e84a90956129c2f3950907fe11c42d98d5f1ab6419c8318469005e41241fe8c51250a2f745ba906f1e46141402a8a408b670dc41ff809506de4af425585e72a12537c5fd82690952129c84b89b90b66106420d8df31be241249b649b9a9be4af425484ab094e179c6f28de71fda4c8c0178bd92092049c0ad80c715224484194946b137116ce13492bd095212ac25383ff0bce11a428395291fe635246a38bd920923f1c62885b31ff14c8e6f28de71fda604c0ad87ef1eed425e13492bd0952129c2f3950907fe486c9178ded1bde2f64824841b224a31442d9923497f7406c6c190cd21a256ec7e04bbf98a2195c2a6855d1f712c9e95e84a9094e179c3918275222261dc309959525fa4d62421c07520710dc61b89039104f01d404a4371812a537c8b8836f22d6106c2f3950922de11a42839529257a12ac7e54095904e02541b88ead07fe179ca5690a3177e1f1442a916b091a210a413c371085e209c0e28ae106dd210ea84916e904f0dc4756836f2ac6209a1b8cbfb038a0dbc1ff85e7212e3b5c1b88edd04624c0c219841b2a123b6c95e8469094e11c4593437184d2009c2f386550aa6558c6a18b5d1c6e1bfc3918ee3018e04dc1e682c700d6210c1b8531580d64b24576509797f609a41b783ff0bce00e484b843326e645a48e987c70f8a54243e98855257a62342558055262945a620e841f2439425e01c8bfb04d207141b785e70caa425ca4585531a861c8c38e870d018e09dca25950922d2474c3e387c50fa62154c468137262b56cc7bb84691ef545a620c841d07ea115c6e75097aac60dba5fdcbfb1d060dbc6888d1307fe524ca564c4b81be11da5fdc36f07fe179c6258827295a433479a8f3b2a124342413c0390bce1954a458d430e461c744138d77219a3cd413b8f3b28962fec86848278bce19546a18723018e1c3438e948b04b242a4a1f85490832373c7ec8137104e50f27eccd311a5e1a5a6e7cde71bca1a5a625c36f07fe312a641d41112752b0e641941886df37ac6f4916d06de025432a85e71b9e3b645619123052218fc2b680330aa6350c64183fc958737ac6f480950caa179c56190cf0a923a2e6a1949d19071bb49af4ac384be00e46f58de9012a19542f380330aa6350c1fe83f90dda10649af91d30ada1f1c31f92b72f810dbe04a86550bce350c37f94df1db2522c12c8f79004a45b495e8c83219e086c5619123052209cc0638137058e01ac3ec880d108a072ca2b836e9587025432a85e71a864af464190cf0dda537c76c8039291609647bc8deb1bd208dc0db8277072a1c641c0871f1d1612cc9918ac30d2d3a2e0128fef00aa526a6e7d4df0129330e21b8d431907320ca4e4095812a45b25dfd17129d23ab2597c5e728f6184430a86572cf127069af83fc928f09a412f9096812b02549134225883a508a04ac0950bce0ffcae98225177e251c2198cc304624c0c5978acd1bd2486476c941f0f8a2154635848d0aca48948b489c0928f0ffc04a8225177e179cc158bd9128e4db4308860f083209dc38c8075245a41948679219224616ce32785b2928f60ac5ec803b005e4af42a58dcf128e4d2a112c5e72ba64af4a1f855f293a4b8c219860f088e60ac358822508c9373e2f392bd3056574c35f86f52a6e42cc25b4bbf8bce0964134825f212e0a447459676910b507c413d4253119025691380950836486204ad227177e195c07c86470bce0ffc9b7809517b2433c90c922d224616cc03a90648b671b3410e83d10a1644044118825104e4adc434888528be16cc3bf827f2e492f660178fd8977f195c1ff94b3287e527421991d700ea14b49ae9065243248b41e8850b0d9a2efc643827507cd0256981865701f20ffc9b78095018e2f643048dcf219e3b647bc922d058e54745764bd9812a0ffc07c936f257a179c98a8bff0522075400b966c812b0ffc07c936f26062f64304827301292f661ff80f926de37ac2f38bd9262b4c0c1ff9315012b373c86791231db23de401394e9036e00e43e3800d0fa6201c04a988ca62b15048679123262a3b629b7c5e704b209a4135825f1af2031c5ec9096a5f7) (ReplayFast.packedGroup 6 0x1ae40cd8155269a523ca7881130c6604ea0cdc1cb293a55dc07c96c70bce10dc22390bd0182040c34b86b90cae475c01a8b2f00fa148ca59833903364b8404b89fb25062a243188119196222f430e926a940b0e8cbef4777a65a4af219cc1b302c232c419c87698ff2031a291c657008a179cac78631082e148c2738436847708ec3b48ce10eee32223b4c7710ede1da464347f98ff22814509834b140d233e0cc96fc8f730f1c54a40c18182072c0188045293a2cbc05881da8183072ca5080c08c3b4dec1d1ca4514d2299209dcaed150e30a45f440c18c3a072c6b98aab217a1ee432b8bcd00622954b6380c103ee07cc305813b257a2eec1d197c48c3b2f34060813b039600c452a92ef0f722cbc02286572d8e072c85e860b293a0e8e07c934d034e523c318863330de233c9af883b150e30a45618be881830e8cb7e83a3039600c4b638bcd0f72195c07c8c4503ee272c97080f9008a4af494186310526105c07880c10c3a06ca622c031003206e4b4a43a3979a059c0e596b500622954b638bcd0f72195c07c8c4525de31240fc81f70c164b842ea81cb01f25ad4622817914220e8c0634c4980324de2622c031010a22fc9d64c3582de0daa614cce5213a33843ad8c8698231b24b5e4bcd8396528403e4b4da87e072a576ca8708d62b0a570d4a103952b0e5618c3518ad2b0e561835d06a23112561cc110696308a526c2f31499295e648858b191d29560dd827103f12936173823330d128664fc96fc94235e7406347b9839652848d487b893f30f1c1e186408f73179cae990bd0f71277e358930c87471fe45088a0714260e8c502495d826e3de247fc55f039523aeb58811a86ab0d544fc8bcd13d920bec4392e719b61d84642435986b2277a413ca4d0eba29421acc3590b5629521acca5f0b42295a1a3ca1913e60d1c513428f86b20a3c4ae8c29069a312228bd0c90a2e42ac47f8769193116964b186bd275d0d661e48359051d0e3e38f861486e31bec19d436fa9fa592c19d42c5a3aa41020e5c1cb058a1f046bc8d7706de0dc402a98131e690dc6162836f0e46169404a81cb21820e3c98192bd1d06428c3e08fc1003e35e46bb882f00d64b245a6436f8b4a02540e590c1058a0e3c9818e832146007c063826b06dd0b1686781cb812a0dc46e881cb15c20b123f9c7c9083250f2162c09506e247920e5c5a5012a0dc4767915b23ca09a404a91e90442008c2f387c1257a3f8425481cb2232209c14891a117fe4e5c139833d018e35a4c3a86570fb24c548f741cb812a61848f392bd094e12a43e08fe104d208840118dd31ba206dc8248c51250a47bc7b4864f00aa1fbc035815b0fb21f4482a8829101a4a7457682b303964e1c06383c9058a0c9c391979886e347241b8438f8ae20114570986123050dc61c783710e465b1c95e87f3105f0964c268d848fe70e3cb6385a506e208c498180270f821fcc475806b00aa049c561882f2c4a00cc697482fa57a129c25498612d8e1694824981318a23ea462c8f4d1c6e3c8c7c18f3f1ef63ddc3238b4d0a0a10844118825256e1f24434945f04fe20ba561cdf130263df2475c5a5071e1f04013837126065b1c3f987230bce1f643ea8829101a1f244758ac3169a03e4c238d8f2fe6183a5a6d2bd094e12a4b6380450e46169482498131f52191c157827f250601f40ac819d12a61fbc43095e908ba3f62561c42f1d5a604c7a6961b22d523ae40688292d8e1c8c0138df122e24e0cc0986471efa0abcb8287ee8fe739446a38ff330263c547f680552c3650940354371818e09b4013838f0b4a4c0c1b7c5a504624af425384a92d8e031c3e0807d212e1fcc4758ac301f24124942836f0b6601ac3ec87d510521f2457683712c363b8a561d09730c2031c3e0936f05220a54977827715922b6432793f491d710bc7568fcb209204bc942806b22d63d34402cdb30fa91fce95e84a709525b1c3e08df122e23fcc91d904930ea0f347d493390fb11ee6561860e871f16943dc838f1db11ee6134916c871f011401385a504624c0c913916d0f7223ac1c786470cae20143f991dc900b3fbc8b688050fe709fc14887f3055d2016916928300fa05640ce87ef1ef2413c90c8a8716990e3e8b69319071e48b43278ad904e601f4891981126dd0e3e95e94d91fde37a4b6380270bce1c64c4c8da30c1e448c2a09497100a203496387d928be01ac13f8055024e4a0caa38f7920ca066437a803326be2b7c1c75319a3ba4c6413f82910fe7208c3f99122a6df4a0caa3816715294c668b68de92d8e179c8ee989d04fe183c15787190c9e48b2475cfef22da16942f380c730ea04bc3ec882915da48b432b941126de448c148976500fa066c0cb93748f7345b46f492bd2d8e169411893030bce12d49cd910d04fe0a4489188eb2726191c3dc48eb8bce031c13b88eb0c22185401986572632615c7bc539b808a52fc03e53938bce5b1c88692bd0c1e1c7c38c96b12d1e15dc44d53838c26183c13985412aa2449a9bac9e313a20a8c4ea536f846e0ca413b92ef15913ea62f3860f0e465b1c2f3861129625e6c13b4ccd84be42625a6c6cd169920be02292832b1e254c20b8b3d0aca20ba5fdd45518a116969b790cf1f52169443b8bfa8b4b45b4134802726ea33340bc8fa90fd201ac3e8929d2daa4e0cc1585a4a707)))) (q (q (ReplayFast.packedGroup 6 0x2934031923922ea0d4c2358723018e0f34642869d19b61b349104a6580c61d4c5258733244e19245324a698f064872166c75319ee1dcc3b58c95059a33d2532ca87141d293628292209497018c9154a499b722f9cb3a45318a62185a235c75319ba283c2358755059a336a191c137064528fe3a986da859b0b3457a855b2d7528762ad860e85bb157c16e4a0f8ea6337cba09335141d11ae3a9846b141f152411d4747ab6a4cd46a143238ea6292c3a38a3f064623624fac5092de6056cb4b87fc8ec748ac326916c8e3f429c1db971e81df56d407787488cab0f9c1e78c8487570a041d59651192a227c11b82811156302a1d5cc0b2e822f921b2cb1f176e2d921a9c6550ec645c21a7c3ab0e3d0d361a689f5170a0d3c5c6434d869a0d941a98c16869b28741a68a0e905f17a42c24827b10e20bc41387790ece33d2413c82f310e32543af8c908ec7193491c4747904e1dd43b18a668e1f10d425484a72b2a183a0d4c4cd0352134a36ec5ed04e2184a32ac6490c9e45d21b8c3712a7915263a7874905d219ec36e41cba3ae52720aac7710e1d025614a874680c7055403180951ba219542f395d316aa072c2a48bd2948b192cb8c4a198b0e2a4a509c587152d28168ea8a8a8ed35ae43b446b384b61aca32bc68d0cad0e3e965838e93bf1b144ef4a03b07e2fba3b0c6c91545095621a8254861b1d8418649fd863229221e9c2a307a523fe6a881548a8b12b4a8640f78a8a03da467c5f317fd1e761c5879c866b12b419a48bd8a9a41323f3c3a10fcd226601a9590912b18646ce4879806221e23fcd7632c0d024e014809285cb1a841724769829a2da2359c64b1129195e34193048c1705548da4529884a36fa181d83d060511be2888ae887471b2c9484335811611ba0edc2070c85055604a80631ba205540ed871723c90a6617782ff0465076e0e581db00c650fc03394ac83b723fc04a80631ba205540e585e703b6182c0f9987b23420a643868723250a0cd41778d8c8533072c04a80631ba205540ed860b11fe00d4597809500c6072c6e8815503b6182ca4e88ff03e61acc2f38c5b166611920f0d71105322c620edc09500c637440aa81cb293a4af437684bf2691055603185e70746076c2f381551132072c47f861504ea01d41f341558746018c2f3815503b7195c3a0933a82ab0e8c0e585e7113223fc01d94b300ea6184b7a815529e2185441d834104ea07840a9940d0ed105561d19861113201d4296803b2dea072ca5985290bce23fc0168063012a53c430a883b257a0d0413a84ad26a2054ca06949d23ae1bbc0aa8a051bc505560ed976d20324d7c65881550ff222f48d346ef951202c4685455daeda549a1d1c3a30cae14a62f388ff0c1d0e8e29481cb113200b446782750f824af42ae949d250a391c25c85e70c1e018c04a807507ce4bf48f78c29018e053c37783a28abb15342ae86091f711bbe09781371e2514a644c8063039602542f388ff119e09d403a85290dde0f9ca4e860f25fa475c61491ee92bb2a2466248cf91fe56a244cc06308662d32423c2cf07311dde6578cad0eaa32aa394d2eb152a1afa031d1c90396528403144c3834a06c42684063839623fc0318c510bce44443e0872905ce0bcc07c8a4d113208cc30780c71be216cc95e84c306b11ca60e580632d8e513c0e58063217a3eda031c1cb2942018a38fc92d2f922eca377d22d0dde4892387c2a700f51c260b88bd68357336c0d58cdc818332145de82a51695018e06081cb00c609d485e85e711fe184430a80f90e3e1c3c6a096c70d2d19ce2568672871f4c5c96c81f283df0b3c0ef81ef28c50a863b782a0818303040e5806304ea42f42f392bd2d8e12cc25a91a92d6256541c740c18396018c13a85e711fe185438780c125791bbe28490648a47058408d446b99be33743ad8c84889b196c06340638396157c03143b1939e27d415489ee83571d5466f419792ba031a09dca532fad030625b84472939018e09d80630182065c570928b0396179c03e88cf0356066402294b3250618c420b92f9293a0c5497a8103256a51dc19d8cb10ed1065eabb80630a46072a031c13b039642f42f386572ba6065c1b787130e120ec4016803f00c60194b8d96050822113434b43b186de1c2438985e70cae574c0e590bd00fa46a40d68199008a4a0c34b8b210f6210dc31d844b082d0dbe2f395dc832f50441d8413b839604ec1b781970dda11aca4e434597162e0c1a28b968a471bb49a4419781820dbc0ab813b0e261c2403a8157034e069432b9791032e05540e590bd0bce52cc50c9789235235321b7c13b039627f41b794a10cae01f49708523257a06cc0b481610e510dbe570813b13fa0dbc06081cb0bce01f44e580450eee072ca598d73108e5b0c377934886df2b8409d85e713fa03040e590bd00fa35cc4e580452966211c1b78777ac761ddc940436f86de0584161811893fb04ec0e589fd0cae182c5ab81f293fb072ca5089fc86df179cae987130e125ac41b797ae93fb04ec37685e7086e072c85e95d326921c4c8d492c5293904ee0e594a102752746c39801a867323449f78a2e85431dd43bd8c968337066c51689e3053e280a0cdc19b05460a844ea419b93a20aa44fe413b8182072c85e85e700fa0114b63957701f2195c291949d086e475c08184470d2e) (ReplayFast.packedGroup 6 0x6da62bc175051a4a0a5cbc4fd09fe12b42578c56842b11cc4a9821493a361bc4e892cd300d2dce5cb8b729aa301646a6c0e51ed52cce08184650bf22cca6a3c38b04f506de0db825b2349342e134825f1cf52e5ea858b968c6300d4a2780452d8e18c43168417086e4d94bb694349143563c450882699ef2a1413c91d504622b62672cce501d603a47974ce59f16039483b413996f604e2670d38f0f7d3376b6394c899a30f34b144cc5824e3eba660c3cd111d0ef698392ff26e20ef4a5a4a5584e24c1c97f952114aa06fc1de941a997f1c5480f4443825e3eba169c03125fe2954169844290bf217c9b94a87884a36ac5434cb182965a422a4d44f0abe4b920a1c1430a9132b607280eb1e6d3256163892085970b2c36d4c89891a20ae234882a98d30bf4b8b4c6192f224f430f89728a8b10943df953907ee0fd40088545288d105636484149823134c6089434976f147c38b8bb698b7117cbbd4c57a68e2072627c6af2831312687c964e965f2cbc57a80e91e3931162f6827326e245dca9b8c6897bf0e6417482e0949f36ac5ff40c580665064c1482dd01891be637c8bde8ec7293c075876297ff156c5ff4c3388b611ca618c68b28b9305e08185f8981707041284bffa9a644325f7c03328320fdc2a9843297cb32fc21a95b097bf1bec21b4bd3807605c47d9935c979b12c485d486990d21f525ddd6030b0640641fe82fd28d12ede22f9772976709ac2044a9386965682338c2e32c660b6c188867b1eb9027e1638137013d19be33880630cdd29962628826911f09ac0128137111d058e0b18054891329942448a9293a31044b0489d08817102c31e436386c60ac2141c5f3050622e25c6c4272ce25a2c2ad83ab08c92e2eb018fbf0af92e162b3846919a11bdeb5886f6970322149d144e388d2138a5b4c1cd22e52cbe0758af5a0763abc0728f4e882b1b1c20a4ae9805e4a148a5845f02860214a764ac3883e56ca545c5072789257e4fd92ba910b1ecc1dd87a890c7390477580e71ce91d8e0748f2c8cf319e48034549a9ce4e621d5c44512bd073691883ab21aa09a401381cd20d615248f58863005e1d8c218922927d64db41fb921f1efe1504229850708d204c407384e300d63fd43ec87d50fae20343ef93ab026602847e2840900fe0564bd24763a3d641ac86a8269246e0874914921f1586141c234841b2a523fd48a58f7f0262039c3b1814513b62f7c46b48638a9247ac8358ae91dbd15266fa922900fa152454541cd839a2bd23b1c0c704fa0b1c56895ff17010736918923f075648a40e691eb21aa086c90f848d28de08920e6c0750a3e435401382691dbe086c44280f5084a1d8c7bf80c7026e0b1c03587d90faa20343ef81cd1a96218a442d0d51dbe086c13492370462487c4428f7f10a6117c0a48ff52bbe031c13e812f139d221628f8805026e0154204871b2d390eae6fa8df724620eac8359229289e22148f58ae91dbe2fb491b921f0a0e11a420d95291fea2cbc325923d022a470cb0c852f018e5b645abcf7f169b313c01295ed0ffd2cbe8f58bed246e487c20d906b165e117cb358f7f194a039cb814b2fa43e41ac01a83f7165e3dfc0328990965f04c4073970310da312c23884772c5623740dd868d05f2051419d4ae98f9e487a442d825151601f21d5d23f1bea37dc91892290a3e230c7bf8ae923d60eac5f68edf1e76487a1d5d1eb1bee37d428f88c31efe48dc1d580c704d604dc4428af580ea3b7a576d5ed10ad2ba66fb8df50a3e230c7bf9825246e0eac90f80c704d604dc4028a8b1dbd2016111880531190eae1f083df0a3e5e441d54ae184463184b0d4ac3acd611c454b8a228da3147c38d86d0954711a44c58cd5092e330254bc67f237d2a4e24389aa951759c422b842726da1ad4787982b2d8e4f24191444dab0253721cbc39708992a1e294846a894303ac28384a090fb176c43e85e494d3037475f4a65994a262c24f8cd4949b018455a80689497114c6e5494f848e0904c1384368647109c0178a7d064661ba3b1c3e113520f7cbc885288ebb040c3b0474787121eca2a4c431005e0fdc22b8d750aae151c5f68f0f2d8e582c235d3cf086d0eae38d944f006a0f7c4d495df0a3e12a425394350f664ed40de87e525d207da191d6090819017602e93a686371cb4976944c83971d4c03181cb29be1d1c2a4956306461ccc2358723018e0c6c3ae850522d63ddc32683cd075632548909333204e310416390cc8ebb337c4ce864d1d5a45ac0748f4c86371d4c9a9882706360f9417c80fe88d71ccc2a98d432d7617ac2f4845d08ae373c2828cdf0c9a10bc6d0875c8647072c2a4956300c61d4c3a394df1bf237ec77092211f021414074875d0e461c74063846b293a114c265832288d7031c171846a8ebb154c6a195592d7515263a98a8700c61d4c0e5874714961ccc3b18cde88d71d4c77092211f02435c07482c7129e30dc61893530eba30ca166c6c70d86176a0e5c75300c60d4c532846b0e66283c28282cd266a1c8c0638549059a1c8c063871d00c61d4c99a83530c1a4a140e582e3188243341638f7683970b3439180630ea64cd41a981cb04e2209c890916b07920eaa2a4cbc704d645aa166c0630ea60d4c50782cd0e9e56d43a485490dea0bdc174860f099a157c44083ed045e29a2235ca6500c6)) (q (ReplayFast.packedGroup 6 0x488466894df064648748f1864b043a159c90c88691eee04c403587d90fa220a494e82b323720f2c7f68c55018d21a686694df243a08740138de51bce4a149b9914b3026150420c8fed018e16c4434987499a3295403e4b5da04e4a142a594b894ab487c8b58de51bce488403a8ed716ba157ca4e82d322420a0412f921929d655648888f77018e04dcc4687d90fa22054b228a5485a752742af803512b209c40dd82d303f12d768b580751dae487c6f29221219a2d74890929f158206dc091864d243a488c5fc921896bb433403a8ed72436487c8b58de51bce488490c885f1eee2d747f6961f095604fcbb880c729ae2a44a3c82c7026e488c3998a1496bb086c134801f02561fbcc4681590fb220a45ae921d0c965dbc157945123c52d762f6855316ba316491180c70c9a334252acfed2fea5682169c03105a6010452a53afa74e4ebc9db9396a78b4294757822122f94ee622d83f6a72f17cc9cb53b7a5420704a2d539784a24e5c13e8333066250da9d7d3a70be60fdc1fa801325e22a5c12893972ed212da9d6c5e72ba644329d1c06324514e66031921e9d0b4754774821d1d094e4e13490d4a3270cbc4fc8118a2cf082481d4c33a57600cc2118ec507f2116c824905318653d5e8b391931e763d5a619c03308463b1453b960918654e1e30787298cb2179c2a98728a707599441986f0a70320ccb2686f0a6f712145a15379b1365efa9bac0110eba03629b7c4530f853d7603a8eac9db701d476d45718ae23d729a8d1d72596333a9a6d3df28c14d269af8ec49a5b09cc6964bab9742249c2458baaa67739e40748f30a67300d46c144f180c641aa205c4f108154cb62f386592ba64d0c35f532382a64c6632c85e721560e543075317888e2872986c06318a21c5c28d9516937f05fc462930d137d4c562f386590c7a183c3d787a90b76330e18e8cc29967018c32c85e71b6632ccb3f474d8e9a1afa474c2bd057e0b9c17888e907351d363a6885305ee4a9254ec43b287d289e2559371086e118454e4a1d97ce287423249ff833610fc51389ff053e2772599d0b916654c3e2839264a61b038c0c68186881f61f42758635081d4c163278f0aa5cf19745b395d5288d404e2109426954f4b9c72a49c388e221b4bea4879a02621e247ad1e9043a43020c3c8f5154e061c4e152fd8a0e489247ec50f094a4f54b1048f38a1608ea478c8fd11e211f447949999c8e142c366899886371bb418d49c18be217bc4e052ef806610b497752f988be256a945d28b1e06106c76952ef96ce50041fb52e788424012948c0112521305e85c8c16a5cb33940738e42a5c7019464a4f11824e04c4788461d887e1872970c97d087e25fa962c0250262599a3fcd0530bda1fe46a098912e714aee01992da982b489c6f88df330252f9660a86ce90f300cc5f2826f2bfa25242fb930113960a642a793b526d64d7c0438878a5731074210905ca307108c2369182a54710742109206a52310b45b383f70a8e155c33c846508925e32945c41d0842483a940d2692cd248028eec1311c7d32a6bdd8461195147262118dab07ea5564b3d48a5818e5b6445251c3933210fc4d5475d88462fd43ae83f8a37f04c47bf4f0fa2b200d42118f0f17ea36ac3df51b5a94e3f828c1d3b52841040618082ef0201265e8a889730876265a8a8c647087a5e1287cc8d30876236251cc567083628e2864d0d1222a44920e6c647261e073285ec5ed2a724ad45c3463181f218c2113d4df044d113620d844c8cab05e432a431b806a0c6a55fc033157d1f0e0109406882b60ac20a435b86b61f0a431c76310c52cbe0258b2e891310642444cf1b05633c25fcc51f17f13d762118f5c970f09c45c341cb89ae072a429c43522a1195e34786568287214c0a150bb8cb24b8a5f9c4b317e51bc63788062a1574ae4031509dac7a018a32cc65900c515769be855c844f60ac11341ef857a07ba596c45d25452afec1e8b2c8b4b5c6c55f42c185821692055c68501552fe63308bf896b300d45ac46ef88921bba61dc4a518765292670c4a519c1425e37687249163475c965881a83f307d445881f8827b12d409e504d823e0cc41ab46278c9a189a619c0df1865409e2ad84632831401e3d893d90f653efe7df8421083a47fa7dfcef308363b426a5d041202a529c81b47f381d2260404f87f30fa9304e0468710813f09b44c087d90faa20343ef8d951a96304c04f4fb988ae4f3a4c0c0271301027e013809e9f6f053c2684aed95da53727d9c8dd087a234a7d4c3b72645248e49b89250696248a29dc41d0a7532560738c949ebb104cc4a800f17e93c4e21d8cbc8947142c2514f0f8846508401a8a7717ea153c22284731bc70bf42bf95d09b9f033c0804dbf8a2e0a3c5f447218a361c826d9c42d2ce515462f693710aa252c25d3c50f01d92dce2b3841b174d0f5e1eb9651150522a645484fa8fe311a428287f0961f107c20d8e6c94d31c5cb464a0f8e66283a29dc0390a75299e0778ce28ebb42e43ae48a9915213e2519c80d161d2356366873314cd07860f08b728e8f1c643a343ab9466019446a403fa70200bc01f842708221034acf83ab08e629a48ce43ab884e2a5c1d5958a882b00fc21384152b3e00bc5ac968690832104b1f4d9d9446556430a4d75a9960b8c22e8a2293a32744b7d41b7843a) (q (ReplayFast.packedGroup 6 0x34b43ec87d7105221149d582b1056609fc8e881090cc636e47728ec32f660db472a8a8b11223bc21b6c4b3096a4d0c29886ff0e260db4b588327278134b673785ed1a2e346457f97b32f6a5f4c8138d2c821337ac5728e87004e372c1398fcf2cee075472a97d3002e0c9c03580730fa205640844dcb9bd639bc5728e871db2009c2f6843707ce5ecc03587d910520acc8e88663145a054cc2181131b9601ca6f5c0791db1372e00b8ab695cb345c68c82d28bef3b642fb8deb1db23fb4761827507a23be4332871915c917de7f68ec31db2345c68c86191d0e3fbc74e85f700f239bc94f97b51b965f4a7f7cfed1d863b646dc8ef900f20f447374fed9db20f2c6f5c0791cdd089e7f6822700ee48a2113c25f04d201dc6f59123044e433a7f6cef51a2e346412f82691d3a0b4c74349c9939210da30ac71707cd15e630a8ac68a9b22f40de854d303615e497d81f49f8f1a4433e854d1f613de607280a093935d144e344af8d1a12bc5b889c909f12dc62578b709c531a442fc8d4094073e2492d8a031dd537367c380e51dd1372eb6692ee9b7710fc5b24db98cca32e2668c64d2dd132e62f682732c5d311610e90688c2b2164a65861498174f3c6058696982b406c82a94a720d12ae655c8fc08a7f172c2df92a10a7d2ef62118ba980664ee46dd473fa0921cfc6a74b8d84d609948814b5f8e763d6257fc0272ccd2bde5d4843b17792bb6136812f31192ae68da8ff294b34aec6d98be71a85292eab393868a8b054451b4089884636ac2a287bf2a123c3c88b8ccf2a2217d40444a2b8c1211024c0c9811346169c48c49818b4616bc48944e58a1213920e9c26d13024a6c0e94a11808e09b47444a03a4aa3f548fb49498cd62da232bc67b0cad21de211915c90e7088c11090a48f8717b413894868bef3bdc7798e871d6206dc74e441780ea3b820b1caf7091e2bfa078c7df0f8500ae43480f1245201f401d802b1ef2009483280e72fc245b49158163171a537c01791e5244e2e2c20d84170bee448c12f952300d517de913922b23ca159c8328deb1bd20cc4622962b244a149443944178c96159c06381570796296446d8a39197228aa0b1d0651ef2039cbf0922b02a22e34a6f802f23ca2eec91385671472017e03288da805748a403e841700764d74015808520ca45b46f5922b1bd2537c9138b1500be031c50196cd2bea0504adc90cf16be149497e8bd9043a47942b38b4880bf48aca6f92270c9600ec9ae81b520ca5b3c135805f22464abc9d4972e80bf537c913922b00be058c5e990cf23ca48940138aec8a4709ac8854417a45201f48328fef024e45b46f5922b1bd2537c9138417018e280c867929f2246058c62291e510d6489220bd4df244e192c1e5826b2dd6448c02f90cf004e0874a0a987487ab446494f90c0865b3f1c94f8fc086073e0479a8f691efa1acc79f4197a45e3fcc08391e882c721dcb638db926e22d7c257832281e321a40cb80751db245b491580f124523de4074801f0606479420e80391e76014c91287c70fa64adc19691230502097c11e988d064e058a196c95907aa433c02a966686070c0c891825f065a433ca1f982508320014913432d95824a7c0db86470c9a048c02a9227245a154cc2d87190c1e004421a8522860725641ea827326e2433c02a8a1104d2201491340f1a45201d476c916d1bd648ac50190cf043609a407891e51622089460a87c706064adc88a912281e3051c03a8ed922da37ac9158de91b7230542108005224617b41ea8273082e06fc19680f085ab2054889426f85aa00cc2fb89492bfa09bc2ac85610a9e4c0414c869726be605a20bc273037e0c0c2f68033008a4dc462294d92df615fc20b9365089602fc5f883ed0c2928462a996752d5e111c5244197832e48a2124cfc700164aba0cbc869032e092244bc05b256e54ba002c22319a200148d24197818e01d4915916d1db209ac44b8f79032e03a4c4687d50f921f7ca1f949d0832292a44bc01f018e09ac6f58de9287e0b4c20c912305023344913982523ca372c50881611b9a2ae49128327091a5f3c44b4dcbb11a1f4442a9645091a3fbc6e6922499a30a043258223055e4694412800926ad29563e487df1b950926124922a901f086c01187c91012471c8e9424980ea21a412490cf14aa45b476c91e504364454407822494ab45b40db929f244e36e40cb424990d2092486780c700ea09b48b68ed923ca086c01c82250fe61f1c3e28f790fa62154c46848d024628449ca92248493448c86780c700ea21a41248ed9032e031c1368f7922da03a4402809f084a489a124c0751b724c0c52a8fef008a01d40b0939b1572092455e4a5580ea3b640978db9004e09b4434916d244e192c21098750fb21f443ea8829253a1f2415792bf04fe001c8d9928290d337946f3921f10d22954866949d2ad6486252ad21f22d64884013826914aa448488a88150fb238a48318cd100d538a68b59115102a1f641348de51bce01d476b8ac1311a06dc3268123243a488c714921894ab487c4349475243121a690f916b1bca379c9108a5520c621a42af949d05a64484140921929d655648888f77018e0f2c44786470c9a52949114869a2d62954831921f244243344349121253e33460db8131243a4864ab18f7690d345ac8668269004e2954831921b243e) (ReplayFast.packedGroup 6 0x106403a803b079645bc08384691f962ba4b6c8f4d01ce019446b84c9131e0d841ae892b129a07b46ba461b80ea45ac1e5906289e3031c01783f709e20f2c8b7850708d22ac40c08065130d13c601783f70862288c2a080750076210c834906708b225245b482091d7e13c40394197805e0fdc2188a230a8259c403a8197108641a48319067128a11644a4869f04123afc1a9827b17291166031949d20da406c187c64b0bed065e063802f07ee10c420c9671144660ac03a845901e61a7c031949d0e2e152c2ad830f0c660d4450493b10f4a0f8c3c98319286a134c09181970c3611a48b7923321a2192c5b7461b99a6159c30d8aa32465186e2c885951689065e2ad949d00c648e40cb91711b062fcc94f94d320921bf48934351818e2734a1a84d30da611a463c8c7706a21e2c9798c7f162e186c2ca923886a331f43d5947918861acc1a880b318411b4e8b7922f2466192c2b38c8e8c67288c2ad949d005e0fdc21887a70f424cac31946b398f6259424b8c6c8c6700bc1fb806500ea518431984368d3f10c403a803b12922da403988750f4218b4a30843700ca18ce8ab84bd0671116622c80f289e309ec3198a8288b3031c03a8353059e141c91783a70fca1aa437082eb254a31c42b3923300c63afc5b4837104f61e541474353a7620f8c18e8738859f31bc63a847d08fe321cb238966815b064cb38807507ce2f84911906f23de074423b852b246a141c05641d180f600bc1fb8431247659c48f7923f00c65274a3a924121b21acc8964193805e0fdc218807503a2064c167866f06a605c4b4c8b6886a707440c98075059e41bc911815902ee3fe4252812708b2140c1a984d3029a3e0c07381910ffe1fb4a20445980ea07440bb84a503260b3c26683538e4648fa167c71b23765cc40bb4193805e0fdc218821103260b3c8b886cd22d50b3e01783f708621d4c337982b00ea0b3c43486cd247237cc83492372d325274c098e211b0613c494f9126859f018c90f86cd246d08461a980630e0648da0c9d671005e0fdc21887531c8e19bc5118cc9032608440794193805e391c337807520aa41a444a819284231d4c337850b19b6536c66a847f2359083654282791785074601783f70862288cb38982b00760744252970f00ca4e4421b853503fa036423a801b0422083412582970386018c8a4862d059e07744588459273248fc91b86cd0e062f0c34f86d28e07193c8b9469f935630f404d8cc88ad313c402a8f2289e301540938f1483fb129421b95750a02144431c8b710e95074601783f70862288cb38982b007611dc0e880f303fa0e9e03287388617209c4a441fd8d86391c35495c70e361334b2f853728690746b388477000603ce9cc8868800701d4295871b23761d4c01783f7086259c4511982b007608640fe80031abe415483489450412074409180551e4601cca5e80f283a301d48338d5f074e3c8c012806b0fa22154a6e819389e241b2001d671005e0fdc21880750a561c6c8dd821903fa019403387530a06288c2a0982b06160eac092800312922da46e088750f4218b4507833880075274245815b03261ffc3fe87ed106e540cbbe800b0006001c7b490c111ea0742245cdef30263dea092c0e7024a06543ff87d315fe48c4a4e90d0875701d429587531a923fc47f08ff308d20e9c78a80e712ca243c3d3821d16d24b7c7e043a780ea14ac3a9982b029a604c51287a716d10c2e03a852b0e3646ec3a9802f07ee10c4511982b0076048c03981271a920154a5e8f1501e7252414980f284333f2c42181271d0d07f601783f700ca019c03a852b0e361d4c1a18431083259c451180c90f421f943548b6925be21fc370806319720bac14b8e3b0606039c0be8fdd053e250a0bec2a30552240a064c06700ea05f41d580c91566125c55640c986160e9c0c09155019235646ae905520d221343db81fd043215a49528b408757019c03282a5130623c4487897b0d3e0e9c14f82a912821c0cb81417d80ce0194152841900ea24a44a2848b11e224340be829f05520eac49f897f097a18249de88b68917122c0c08aae928b4154234906692530a9423f847d130623c448c869f074e0a7c154894513561c0e30488b70c6618643818984854b2ec4494847f08fa24641528934925324a42458bb5054a2cea494c90d054a24a25d8ce9d1772125c59a82a517612ee65a282a517713a7648782a512553a1e7e5916f108645c4435915a9c7701d44218deba0564154834901b0d6641b26cdcd9b2371372e084922a9a5b5a64c198d1989563684c544ce7a74600aa65dc015001e02f2652c063005532860108f78903f005c8ce881e993b57446f180df304a46724d6c9ad0eaa26aa244c48919ce329236fc47710da11c4b3582ed0cfe1b7c24acc9d092a32ec24b8972892b124c24a89aa95cb03bc66b4a0f897a10da084c109141e01dc8b64a0f82123ac2408c46910b620422fbc21d089912ce12f8ca114890db630c84d70a12283a084c1090c3201dc01541099db20424326864b1df23bd47798079257610b48ac8e6f1dca38ec743813101ce4a7c04f8ec31b723a72084c1091de908a611496ac844f199c36c85e482133b6411385f702123a7414082b11046208495b8839222a3a1c8ac8dc51de6291476841099db2345c68c85ed086e2b947438deb1cde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x209c8f7923b00f648d486c830f248100f6176807505f20fa417e982b005e00ec031803d1d7e01cca8a80df03fa01965b4852b152a209a01ec30105fa0bb406d951f2a2a214c9d34003ace200bc1fb84311446019c17e92a506020be4176982b000600f414893a70be6019458490170c8a18fc3c787890e724e6201ec00300c61d4c033830105fa0be4176802f07ee10c4b388a23305600ec01e871b237645245b4977f010e022c9788a972a2a2a1413c834108e2019406d83990f4e1e8c3c8834f1506486a045c30105fa0be4176944f0a9e50d421b862d0be24f1c039808b2d521572043c6b72616153c0f79435277a01ca01ec06705da288c01d803d254e1af201ec06705f2000c1b880630ea6288c01e80870c5a18e45b481732741021e03382ed00ea0be41f18063060260ac21b94610952129c40e827d1aea053c1cb403d85da01d417c83e300c600ec039816d01ae09ec0a780b7072d000e3a9806706020bf417c802f07ee10c4511982b00ea21a404385111292527438b854b0ab650d426980c9015a070c06d80df007a000c0a740c985da288c0a682dd0d7902b63a9802f07ee10c40438511129201d45118067293a0bb438b83013056152c2ad943509a61b8443482f90a8259c498580ad018e0f8c0a7816d007a5bc40da824500ca03240cb81930219065e85181d31e99064e1e5826b17362e4c24b89248193031c03a915b20aa43047b4826725c502b63a9802f07ee10c40438511129201d45118067293a0c04c15854b0ab650d4056850310d259c4b4c8273197208640ea96770c8e0ccc00c904908a2119c43680c920aa479c8608fe11ed209a4bfe40c9ad3252744349671005e0fdc2188a2300ce0bf495284190a8260ac03a80c9021b41a422c906681930324a948ff71fe617dc7e040c9a45e48cc24590d10ace039c1348930815b0c04c15854b0ab650d49b89720810f1d4c033830105fa0be4176802f07ee10c4511982b02de25242528b09066a133465f972080cf00bc1fb84312ce2288cc1580750076019c17d80ad08ee021c0648753021a25240b7c717183d0436b38802f07ee10c451182f7254a0becc15803b186a0a547088645086a14d4ab784cd0e361c548f0814e819359c401783f70862288c03382f7254a00ec33780c9052a384432140c9805e0fdc2188e47010e59c401d8a2300ce02b423b83a710d1021e01d802f144659c403380ad00ea021c29540ad85ee5bd425296a302ea01cc21b8501051a14d406c847500361a34a8a949d0bf1021e0439671005e0fdc2188a2300ce0bdc95282e9305601d43a9871b07b614448dd80ad07860f1c1df810d0192252432297c302464e64092d06b23d648dc918886b1fe9032617482fb293a604c30497e6815b59c42888477010e1c6c8dd806707b61d4c1a1850305d20bdc17d802f07ee10c4511982b00ea00ec1b580f312920864a4e855b302608bc370856901fa03241f586b311ea251423483ab024a3dea043c06705d20bdc01783f7086259c451180750076021c056851108ee05bc1b58949293a156c11786e1032621a41e481970c120194152884303da456a0cbc71705f660ac511854b0ab650d426982e9005e0fdc21886e10e7e2c1ca61814e83270ba401783f70862288c0568511010e00ec0b7836b1292156c370982b0a960bdca4e822f0e2e59c495280f3032e064c1db8072832714441a8819307d5065e01783f70862021c056851102de03cc01d836b0c6625220c9c8f522b505be0568511010e031cb38802f07ee10c451182f7254a0ba417d982b00ea05bc1dc83c3078e0efc086879b0326252432288b90a6a5f0c13d814f051e1adc8f041938f360b74167410d96d21c5c2ad86e10f5502b6043807503a214aa043c02f07ee10c403a803b0ea60f9c5f0866f1c8e08442958c7319225bd40328869092e25a2033c02f07ee10c451180750326021c3a983e717c219bc723821118e63244056810d0a561294b87806700ca10dcb8a8b1f12d2323c24b85992439043603a875307ce2f846488827190a123c3b58869021a324a056c0750ea60f9c5f08c9118e602b44138c8514f6123c2668869021b1abc37580630e4d02b603a875307ce14ac27784a506be145a043c193018e59c4511982b00ea00ec0568197010e11dc0bb84ab15d22fcc160810d293a1c5c2a5855b1aea134c08790b1051e2824a6342cf8c121e9c147410d80762ba42558075010e031c01783f70862288c4a48b69274e21d43cd837104f6134c147810d2a0e35d2160c03b095600bc511982b1e32133c38587150e2e043429b8df70d2d021e01783f7086259c4511982b02e212942888be3095e10dc26684cf271e14d438a85630d2e0b04043814e858300ec00d950703720b040a74197815a00bc1fb84312ce2288c01d8197094a5c3c9cf851117c612bc21b84cd03fa14d438a80d90ac651242fc4197815a064c063802f07ee10c4b388a2300ea11dc0cb915b20aa478c8f383cb0a0e0d7434f8353059d0d76063967122b601d482a83cb005e0fdc21891e91ba6288cc158063293a1c5c2a5855b23da23d486094350c96099c269812322b60acc41187d315fd065eb388477015a064c063802f07ee10c4511854100ea065c30d84f103da210c834906708b225245b48ebf0f4209ec0338065054907b6063861b08ee) (ReplayFast.packedGroup 6 0x2843ed87e1253a1f5c8dc916f0f7e55ac0c6806a80bf074c001802b08ba115cc15817900d215a40ce88690386039c02f8067017207b46fb84b908d5019e01581d300be4db44348069033a070c073800308ae60ac01781790ad2114c01d802d018e1c8ca6f943f13a2019cb018a4d0276075420d888911a65f3495541d5804a3fcc6c191db29c62bfa09dc0a323da0f54824827306660e7a02fc1d310d201a40ce81c301ce000c015845d08ae60ac01781790ad200ec01680c70862109c1f681d51776316402f813b014647b47d883d48277074c001845d08ae60ac01680c703de37ec7fb92392ab221ac09d41ef98b2159c6f991271f624a7c6c141c3b05605e42b488690056000c6988f15038610c42138f7d03de3da20e1cf81005e05e42b4886900764db47bf94df13a2580c7be8a391ed106760e98003033a0fb40ce802d018e00ac0a2812303a621a40348003305610c421381c31a623da47be8f1503df21ac7bd956b1efd070e0e98069024600b4063802b028a067421884270386000c22e84573056132c434845301ce00940ea8c5903de476c3f087d700d6096412f8d911b3907be62c8145024635247fb8fb10659075607381d503db00940018453031a01ac3ec87d5102a1f7c8ed80a104923fda0e1d82b10d200ac00184531b423f2c7a6821901ce00948ed87bf0fc255ac0c695e4833b074c9b681d3000601a4091802d018e00ac0a284c7017250fc001845730561ad42608123189a10dc0e18d78817300ac01d8003305600bc22b845d26da067453e80b9150e553464e987317da207c00d419d90d200ac0ce81d5b056000c6fb8f7f1fea47ac3df8f5b246106768948003005605e422e8457305621a40ce8bed0a9e37dc34b84af0249067686a9173253e48f20c6d173022b097c89440b1815a45ba034c1d30006117c67340658c2e18545cc403f9f5222aa016c1d3007e0d0c001803b19ce0194b6b802d00d20f2c058826b07f6117c05c8135022a21a46fb8b5710d2115c22f85030a1625243df9509095e09ec2fc93b5037a07e208ac00302f2117c08a830105de5c9c6f38a091a6203f413d80e71249045622f802d2dae626c5ac8b2d022a0fb40de813384f607e205cc03b082a5a2c21389d081630194c0280b100c601a41e596d70076000c1a183fb294221a409a818d077a02e40998f7d1be60324aac9509245d063609a80631bf63e04aac80c90277542491941338c960a0444786231ed102e609a8d911e7e55640649509224902c622f800281475b1c6e940698006117c8b98da12dae000cab58f4d068645cc8b7806322ea000c229803b07f65284a1f886922e2456c20c80e70a0e20aca6e4065a14635dc6bc8003026a117c8668f3501924344ab590d4807f028c76c8069038a06740158063068609f4001803f2cd605e4292806480d300ac0bc813b0a5a1d04031802f0076000c0e28343026a09f40c680690d621e6c97683ad27d2040c2f896ab0c7a054c8ce95430cb501a603181c5068609f40ce81350e8200ecb7a8179005e000c099846303aa054c1ad89ef017258cca6694d501620f2c4fb93fd00d2476480c917107da53120eac03b26c65aac5e9980706761a2c764418d8e8200ecb7a834314a60f8c9d887a70f3e0c4418c93e923b24d1c1b8835502ae31740a9413b805600ecb7a817900c600bc001834302760f9c1f193b10e820c4418c832b00d2476450d83ed095e11540a992ed2b2e0d5209dc1790056018c00181c50686063439586b125da1cec1d681030656286c0ce827d02a60d1c4f7813b0cb506360bc806300060d0c09981d5068605e450d81c5033a09f40a9818c83ab5aac5e986d4831b0d6c4f789f3027702e40c688c88267000c0e2834310e2055c0ce827d06b5028e0e9800308be000c0e28343014604ec13e9475026610bc7a681d522de1f6c94e91b91a323f2a099c0a3038a0d0c09d827d0bda51d4031886900060674099413b81460d0c0e2800310e206740f6813a83ab000c229916b03aa3d320f6c13506860714438806310d251d42f681331e9a45bc163850713d6131c5c14133804e04d4229806b0faa1f5c3ef93ab026607560738d9482673dec54594611e29028e0ce8343038a000c43882770276018c434813508a600ec017982b29be04cc6d08f4d2206556416380e70c16028c2a08a330fc504ce22b845d00c60d0c0e28277004e04d40ce845300d6070c3ec87d50c1620343ef854107da04cc4e8830282770d0c0bc8f7f22e6487c1638c95079604ec5be41d382f201f20e8c0332031070e03185ed29a637ec6c8929f1b4106761a18bca800b097c0024197ae6a01ca0c9c815258e1f64410836300d50436001928300fa067443040df89da1042064c26b0191036e10e864b056503262838b4c816f0b44a098378815b4324919408b8c9a205a001c00300964e8c6e54067805e56743548b2100d1019690c906b23d648c497e952c807b1becb264003b05600bc03a8a232ce20fdc218806705da0be418080030cde391c1f4803d289e52742a79435011610dc9e3833500c9022e176807505f20fa433780870e9e14ac185408786020bf417c82ed16120cd480f9720807b0bb403a82f907d200bc723866f05fa4a941808541305600f404384a5161210dcb90824b02e6037c0fe408790d219bc03a874f0a56)) (q (ReplayFast.packedGroup 6 0x52949869049024633ec6878d151a3e21ac68d40c599664af42f386590e52214c855860f23421c8c25f93832946527a000c07906c24af480b83ab29b2179c32c8f590dea50dc25b844f000252742f386592156562497587290e321e143c08b0b2816054c06280fb10b21ce432d8ec0800309641b080792fa64af4a6c86590bce574c0688ef107563d6439886f5286e12dca4e8695046200041bc8419213a2ea4293878b02a216b477940018002001c03587d1253a20dcbaf8e531c9e141c27043ab9b664aec1d3c103286d0de67ac873106f10d862f3865900f203443e08361001e00dc022804300de4b6c378863f0e624a941fc84191de20de67688ee50a0e20421b0c65906d64eb42af855306c20bcc37490211a3e08c45c78a1886d71f0432c85e72ba64af41b583fd262e07061b583fd26fa19642f3860f215630d495e84b526be021455e976d06c6070413b436b8cb2179c30790ab186a4af40088013006a0d8c13b82912b865d921b1d0ab26320e04b52811900e21bc21b0c659275a0fc49be435f8bda62443328beb0a62108c38987f886bb0ca409b8aea86ab411c26643539d26098c73e435182f202440988aa0868f0a44141433ba7d212c427a8d68866b32bc67185af16a10c3e6a0888c81a339ac187842d1cea034473b8e6b1cde0cd438b8e65061e10f421d83331ce239cc2118e691cda537442e8893067629143988e630f5e1ea42f6831d0dc21aa4a52433b9cd60c3c73683331ce2034473b84231cd2537442e88930ace39943258620866b39ac732830f087a10ec1998e7101a239dc73c80ef0e66193466f85051cd90c8e0a28370862311a442d94dc861f0c3c7358e752b0639cc1998e7101a239dc1918e790e660c447348e6d161e1fc2187ce6b064610fc18743239cd60c8c73a43119cd639d418883238cca110428d8e6e86230ccc73880d11cee39e439983231ce661bc7358e6d0d9a1414187843f3112299a187c0d11cee39e418783331ce21ccc73a80ef062232f2191ce75066639c40688e771cd6387c3318e6f0a3639e43998322866739ac0688e771cde143c25295091cca340467f8e7526e25564b3f8e63293a39cc0db8e60820b12c40b8931281a339d432c85e7257a0344a4e855f0c1e12fc73740d1866a03442f38659020a27e419986ed0682398c7328e6104b6101c95e833b1cce09dc1948443308a27b2199c5e70cb20ccc307433b8e4639ba082c105066b1f047374105820a0cce95e8d0119fe0aec73741058666101c73285e70cb203447318cff0c1e1bb419a8e79270204145aa87231ce6399c1f3864f06520f34623410581a239ac32c85e70c1e1bb41998335270239e43088407257a12dca1b933d04ea36cc082433581a219642f3860f0e324af43768333294a50dc308881b04ed0cce2f38332820b3984732865901a2398c7398231043a193c53c8b0d06520414733931913c503462f980d11ce20ccea848e6e81a30a44199801701a2384419d40d19cd60ccc0dd80172eca05640e080130032399410484d71a0233fc19a840702ee1fbc7168e7501a20bb414885f30cb24af437887b90c7e36e4a0e8a53299e477cc2184c1097a52bc2cd8a8c866717cc148825706660f0419dc6f11ce90cce19983359f7a39ba199d3a70be60a4412b88cf0df6502c1398e74865b12cc00492d4862339b473584191cee0c3c3a98441065a39c40778311064639a473986cd26a233d2196ce6b0a1e39ba191ce6b0882140c7368e651cee0c3c3a98d0119fe135c29383111cd261bc5c7856f0aca119c2a88e630502189a188c4d707fe11a436f8ae4861f1934732430b94c2324cb168bc485a344f487542cf87a20fa466842c1a4c2088c8c242a596b21d72133c423008a00d44e894208493266403d4245ad8e62a202bcf1d208a41047329015206e015c0748af4805b00b473542199ba636846f9976f1bf507f660a906c83f30f1454a41efac9a0d041df807283db42dc76191a3180e46f20eacb6516c21d545b141d38f765ef2084c1091ded03068ea80c115a60a9c58c41c3964a1d6459140298052086c072953b1941067688b850f0b9e244209dc6ed109d04963589096822b119c56140fd887a10fc65540b988e211dc33f82ed0dc102b632c95768143594c8eb951080d3133c1c684cc80cf00cc1fb405f83a6000c034805f00c660ac03393a31bee4d32033c0631bee4e8c03184153056000cc4d8cf1273205e42b4812480bf01a407e91bf01fa02e4015805f033a21a40348f7f03a6000c22e845708a600b406380e7004a019c3ec87d50fae04ec40a87df27562fb4050807f2b5e1cbcbfd81591f8a02b2033c02500d637dc03381148277039c00184530faa1f5c3ef93ab014230b403f97fb129103f605c819d0056017cb5b806903a6000c01680c729be315409d813101f904ee6988f811efa3cfcaac81b721be3cd207ec05f005600b406397e30a0631540e994df01720674b5b88690006114c073802501fa37ec91c912b2ab2097ca84806b24660c8c3ea91ed10ca106cae040fd83a621a407394df033a01a40bc813b0d8e0c0417780a31be603f42b388da8277074c02f802b00060674b5b955928c102e6015805f005a031c696917280cf5adc9e7946080bf074c434802b00d2000c22981790ad260ac02f8da11f963d3404080e7004a) (q (ReplayFast.packedGroup 6 0x16d4015406180f2018406a81332a1237a2099c13301aa1a5417a851902d24da412181c6826703540d0816b01aa10bc0998d708343035417382f3026601d4217822d05e2122c0b5829700f237e46888d77309e363a0b5c18300f237d206ac13302d21464ba6848b00f213bc0158869094a05ac29e806128ea09f465381a5034258cc06a8f67069e052443840d581aa0c540f541a1834a04cc03c8169091600ac29e806128ea329c13e80c7094a05ac28c93a52e9a0684a0e95bf027e023465f835a834300ac0d08868834b01e40b4848b0056129428c93a512a2130a030c079091600ac28c8169274a01840d2895126b501862458079005612940b581690a7a031c5c68519274a53f4099827710d206841cb806110e205247b343978a7a04ccb19848b00f200ac0638b8d04ee21a428c834f314a58320d0c397051e068454c84cb069d14f60b4848b00f200ac277813302961c6c1ef95df2cc2590c030969f07420e6cba4928283a7074c14b453799d2508a296c9df0f651496af08eb709e34754539413380f213bc278844502d21464ba6803509ea12944c493a5289e629421b873d0a22589434b824519c24ed429e81328a23111406c934705ea01045a744f5891600aa278c4ef02d214642458075006a5274ba6802b094a4e94a2783fd086e1cf42a784e30bf211b4b12901e89df05a428c848b2aea01e40154257a552095a271d38b302913869818231076a48fa245c07909164e8a25bc69508e9122e9bb851330c212942458041008a05a423a93470cfe32c499284cc891705a4ba8848b094a4fb445944b3a5da313c396448b80f24e8a235c8d911c21dbc46e44598d4e1c92228d02503e90ed63a982110cde2b621bac3b506ea25549d38370889f113c21d8910889f1144227891c88a3114422c891b08d624643ba8779122e242432e895088d7116448d85d32cb2245c3bd890888b31dac3b789190ba6245a228c75308a2246c3b5877312324b74484445188a210f448b44518eea1dec48c869d1211113e3ac875f0ece246c48c96591211105609b81351e61100e025840301ca03ac7c64403a67641e2094c12921ea100c7cf844f1e02008420a908b01ca01ec10d8451241a00e402887c70fa64b12228d23500f61054845812921ea113c78084031f3e002610d80e5004209a40988aff0fb21f5440687c90fbe0144014800908a6073c2a08cce825348d48ac923502521144201826688a348d4228915924ed1146929920d025249f42278f01080614ec7cf4129a4f6113c78084031f3e48d470c8e170cb24af42f394b300f6450c12f8079211604c4c4687d9108a1144a30870f201a1bfc391812917d1114695e85e70cb2100c98f444f80ee48d2201d27b246a100c03b8f008807100c9069253083a10548459235003e07ec93387c510aa4aec0628c6b107a49da20ac0792469100e91a8f6124cd0fee2c0864287e33b8c02f807520dd070e0e187730ece2daa1e0d18523fa2c449304367886a36645b885008623396c72a805f06ce0c4428d8e4b2cfe0f0472c436799fa33eca4e855f29d655acaac911106cd0c4672f8faf00be392418886631c963964134821d265e2bfa188ce5f00be0fc472e8cfd19f60fec2878e5705c2394c72783111cb236ccaac95671a850c46399850306210fee724805f2cfe392c72c82310c9a08745a5850b1ca50f0672d805f1caa3ebc2c38cfd19f605e4332851b0e2e110420c84231ca6393c1e08e4904622bfc10e87d90fa21ef442a83f11cba192c2b384032fee2d2a1f8d86100010f0696f870f29d63eda141c65f05225c2c141436785c201e406896bf04aa0d9ca1f84410a060f041ed83f11c7a011c5088b4c87e35afc1f88e2b019239321f8c15b07c638d4719934b2bde5df21f1c15b1b350f6e7598e4b1d56138c71843c19d5e0f8c760436780f20344b5f825505c2000420c842d01a25afc1e380fb029e0f6c1e08a53281e0d9c1e18eae878f39340238ebd078e3b021b3c3e306ce3bec71e8eff0c960d421b3c367019238aa1b3c15b020e0d9c46243e39ca63b9c71c826b2ff90f6e1ed8eaf07963b021edc3c3079639340238ebd078f21ac76343c39d66392c755810708090f0607d80d1145a23441e080e725ca38fc3258e3087833ba4776864b1d5d0d9e0738e3484ab053c33283e7079e10f4331943f144208c44ea91cd04aa21c450391991452182430389ef06ce28c212ad43f07ea0fdc2fd86092996004c21b82552e7e196a170c00100f20344022842316063714b638b8f075a3d841de80f90cca0f048e48ccf08ba115caac824525ea11cca3084a912a6130425f82ed106a01cc17089bf18925afa1e0c5fb06c10ef67b08423171e5b1c6e28b03008a110428d902101de47242ad854b0aa64b341b08881259631346f192830bda180430182eb05ee30440bb91bb07d24c2c3568dbe8773333c1d5c44507550eb6000810886a7342c1a943ab88e642e46f14361ad8e152c2a992cd1bc615fc9c6928305ee44340bb400180f219642f392bd2ba60d84000804508462c0cb1a8dc50af62e3c84e823108960de425b8bf10cf61bd4ac4860f27d20964a8a80d108e6103417680330dc21fa40a885ad1df63964bfe8e3e86f3108c5c7844b0952559c8108e2480030d8432c85e72ba64af403c80d1000212a42538cb3018a) (ReplayFast.packedGroup 6 0xd0c0e2851f0e2e2edcb4e8e371ca20b1c0968e990bda52941ad82312606532c3258afc84ab5184583955917fe0ff20f1c07901a204d4000826d004e0d0c0e2835b04620f2c03587d9105220340f182e104aa349c6948f05140a44041598f0d0c8e09842f685e904ee3a942be8ac52aa109560f1802700f20344136813506b601ac3ec8829079600041a1929f01b6347c6908efb1d4209542f6866504c3042428d94a5189a05ba0f1c02700f20344136813506b601ac3ec8829079600041a181c503c64a7c06d8d1f1a423a842f6835f28ea4ad41f3830b02a627ba0f1c02700f20344136813506b601ac3ec880d10520f2c0e2823100020d0c6938d291e0a281415981e30c8e14541af82771d4a45dcaa88261086e1504721810908c260020f1c3e71596078c0eb425580023c1426b80ef07ce3c1c0eb8733173d075e07b8001035617fc304830b0652034412a8eff1e0a142421f81d6872f12ac08441d7887a075ca10823084ab034407b8001035617fc304830b0652095477d87330a1203bc19d962d087e294219dc43f19150956000810906b600040d585ff0c120c2c1948609250a03442ff946106220954139827506763a7c0db8e8886771ccc4fa432984b204a408494611cbe01e4068815b0fde4a14722430b835617fc00095090211075e0eb962d18c632042d38b1883af277452385a7146906ae1ad80f7000207540d5806106660b340f181d683ab0754783864b1e190b361e88c011e0e0ca478641e382465fb408441d7835601840f1844104b2000407b82cb094a542405089c90c0618140eb96bb061603b4382962d190a32343b58a571e0d0b2e000810883c706ac00082cc83af3244b168a5e83ab19343278f0483570e5c00081ab1e1a0d6c07b8f070c9604a47778507065219540d5835b01ee3c1c0008f0d067604a4777850703aa05e432585270876075c30181e5086e518450984bd198a066a0ebd5cb0b3e08c44e5849b03ae078c206848883ab0004786835b01ee3c1c32592d92d1e4cc496585ed05d60ba4753981f052e0a042b5843b17f906ae00080f706b601e406883d105963bfc7768f050a0e193c36680ef03560752165c35b00f203441e8800101ee193407781ab19a23b9c77d850b0d9a07566428c9108760b2a0d5d2dd07ce20d413a838b0462075494a8e850a1606ac21d8495291a122219dc35b02f20f9c194c27304ea3a9c0db8e90812b1bb4960400181ee19642f380950c26183c0f2800100c20ccca788cc5061e23fc1ad95d3257a0ca484e98910846157c1f682f52f2e0cec68a409581ee0004030833329e2331418788ff06b619642f395d3012a4af4a84932302a60ca484e9891307e108c1f682f52f2e3454118833b896e4b3a194c43b30fa139c5c786be812b0ca439180f70002018419994f1198a0c3c32c85e72ba64af404a81eb067618341d683e905ce54da1d6d4f100c20ccc66286590bce574c1ad97930ce608c41a983b0867723fc32c90ab04ea08c41ac8ef2865303dc0008061066653c4662830f11fe0c442f38659079e0f9c5168a2f20a610dcc309329012a0cec514940b0b3a285c75083291d8d0c3ea7880610bce196428a98970e822cac98a8071257a542438c84ff1a82054c20584751712294c4df40f781ee10a4afb80f705c203dc70f82cd8a1e042207bd67f059a143c68b86632cfe10ec1d682cd0a1e414c07b9343095a4af408440f789de59fc16685150876198c07b918d061e0f0c17e82eb255a4a621e1d67f059a143c21d8663045a0c842ed84f907850c3e331967f08760eb4166850f20a60c3c2f3810881ef198cb3f843b059a14542f280f705d661c46d940f78cc659fc03c82cd20a6143c28a84ef0876179427a85df075a0344281835b0916331427c830f0c220e5407b44f98bce20ba07bc6a7255a596417489ff01ee4acc85595da81ef18141398d41233a0a5c07b869689eb5f1c29844ef953a59fa245d2b529e220ba1d6c30105de0bec17f86890d86178c94c855504590b36b3f843b0cc60eb428d91591b66154c25c84c5098e10dc29888e9059a55621edc4892cd612521e1cd4114b10d6e756835b072f01e4068435b9d5e3ab41e182e11d660e5c2f685071d6251841ad83da87870e5ca3a8eb0872f3ab42178d0d072e0f0c95a81711d6255acb108be32a222a6c38e88f887873ab41cb842f1a1a0f0c2118b8f08da28f4667956b1d610f0e756839700f23ac40688ead085e3434a84850f2ad60d6cab78c1d2a210e5e756807901a23acc1708eb1072e392c662835b1c620f8c757435b885e3434756981306b6117c942851b02dd0e5e7588ead00023ae41708eab00f203442178d0d28c2289c2f495591c625a64a4e8db3140209dc75a857d1d5e03ec2b380e712610d6e7568ebb26e63abc20c83c284a713e49a3951084a33384a884197886a09441298017064e065a0f5c65927d20a446d182731d9a29ec46780172ec9071e2c38515087610fc33b856a834b4ad4b8a980683430884111901481bf10ec06f416b8442088c85041698e82197c9dd92d70c8617bc06c8bc081ab12944e484af1c520352099c4a5271e5efc2228dc881ab11d447e82f90e95018603c80d500c2122c03a84f5094a144c9bb84370de61d2c17c96a3001e011423a934707ee0ff42668cb10866154c3c640d58916)))) (q (q (ReplayFast.packedGroup 6 0xb46848d07025a000404580d100be1994084851b0e2e1c3caad8436805b022c068805f01ee04b400085ed04e24c1c21b81bf03061be40eb9573110200b46dc8a69170e55f408986c31a420a6426f9034805b075c00092ff051a0d6c096802d0356022c06880db05de34ac69482cf1a39075e00092ff06b604b401681ab0116034402f866501b60bbc6958d291a3a429c1e885090e660cea06dc00104e2060c169402d805a1bd4a60402d8116034402f81ab032e0004a3c930701de1994752957b0ea20bdc17483c507760d6c07b823325063a8474b85830c96159c6028c8f053e2d6a000c1ab032e022c068805f005a39ec00085ed086e036ca3c86f52af61d4414693c281b7075c04580d100be00b406d8e910cca065c73d82650a620d6c73f83cb026a000474780f71b06192c2f68d031a0a08a43d78a2d0a3644340a9422983ae022c068805f005a036c748866504ca14c407b8d8304620004661822884cb00b406d8e910116034402f80010e2e0422114c6650a621ea421d8a0d11021e0a06dc08b01a2017c016835b03ae39fc13583cb026a03dc0008e8f03563a243a9873301de036c1f38b9e83af00b404580d100be000474781971cf60d6c07b8d830c9617b421b81ab1d1208c46dc80ef1d221ccc1e885090452075c365877f118220dcb9d83970621075e20c81d71b760cd2114c5090e6608a4789836c845310f421f8cae83c703f49a041d7883216bc19a843f19e906ae01681ab0116034402f81971cf651d416541ab832e078c85e8d071a12075ca8481ab2ab22f8a0d5c1970116034402f81e3217a03dc7508e9506b60f2c500813500023a9c1f380db1d361b340d541e383ae022c068805f032e143ca3a84a52a121c8c266938f1a0e55620eac171065653f45e64197811603440cb81d483af022c06881d58596017a0d5c38f1735069e5cc871f16ed065e1ad808b01a2017c07b8001032e075411b802d034e3a446c18e8f06a60f4414082b1104220e452296e11d02159458141a7832e022c068805f287e10f4032c08b01a2017c07b855f06b600040ea81ab00c9065e04580d100be000407b835b005a199428d87170882453c20c966f032e52742af91a91651065e6c18e8f1d02058e32580b38502159c196408b805a022c03c8ed91a2634440318ee11d06031c059851f0e2e5a7472881631d320d6c1ae88c31c6d058e03c802d1d06344468982d2816700b403c8e831a22344c1f880b305a63a62059c07900c63b840308edb0e66022c0638ed904ca0d6c326862511164adc4dd95a12fea3942045c079005a3b646898d111d061c8c0a582751f8e022ca6b95df286a1ad4b57408b9db200b474192df1d5a00b4741827500c2018c76c814b10320fc4391866f2f1608a462c96af2f523a6412f84c3173900b61ad816300be03440308edb025a3b846888d131db200b40e295630aa638dc76b81970cc20fc4399808b0a0a3a6462c80c7026e0b1c1e681d70166069cba0934f186d069e0d38c2281670714016812d02c63b646898d1100be03440308ed71dc2558c71b81970cc23b6c1f887330aa60d6c0458e9918b2031c09b82c7079a075c50f887118320b6c17180b32cea0bb433f8ecf08f211a435941d7aac6075c5488c192c66583429490170671075e50a9741140d065e2a9956300c23b6c0cb87230296350caac8e26832f07140638531026e0b1c38b933510b20fc40e58733099228520b1c0f7005904b6000806281b703441ad82cd03ad00b609682cb025a00b40e2816301a200041ad80db1e0a3b2c502802704d2065c786910110461f4c0358cc50262369c7214197800209a40138d270cca146c3908db9088233141888ea500d61f643e8880d106e108caa88ed51dda1504bbe980118763bfa06dc12d01b6199428d84410e2e453c1ad816301a200b421181972a12518421b94a5198a129c254929f078e41247108d06832f10d42f684d1099a048caac929f1a0d036e0e2823106b604b4000816301a200b40ea81e301f209a413080db0bda17ec2fe819704da3a547508d091952087471780fb1d36039c480426d811606dc94f8efb02462e9a0cbcf07036e3a9a06dc269004e518421b8cc5062201ac94f87d90fa220a494e80db07a23c1c753821d2932065a06dc2b101b609fc0cb8ea084c303441ad85ff059a075ca308cc483c70d6c096800103aa06ac01681e31c420714118835b02c603441348ad9043a3484750876923ba4a7a0f1c1c504622f2c8e68ad880cb0344a7a86170e4628041e7806482c701e4096c02d1db2344c02f8d11018e0344c098e37025a01540b095bf09565a6409e8011011a09148249444825b017c068802d018e3b6476b80631dc23b746888d13025a09cc1ad81b71d3104b60308edb0e46052c0318d851352134c1f8881923ae2352016c1e3005a01840318ee11db209b41a181c5025a098428f8717176e5a7471b835b04624c0c7288443058e0d7474c85ed0af2182417089d315f22c04185894f26e22bc476b84c10696058c1fa86e315e50c2e7708edd1d9e159c57d93110afa160c17b8c3085c3317c3384261825a078c337412d83c600b40318ee11db23b746888d130686071413083f10c923b5c42f86cd1c6e04dc16382e11d3204b44058e5085c317b4b47823126062d82130c1e3005a018c7708ed91dba) (ReplayFast.packedGroup 6 0x40842bb8b2c825b30b498d8afe821303ac6164107886a1d3207bc99f0b22268a068c6a70dc102ceb34946f03f5000600080f680cb46ec0a28711160e02348d7872e800300041308e411d6e042409681d7016609bc78180652c3201e4a8c96ef0e420344b298eeb07020ddc78583d10d9a2e6a032c00104c2390472d81070002396c1308e4100ca3bf46928d231d6e0424059814d03fe3eac785822901a23314b7987ff1f5a1f4c57f8e8c84df00041308e411b8e0422130c06500023bf4012812d03ae042403c80d1026201ac3eb93ab012203ec0598001056212ac137850701ce3f14130819502b20a7c1e742b1825a075cbfe831084c3146c130429fadc646ec0a28381119109be0008eea84c31c84130426586fa5862033c42d00cd051e43c814704dd03f607e8cce825b04b407b42518be60a449d388b928ca5d94941800f00860fdc1fe843d2b9e18fa0ffc51b2b8d04b608480b300ca00040ff82511a46349477e8e5b1c823b140198dc71da63bac7818469020e46c40a6823100f214944e180d1024e276a083c06500023bf40848eeb01663b14769937308321024083812c84a307fc08480b300023904ba1843b26e507fe1288109016601940008eb71a463bf40ff82691e123a3440d9159006a3c3c0dd96031e063bac1fb8c4b1da6192c21e8b8484a3042403280011dfa094472d97fd0259094603280011dfa34946918eb7021202cc03c84ab01a24f4477581310a0e2d3420491bb182656ba084c0011dbd02ce0008edf02120ac41ff826504a20194000845f08ba115cb358d231a4a3bf47848eeb1c820a7c2348419085a3c0c32580b329ba159c751885710ba4f3c3f68893086e518431084b90982396c02a8a4109ba510214fc06505620ffc084966b08be09440008f091dd601e4234829f01a203ec4318507131610fc4c342b180023b4c0008edf000204b403280011dfa099408480650002117c22b84231dd639045c7813107c611cc064831108120514a89429f8212099400086470c9a110428d8f0a84e3130421b410984a20422136d627023109960008eb684c309ec496425184a203da129c2ef05fe08b42f142518452117c07d80d100ca00046918d251dfa3bac720886317ba2dd4283813111b108a600080791dbd0836976942f0f6507fe000825903ae3adc9ce82691d19078ea6c8b5f286d075e0008ea30002097c75b41ab84b2211c5424197a74e0a442f99397275e005c95097650f7253e209cd159274e0a4422388a7272e004c973412d80f239d207ed2cd160503560dd970b067a528a04bc0372891022e2879511072a0d3a044c71b2a210196030833300be000475b8065087a10fc775808b1e06035432f8f09011261bc769928b0ace3bd425280fd08122ecc1e58b7318ca1e7404b8a5304a503f600080610666017c032843f0116035432f8ef501fa3a8c69184d504a1022600080fd1d460184199805f00ca035432f808b087a34946918ef50f7e0224b0183f481fb0004030833300be019406a865f1e12022c775843d0c8e3adc12f80fd008a61bc2b281a5198a5b8444587d3256e61ac03540fd80023c0c75b8ed3251602ca06ac00101163c0c77580610666017c032843f087a3adc785866907a2142c36680d5251603f496e8c6281ab10f49aa986f171e56ac314928309e610da045c0610666017c032843f087a191c0008eb70cce19747858f0907a2022c751825f05023bd415880d5104261bc41c986c8117000475b80610666019402f86671e160f44775843f087a022c096896f02721202096c08b00c20ccc02f80652a72000477586671e16142c75b83d10cba10fc21e812d032e315c3a581ab00020184199805f00ca10fc1958cc5011654e477586671e16142c75b83d10c8e349469181d125de03ea0e8c96711b2470c4ce83e7071a06fe3aa899a83570004030833300be54e46928d2325de218a0cbcb8908ea20d46318c87093e259a096c08b00c20ccc02f80652a72000477586671e16142c3238d251a461114977886301f64b848e1849322a1022e030833300be019400086670cba10fc21e8d230fee16fcc37808b1392036c9a383f481b70bb417c82fd03fe3032045c001094a3bd2032c0610666000402f80650832445c77a40658002022c7848eb700c20ccc02f80651e16193477a850f1d763bac43180fb304101960008ef500023bac0458f091d6e036c781864b00c20ccc02f85151a4a348c252911708463b4c2b380b300ca3a8c9e887bf0afa544466387150922123c4d28b2119dd036e03083331122017a045c00100c20ccc02f808b0a1e3bd2045c08b00c20ccc7ed805e811700046928d231d6e0184199805f1e063bac41d808b08324a2c220840f312e2e3c9f493051e164d448c186cd0419022e0008eeb1e06348c75b80610666017c04580db01ee0974bdf812d260a3c2c050850b0d9a078a096c06115de4e7c0828b5318a6036403681d1029d03de0008ef481b700047758f031d6e0184199805f0a2a10ec9828c671e15022e00080610666017c41d8f031a4a348c75b80452dfe108c58193550822445c220840f312e06949a484ed27d24c1472d802d02a22aa2032ccd9086e14e42be402d8df20d02000c12d0212036c0cb802d1a12341c04580d100be03dc096800100ca513c01a90a904c21534a6340db832e)) (q (ReplayFast.packedGroup 6 0x4c47d342a9896a5302153c0eb18110a7e2c4859d134d0a6e9ac9058834b58dc42b417190d21294287938f02e25efc5d3956b208e1c5c45482f52cde12da0b8c8690a1e12949b88061053605c4082832b2fc653f4675801501b20694581429b824621a428784a5271e01840a787232a220a6c88b829f054e62843a383ed0c2d0a9e173956a853f21a488b87232a2212949b8850f009602844e4870507da3ed4118889b1b0645f414ed257253e44ca14dd5110a1e12949c780f92ad50a561c9832484df3ddc03b80011e9e3e141378f870446129400f82951ed658047c592bd1f110a567c28f770a1e12946998d35052a445c7c4956b06a90a562118f76850f157c2a9823084df3ddc287826f2b063e22137c42d1eed071e21e843b083201dc00080e51f66236420c924b22f2071c235877511a2595c46f41d5a1ca497c5609138834306841624181933a266c3ad896682ab11ec487412d9232123c4884121a74e3f6c32e84e927d1033603086e7008204149ba97fb02ae05c4258812106620334020810507f20fd49a3800f2e42601a073c06101ce06040b886e70962010403b812d020a000407d8f27207a07549ba80e904120554090880502ae0dfc83e842d124d06060c0820380ee00020c3c0e91e4d060603080e7080e1fa47938081207a0824c4688050faa41f43ef936f1b6641fa066c171250612c421b8041019a061c25886e702e24a4409040e781ce04b40ea8180830f09340c341d580ee000420e8419025a0184020810509621b9c0b893752ff604840ab8331030e457c7df9203223a456494f90c4830f05c4c3780cd250615d4b84412d808204143738123025906060738077000203ac03080fb008204140aa815703aa0604323818708821454275807b12f21d943ab8961071a25da0eac06101ce01dc00080eb02aa055c07d8041020a1b9c0b88181030e071c4b0937517ad071e15382a9031359f4c4641878c8e010425881710876108c21680d914b60484384877d07060dfc14f86170abe426a0c0c041020a05c44cb850306562dc40c0843d084623ec06c81850e1225a20c0c8ef12e606144b087912641055602081050dce04b69ba97fa81cf01dc03087e902a20554073812d01f6234c21d88d90a16060407388d3087623647d98001004a108c2168187200a47fc040803903f61f1c3e2805b10aa557a0c3c001100a088c153829d118e2344b0a88ca83030004012807b084610b48af91870166462c1879188825b04b420c815501ce01840a887e900ee000407d8421083a461c8af8891008a104403d846d0a16236421f84eb11ba238c3ab918914922382096c07700021074210806101f610640aa81510fd204b47078fbf008a104400493390eb904b6073915911220604902812d218906068ac80e7000257dc00490ed21de142c32688d9087e0d420aac0610fd201dc00080eb1ea20554210841d1f223db4c1288911e7204b47cb415580c201dc07d800102a21fa40758f5102aa234c7cb8423085a3db47c88b111f260c3c7ca415580c2142c4cb81550fd2054487c415580823d443268f94820b12c421b8171300614041b38515236e5b22066c045034a61ba020c06129e2062403b826f008207540b884b1052a0a4421b836701b204841b8928f2ff6218c07d837b06fe0d0c1ba818727da0cac31b862d0bde20ec14986190dce135c21d80cd0b0e060449988e7126e24c4490892512720ecc35086e50ee21cd4183830d0e6e22ec49a82a9105a1fd448082c9038a17441fa40cd896201049f6832b031210ec03b806102e20a5414881d5086e0d9c06c812106e24a3c07d97fb06f60dfc1ba81870c6e18b42f7883b019a000408294f10c321b9c0aa8181040608c40e3823d01d6373211ec93311ce24dc492893912020ecc372877123aa194a101c1c5071e145c2018933126e24c44908925126a164c4514181950a00d4a10876107ed05560c08a85071e145c201896112e605544bb418195022e440c0892683ab12c40ea986f08764fb419541d5808a58d40d240cd80820a4413f818904de01dc00094f1096205c4030843706ce0364bfd812102460c9c1b4988d0fb2205411e902e808354c40b88073002a5fec0c48041001e4a0c1378061019a055c0ea8c5d08764d1c1fb40cdad9605c403980152ff60dd40918189006e005c007928304de01dc08294f109624e443738061251e0cbc1bf80fb056a0c1415898030a0610ec0668a8506d2588c1c7975d042e03ec000801f10c601443e593ab032a491c8c48fbf053624f2066c189096210dc0b885010c6a600c21f807700c203ecb658073002a5fec1ba8123006e0004a788619003e62343e88863125624cc4738931123e249436080cd0572080c1518286856305c40c480730082003c941934705620cac21d83f6856305c40398041250611d433f934709625b2c00a97fb07060dfc947818906ea09bc03b810529e201842759367088210b436d82b106d2491c479926e856303ec1a79246853f24b44738185124909be25886e702e2143cb1095091f7a600c9df93ed0bde5b2c1918132831312c40b893910dce0184137934d031109be030807d0096017c8324189800601f20c3c3832cb905fe4df817f030e06240c588ec84c319642f3851b149508a62f384372f0e427439484b907e9075e6d584110826) (q (ReplayFast.packedGroup 6 0x10ec1fc41ab8d8e1b1444d85171c4505a64278279073636fa0a9c5150136475c28780612d12039c15b81510016054c11881c72841054e51b843906b1026e21d83f4805b0104030968900023f6c1aa802d1036506411880fb013605443f480e7001609bc439835b118e276418b98648137010403095092f7e5444c3085f3029e1c6cb29839507262a141a7800b04de21cc4808ac701362b3a016c35508463f6c1f78147005a097425282f5096e4df403684fa828f197c3a0816900de01c427e84ff086a03644f3402d828e01841f380af06aa108c7ed80412d12000401681ab02a502be85586590bce0e2c307402dad1201840a38835301e0f9c016804106aa0fbc0e380af2c5a0dcc1c2895d017a09e400c94a2815f5a240208fdb06aa0fbc0e38463212e01840a383e7005a116c8eb8453083220ec000835f015e0d9caf991d486cf2b4c56e876b15b50d7e21e8c0f0b4a2a14c2382911815051eb4480411fb60d540e3846323ae051c12c90ab212e06ac21e823a8357096403d826904be451c9ce90fe828f00b4b448fdb06aa108c8eb8453083201040308001028e054e925908300f6007c07581530faa1f2480981fb2425054e51d806a828f02bc0208061028e41f483882230c9e1b3483f865916c1051e1e881471ff6227428582231631051ec4687d50fae1f249d581090016507c8f840af80820184547988d0faa21948c3903d22f203ac251402dad1201047ed835507de071c231845b083220ec0308001042e08c46b9829906be048c0a980af2646051c7549097005a08cc17383190d2e06acbb680370d310d7e03096891fb6272c9b582991ae608c41aa8423107626e44e08697086e5cdc105941b197610f41af80710c762e5a1afd89300e5071e03080fb01ce0adc0a8826f038e41c21adc00b046210f41ac43559fb60104030968928420fe41fa9897088208c401991d701f209740739245056e15121a9c1311f1d0d4630b853106160e2428b434ba3aa29d21a3cc29068e1dac3af877919350d1e1a387670ee633e21a3cc970eb2326219ec34706760cf4614434794fe01ec3a282ae83a3570c039404f83a255fc5d6804f126d0cf6284907e83a32e8c02781d0867701ec10d90ee866b013c19a4339974a2dfc5d78bad17422e8c26c90f0866b24b44978939124224dc49584d921ed0cbe4e789f1009e2322194cadb159a168c56a430f873a5a6c1cf41178df2045cbd5869684db01c4109826c847f082c2e39360839f073c0258587044608fc1188dc5053b148c13588830faa1f249f28d50847f012c1e581791626108c07d890901d6039413588831ed5073e20f842108320f2c111852304d604d43ec87d710524eac88082b30556191c325827f0882140cb6d961702b24a0c6eb8dd523f647e47b582db1751009e325925a8017487419a925522fa0cbc6c18269004e0a74922800b249a5de47fe812700d61f6440a8e051c060ca4a3a91c1047e44ca005d21d00ee0cbc8be8e8524aa0ce492b917d053a0cbc6c18269004e48749228e051c06289c7fe812700d64a7c3ec87d12266203494e88370bda540c187800b24b2073c3328c0286730a748be832f1b0609a401392451c0a380c92a8a271ffa049c03587d90fa21f5c406929d2756540cb79800b17f6496214ecf8724aa45f41978d8304d2491419c907302620cec7fe97fd249a51d4c30829c86770cbc6c1924522fa12ac3e0937105390ce603c921c865f4874197833580f241ca197d245065e53ac92a432f865e493492a9245094a487495e817104050cbe7c3917d065e3ff4bfe825f04d644cc92a895923810cbe9228e051c065184197955924a90cbea4e9254865b01dc000832d065e380c702913305a64952197c32d04ae446c59891f684af007c12b91051f922c44a0f91370f8e44d485d87d330ea443a12bc41f16620cd4197825722f50cbe00f941f0f8e3ffc92d87d32e1661d4204425783762cc42178da523024e9c14885f32e160a0c9c2825704a20d1c03c807b264e22c437c8d8b286e2dd4197903a866b2c448bf432f8a121dda196c077000201e41968873003e0cbc882915d1f9a42948bf92b1294e4dc43e391810fa607ac5768404865f01dc0008079065a21cc19a832f1fc63f24203841f1622220c8008fff1fae0cce0f593a6865f08c4199832e866b09a413590e12132430c85a9371162207ac8714333824e04bc78b8ffb1ac63584825981320e90cbe000801f10e601ac3ec87d10faa203494e87c927f6415c8f990c302b65ff4a8189b71ed601fc0058c25006652a405e432d846200048be91f5249a3ff46c190731d0a00e4134812702b66234bfe89b70fa21f547c3806d235e4a743e4803313b6540c8e9807f080240644f0432b8eae26b2194d50908c26102192c45d1f710b3e16792728647143c25289c8862300d4271430f8e661424b9d430da50249b2185c3a3196e441c52f42958bde0fea034c06905290c1e176950485432f3c3a84095812a145a11dc23b05420c1c3b9876b19210c1e1508c930ef233ca16dc73b0be21902167d2792cd24822166d05f250e421a165c2cd059624542d0899e859b269448b858f13410b2e2c4859512250b260758f28858b49d484787cf24210ae63e79212856b0ad44d589170b32269215ac2b5122a164448c42b58b2a16ac4d342b1b11a) (ReplayFast.packedGroup 6 0x108c7ed80b90fca197cb44800101f61d8c05786a70f0226cc9f480c504f2206c35389b301a21e043cc80b90fca0fbc22a83950e360e040fb84652342047c1658307113a05fc26d9084818b07cc542892d120224ac49c84d914d902beb448001009a3f6c00b95c508461d8c07d87e50cbe00b406292e9024207cc05791a10596002c6c18227120a244c0e489008243005c026865f1fb60314c50831d060a0b9c97495c507de5a2400084230ec603ec3f286c30ea6115409081f715122aacbb691a1165a0b2c93441218686186413c823705220d2c481891712120e940ae817d02be0a12062d689000201347ed80172b8a108c3b180fb005a02e43f2865f10360ff4118800f002602bc13c8543046e0a449d3834b294607444868911121e0dfc23d832c815f08c407d88cf150a0adc4908901232a24ba00bc04d1fb600b430c96890002005c82791d726a24b4c45892d925ba4cc436d965311fe1d8c1fa82eb05d219f421e8a950b024fa432182cb150a09e4038823c802f01340169689024202bc00b8139257a19642f380c5202e492c0cb80fb262e1ce20cbc5e70cb24af485586ed28322b7c2cb943728ee464c1b1413982421bb409c92850eda506209cc121015e071c00b81392d12000407d8403032d02be376804d005a01142118ccf03ae42744244017815e04840268fdb005a5a2400b8659087a071a00bc6ed104e1b143dc883303f22a549f8807305e20ba46b98b7b001e005c1fe81ab03ee07d41c8827b018a51da0d5c00f07fa1bb40d582790b2e09dc1c892bd0bce031465d931683571ac48558d8b212e4a145ee8830815f04840268fdb005a0f9c41a8387015e0e2c585821f0276071c21e89fd0c564fa40f98a848277108c667948d171d0486026802d024204ec211986f199e2e3c220862f291a20d41a3413b824202b40268fdb005a5a240e3843d047606ac10f89fd04ba2a549f4813b150a09e4315413b843e09741f482e7027620d4bac80351036365c0f981bd234258b4596935f113661fc185425d876e0eec14a88ac844f00048ea8a6d03421f3c8b1421f85d60bdc1f441db841627f20e3c04d1fb600b4b44800128420fe41fa8231006659ac07d876312de002c43981c6824302b40268fdb2d120004090928501f6100c09c8197284208c493f81c79302242a0cbc02d025201347ed968900021064211843d00b21f1442a819701ee15946359214832f002c2469212827300b4094807b009a3f6cb44800123aa088ca10800b2122108c15c4121809a3f6cb448001024202b4016819702721ee40fc8453164d065e0268fdb2d1204e4229881b07ea5064118927f087a4fa413c82b6827300b4094804d1fb65a2493581390846333ca108197046209e454283288273000484a813901d6492a09cc00124963efc90285071911048603d822324d5026e00091d51e220682049cb2f044605a2026c25d00f2048402684c701350136b4480fb0242048c016852702ae054432f83432632071c09c8587085a45645b3857104a60fd413c8011001e0074b358c35009a17942ef822713621b5c3cb83170ae61194b53869526110136229966b0a4e1d4c07d8001042e2ad40ed8a8504f2087cc4687d50f92024c18c804d2845024e3ef87c9124224d4028951b11690136597804d054e40b4792809320390c666a69056843f2a1413c8bab0ec624d4243892a80531f7c3e48f6d20b200a48af4139ad1204e410f8230853f097c8a241398242055c0a881c7263200b4293865f2d1203ec30c8001027226c43f287970f160a7c087837f03e62a1415b800b02d208f215bca8501f6000443184f112010a7e0ab89b10fca149c3cb839904f2087e21d9420838f0cc49d3811127e104e6b4480fb024200b4293865f02ae4c6404d87530c3200040e3803507de09e454295cb0016360c0b48901126a24bc49991d5043e0ada090c09b0242146c32f85212d1204e414f803313722d9c4e0829912e10a7e09c85e70be6048428d865f0a4200b4b44800101f60a7c216915904f22a1418c85e5065e26c418b879707420d5a18cc31903b708fc190878b03b608b218cc5e70be62a1413c858701f61d4c30c80010bb618dc2b9822d060a0c641ad8b2f126a24bc15b893286b703ec431892512660a8c48f4355854e41c214fc1210272179c2f9865f005a10ec14f42b78d361c1a14fc5212d1203ec28d8001284209e45428231065e0d5cc3f95cb13620c5c3cb83a08273048428d865f0a425a2421b8447087650841fc8033143a2f9c23286810d721aac09c82312b9649a209cd68907f200cc43180fb2842197c01681390bb6179413c8a850ae608b418c83a106ae23220b4c0eb01d23caa0a9d0ab30b20dba07bc0f7134a26ac2c589a081ef0a7c07b4121887e048404d413b8d1617c47ac4121805a04ec341868f0d162cb4090413b82a600b4b4480790a4e117409d842d22b2094c5ba82e705e608b4bd8413b89724e9c09d91d703562dd415e82bf05ce0bc41f48a9505e608cc804816883570bbc14c8a0b0355054e01692bd0972048603c8526805b5a240008061008220ec016850f0a2a026c0a9915916ce1974090800f00665bd40f780fb01ce0adc0a8826f06aa55dc13c8a85061e27b446480e528110d564278be7095a4af21a7c2e704665c6a0a9c02d0082054c12ec033038f))))) (q (q (q (ReplayFast.packedGroup 6 0x10b400b8071019a4f34070962116e243ea070c42d019a4f341fa81190236038421f84b92f56057a070c11902361a4c342807116ce01e4b44803301f610b41fa966b01c203349e680172ca2456400095830882191c0bf82eb05d20a5c9e885f5024212ac25f853f12de065c0948f170c39065e78b84da82ff09fcc38941312de2a1413c83d7226245ec86e8ac124a1046e21680cd279a0fd400b929302be03e4331843f02360bac10398710bc1046e21680cd279a0fd422e845700e22d9c019801122b201e400b968902821a5c705811b0df21bb467582790e3e2f7c14b414185de08b45ed411b88ba115c0908e0a823310b41fa80cd08ba115c00b8b8f027640845439720819b2d9c019842d07ea456403c80172d1242e40668119087e149c08d929304262e3c09d87f505da08b42f2411b8bbe176c10386d9045904660668b67006610b41fa86792172040c038801d0022456403c80172d124f8cac184412ca203e408c94e130e21aac3fa8459063a01345998437049a090cbc6828f073205443f48dc2823303e432396510cf242e403880fb02820464091815702360ab44b792930bc2463443d87bb06625e34358834724b9046eb28827f0002523422282ed05fa20d4b908be708ca08b41a383310d7204a41cc82590679046607c96510cf242e403880fb000223ac08c811b0d721ac40bf9017291a61bc41a826d14ba0d1c65384030fcd05fe156896f2526178443d817f20e10506b2890b9020603ec0a887e9074e10dc2fc828b051a090c126814112de136c927414181f60004a46844505da2f9c116830f194e0cba066cb67006610b41fa86792172040c038915900f2005cb4480cd01ce22440a887e921f6065cac1844109fa13fc07c81410fea187492e4197820643ec03c8151217210fc0af9293171e139c3fa8445086e17945f3918d156a21ec3dd8c49048609346df415f8bbe176c190987082bb02f41e04057a2c6002c000850f0a3a463c3e7805682ab12bc9af80e682a7007c0594141888e4d7c5f34139a3aa13c48cb4121864a09c2062c0eb16f102ee48e8911121e241c26c8841075d02160428910815f12442428b34810b0554486405386922b22026c447286a119201bc9191222120c487401780f2005a016c4d90251005e0268fdb005a5a2400080170cbe57142118085015e00dc02980c501760484a0c80fb0ec624344898919122e04b409c4121800259ac090928501f61d8c489890f1232244448b8483027316740054121a4d2226c8d080d104f20a449cb93a681a32b5456d859d15b102ee06280af010a013400b95c50846197c7ed8035103602ec377926911361b1c80c820f0b0217bc64190b8818b014c01b80af010a013400b95c50846106432f8fdb005a5a240008231139635cc14c936b006a206c0628c9f01a2044c59681210be24d7a090c76300b203dc3e3987f2c6d044e179834e81a308c464f95c50cbe10dc31f863d088e0a4c4fe834f0a590316ae2865f268a076c34585ef0f6610dc25f81e3041a5b9c85c4053815e021402680172b8a108c32f8fdb2d12096402982311ae60a6401a80c52342082c22840c5846200d4980881b13964dac14c8d730002031422882071d520b6c31f84490bde2262062c205037a27f4596959b0e764d7c3b180f724d1014e057804d002e5714211865f1fb6014c8d080c52eb62a12062c04d1fb6005c32f80852b8a108c05780532342226c005802d2d1203140004037815e021402680172b8a108c32f8fdb005a5a240008217006e014c8d0889b0016089c062c0bb003e483c1b4945324c1014e12c88cf30f22a1201bc217010a013400b95c50846197c7ed802d2d1200040298039006e02ec8ea816b044e4f1201bc03923fe00e401b8217113605ac8d0803510361bbc00d4053815e021402680172b8a108c20c865f1fb600b4b4480528177402440d8085002e197c026944f08ae02ec3d99791097e4f2205dd285006a02bc00b80bb0e364ccca1540bb9036115c8048035015e021400b865f009a453c3d4934d165a1cec14181bd0b4a58e40fb40538002007c05d914f0f66221406292850ec6014c3e387d300d65d5c4c697832eed031610b91d1006a206c80486ef24d2226c8d08d97041e524480c40bb842e000406880bb0f0e4fa46a380c5070e07cc8e840c58636474205dc00101a21bb400f82172f221ec43a180c5024662343ea87c900a61d8c019941908b612cc05d8395028207cc5f891d5085e2702068c01f250a1c6c3b180530f8e1f4c4c6806a818b41fc000801f042e474401a881b0dde0b0405e889b06b2088c10781311ea202ac2c040bd8016514c8ff40af809a005cae284230832197c7ed802d2d12000485585e718a20dbc38c8259015e054c14893e90c7e15948d094a3283a0dac01b91d10d324e243e2885518d60a6a057c01706de1bb432f85e728224af4aea90ab04b21c646288085009a571421184191fb600b4b448001103652cc98b81e312be2b7c0e0803700da24ec08c821702461a62042c04d002e5714211865f1fb61f94042836f0e261e044d993e921a6054c8d095e6810b00b402680172b8a108c7ed87e50d86197c05792850066506423192e92f1e628417382eb05d20c744e0843703c60214b5884b5017a02ac0a0811304fa0a241478408815f00b402680172b8a) (ReplayFast.packedGroup 6 0x55ac09c409b805200b428784a5271e542403c968901f6003c00b8001084629dcc378ccf04ce0fe488b8445271a5c5429c981f08ba0c94aac8231003a1a5c9418dc905d62a1433482790dda1cf40ac812331421eb41e4809b0342024c328806a813702a41948168805b00a403c968901f6003c00b8001005a5b1c2118a7730de333c09d826720425c1c17682f905fa272c94198a10542607cb90843728c2048425c809b14da02a407482c88153246448584991221026e00080a901d6141c46c809b122102a60d0840713d204bc02a8f1f18b23cb2016c02900f25a2407d800f002e000401680a901764ae46ab905d1e4240dc8308d5501d208243258005100a265c81481232fba140ca3084ab064a133a05dc02d01d6141c05d91631eae3d2c2108131132e454452a86490faa459403d988d0e2e42ca05dc50701d602ec1628f71026203241f191a71fce1c840a280ef29ca484a05dc0eb003e10849f38223132e1f1c14e864f0c96016c7ba921723563f4c3908fea815301e4b4480fb001e005c000905b1bb6482c8b08f6f2546481c6ee80eb0c9600140988fb3223e201409082691036431a016c01f005a01c40548f5702a6463a054c01f005a01c40fd87c510aa1f1c3e980eb0a460b3c0238c5901520b148a08f9904be0a040988896815307ec3e588670f8e016c075841d04465804251927d1f3a1c847e9900a80e3421481f976f211100b6a298f3b1e563c74bb78f2e8053039c016800f00f2005cb448001003e00a4c3f80a9009f420482c8b11207900a6b448001003e039c016800f00f2005c014804d207a033411191ff210a3cec795404d8a0e0f049874029ad12000400f80e7005a01e407d800f002e00a401a942110362e2c20c843b2cd601340758995132e264c2c4815d0589013600f903d019a088c04991ff13ca4212014d6890002007c073802d001e01e401481a1019900b6007801708460ee453b4029ad120004075800f0462039c03c80fb0052106421d8997132624442d082268053003c03c9689000203ac11880fb23a23efc485400f80f2005cb448001085a45645b383f5001e0074019845300e201cc0ac802d11224f8c9e686672e0e140c85c8b8f10fa1b5c36c83170f4a1e5c02685df042e08b4634804f0176033407588030322107486280291001033681e820900d61f543e4822520b102ee0548f2720f63cec82c40a986a604c4a298f6c809f013c83881311f09013e0ac804f0c2e41c412c80ba809f0564066404d88ca111c18b81032af65c1c5c790b902b200042c2823f18d201349b8804f0152033606680bb20e1033612c96a7194d02ee03582a7263902a600082cd01d6064440087c903f64802027c1232099013607d8001009a02a40c3804e81530004075804f8152318420e911d009e457a054d2031f2a3cec932404f98c20a0420e890304364312026d07124923e148bc90db225e04c494f402dad1210b48ac80df16ce003c038807300f200cc07d801107ea161c00b804f01de013422b845d005a5c1c05486ed099612fc26284372b0611044b7872701f21c44192853904f22a142f0886310f6249449c8935125e2324496876703161432054c42d07ea2d9c007807100e6013cb83968900f245640088033002e03bc026802d08ba115c06f80fb08a64a8400080a901760afc37c83bf064a302caab843728c230c425c837312de0d1c83c8f8d20061fac09440bb956e093ca02827d05ea0bc4c198176815310b41fa8b67001e01c4039804f2e0e5a2403c9159002200cc00b80ef009a00b422e845701be03ec00080cd017602a454286630c2d02ee15f80ba81bf0bfc0a040cd885a0fd4026845d08ae4564b44827904ee560c3318d43098e094c47494d281771be40f78117077e0dc40af843f2f0502a605483e7267e0b5c18340a9973a01ec2018925124624ac49a892f124e247c24383d303a900b607d80010d865384c388321063a0bb417382e9060e5234a3083252ab22a1413c802d05ae55a46c584c706720a3c5e4833517d2070c0f0402da8c2556419280fb06e202a44318925125624e449687670059013600b804f01de2d9c007807100e601e4b44803301f610b41fa9159000242e433c85272b06110409280f9019a1754c3886ab0fea0c7418384651666013411b84370176047c1988247194e0d5c19740bb8a4e03ec0008157021e0d0c05d88630302037c4da877312d9037e3ac876712d502ee2938403067602ea066c42d009e01e429384410c8e0fd4ac18125002e03bc5b3800f00e201ccb44803301f64a8400080df019a0544087816d0222523421b896f182e093c1d483472495037e29387e902da52344b7835520e2037c921899d037e470a06fc1311f19033621683f5009e01e42939583024a110400b80ef2d122d9c01980fb0002187420188d311be236424c924a809f2d9c007807100e600cc21683f500f2005c0b9980702ea013c08190b901ce05443f4874b2496033421f80df02be161417982eb30e24a62066c6792172560c22080f9024a187435587f5009a2722027cb67001e01c4039817300f25a2401980fb085a0fd48ac80170002115c22e83230a1e445ca8486c909ee4d1c57195830c8e03e49e7856f0b8616fc0998a8504f2048c265804f00f6100c0ea8935124e1264496404f868e0d9c1e4804e80e3)) (q (ReplayFast.packedGroup 6 0x824007803d084241f201ec0090ab6157c2118b8f30de5b1c0228acd0c12180c515843709ce254c225836126ca4a248108527250629c45ff904908e60124bb2890b291200f41769515160a1b8400d817b1a9e00cc1d489d6809b00a400b800f001201342af91d500da41f46b28d67009e4164c4e8225107e41ea036c01700520024026855f23aa156c2a5804b050e003c95c820900da024401c80710d32143c252812329761342048d0611a7e41746aa864b286a403c21b4071803e089441f807080db00242ad854b0abe4af432c98612baa50d42549017020e098417398471aaa21bc568930d0dc21d1c13b404d801e00a495c8017041235b46b7908d20be088c5888039283e424c34c87c5024641fc42a848d26f2421a014c017001e002421691590aa6408c10d80291fb657dc82f82250f8a215483f848d0a1e421a014c0170012154c8ac9023043635bc6b68209001e007c2a090931f7640cc014905f083a00e429b869908d2048c8438a6f20fd00a60048553002e4564811821b212610b4025986f2d2616dc01480fb0ec6245c326907f279a4252014c0090aa6371c83f401d806a5b1c2118b8f2c4a0a9200bc00f00f2005c00e80292086354c217804b0012157c14381a1009a30cc21180fb165e242a014c0791aa610bc0049043257a152c2ad94352079005e0048421002e410200ec009002f154c821400f8012003c014800a801f003c0048017162201e46b18d6120ea41dc95e854b0039003e036800f001501b600480298aa601e483a400f801e00a403c90768053002403c8d631ac2415c211986f0aee41d495e801d8ab650d4838400f801e005e03c903a801f186402582230c9601e40048d6322ce358482b9075084661bc143900f31220d82004d6890002005c03c800f003a002c004916720ee40ec58882230c96415c2118a7730de50842b2901d036e41d4816937112a64a0c13f8aba801300a4007801d0016005cb44800100da002404880a107f20fd40198f6b04de0eac53b40a180125a240008017003a003c005802900da02a2048c0092d12000400b801d001e002c014806d0122039405080a9884647c2050c0792d1203ec007801d0016005ca1083f5046242e4489890b130216343fa891514ee15f2004d6890002005c00e800f001600a40369285001202a405086470c92192c03d88770f6902a6942800f003a002c03c80172d123dac6998d3504de108c53b986f199e099c09d970704620bb417c82fd25066284c0f829728c2048478b8a36814301e4b44928501f600a4007801d0016005c000813101ca028411894211036099c21e95ad046a03da050c0792d124a1407d800f003a002c00b8913122e231c21e83f5121613044c0858d086e6284c56891480135a240008017003a003c005802900da46048fc8f8b04ce0024871406d803e00e420f94232c021f1c8c087d30a46496c92491c518b24a1489b8f8b04be00b609886988053003c00e800b002e5a240008873044650848c088771faa3d3c9429178803b5a24000801700f2003c00e9285283200cc1fc8423087600a4016843d08c6116c036822322be026e0a9918a80db461c10b91d523fe007c0fd87cf12e249843e384af0fa614442d2980304b22274c464029ad12000400b8079003a4a1401983f9084601b4007941900524ba421e82351396126c07b80eb009d01b6b44800f003a00cc014823102260a641fc8423002e08d421d841928324a1403c800120fa03ac02c87c510aa007c05e926102aa22f41864029803a00cc1fc84192d120004014843d001e5064bc78423002e01e49eb8583113602d44dc9285005a5a7c5bd843b003e02f44b8926123fe04140aa8039113a53bc055909b0d3100a600e803307f210f421d842308324a140078079002e5a240008029005a03ac4888913122e2464241859d0a6e47fa016c04f20f900a600e803307f210f421d8423083250649428091001e01e400b968900021b0c3f291d731421d4c17682e705d60ba418e93470b0600a42578155020a53bc0558341052e00b4075804d00da026c050937b1695028658d858905462b9a04dcd83113a423c94f903080db2d242428b40809b352c822402d9226245c4828909120e1a940be884a805300b448882cb121e0134014402d81d600b42428b43167e2d042c4853720b900b659e8b4716962d242c48029a0ba11a4842401d801e01e400b968901f600a4229881b07ea333c118843b003a00b403680b9010a02bc049c47f167901b607395112f7e02842e6871b148500b6428812c803b00a422983fd003a333c40d800f00f2005cb44800123aa0684016816b044202cc857402dad12000401484531036003c03c91d5199e3d4c8b18d83044e00e4a3e87f32a22465c39191cc805301e4b4480fb001e005c0008029005a143c036881b07ea08c421e809b012647540d0897d0a1601ec5f181388137243459c8169165e192c672406d813600a4016850f094a4e3c03c968901f6003c00b8001015201b411880bb05ea0b9c07c938d096e628401b889b02d102ee3df956b150a09e43b1890080db117422b850f095e12949c7800f002e5a2401a81130a22555c082957500da05cc047976c8153117422b84af094a4e3ca848217015200d480485a50a221efcab5955704f6271c0de96832a9102a600091d5085e) (q (ReplayFast.packedGroup 6 0x5dac013854b0ab6019c0418085a86a530ca634083806600a4007817900120c0417782fb0d061a1c36186c514120b740bb932d01860054039843b087a401c00b88271c19019e9b987230876316a013c0232ed600cc22f8991005201dc01e8231005a4dcc20c8f61001e000400492f100ce07fc0a6887f017e0b6400c80830ac61a1429a843b087a10dc05b874d002e009c67b4067976609f40388901024e04d40758fd6807b00b401193730832117c7b08033001e05e403b80010012157c01e806713225c047ef80719766007c03586990faa00e43e4961d23ed019e004855f0a9e158422f80330052003c0bc807727ae221c6e782ef05ce0c54a1a91b103e210dca6193cf04f500f6004855f0ac2008c9b9841908be3d840198029001e05e403b81d903be46840dd81dd2f2a258c132814d16f62c840d18c2517662b6c5658a6b15ae164421e818515ed00b6011845f1ec200cc0048041005a312c43681df12c500b6011804100123d8401e84370a6a00b406c93730832117c0198077000200a42878ebb2f7e256c257814702462ecc2fc80970d3101060048f61007a10dc29a802d08be00a454b952b2a2211c201ec4a5202d00b622f9373001252ec21d84cc8047003c0bc80090046157c2a5855b00825b1c211986f171e00b40198ec52c4a116c9af94d3147a11cc37c8361081a5c1c17e93f12a2900b60118041005a108c5c780450012157c007807700021504153807121b601947c2402d80820024011855f001e01dc00080290a82360c13480650012157c0148d832d8e01dc143800f000205e42a08f911c1e2ef4005803d0552414c0758aa7113a498401687dc80830024011855f001e01dc000801f005205e42a0804100ce360c005826901d601b42918aff239602f444e95f524c1019e00480230abe003c03b8001003e019cbb7808521da35fc6c090db313a1f3c8734085801e01dc000801f00ce4fec3e387d30a461f3441488072ede010401980090046156c2a5855f005205e42a0826915fe525c88081231372021426b8c0703da0cb470086f7225d02160078009138a02149b88db903d649c2042cd932276627489f406780820024011854b0abe003c03b8001003e05e42a08dd9218a47c413480eb2c3a01b43e3852315fe201c8d18fe5292e2afc88e40418012008c2af800f00ee00042a0804100ce3db403290c480cf007c01c93fb083e5dbc3e387d3100e148c033813100ca1a6487690b70666426a033cf391f2a3d7c1349497257a07ac7a140418012008c2af800f00ee000401485411b0601947c8402380ce003c03b8001005205e400485410ec6008c0348041008a108c5c780711c0e438401a875c80e3003c0bc807701f600a4000800901ce10849b2890b03d208c2034c02924d1019e0149269001e01dc00080290082108cc378b8f1d8a15942338453248e003c03b8001005200242a080eb2c3a10843e687cb0f7a219c2d884a10946296c931989724dd010600f8179248e58743e387c50fa62154900830d0f9e498c02086cf15fe01ac12c825f05a1008e134821b004601b494b806a80cb09a410d802302620394024c06d15fd00b601187ff1002201c8e74029809200242a99159001e05e403b80010a82007c01480671b8e43a487592471c26385410d80eb00da148c0358be5081100a603b8001003e0124004855322b2003c0bc854110c600a487490eb252e01ac10d806c805301dc0048553001e05e443180fb0002007c02485570a8e456421693cd00ca00a46c390fd21c2362487f8f3d286a19341e8850b026210dc4cb8195083a1ffc86587d330de01ac2dc85b7213e0c9424a402980ca10b49e680770012154c007817910c603ec000801f0092150410d826900d201b403582b102623c6c2858d3b1a7a3e94a30819d0c9a3eec0168f471ee60c94014406d8fb25be43ea4069a4b649747c4864d07a204c4968406580ee00242a9800f02f2218c024854722b210b4000865d1fb657dc12991170a06013410d826900d2493c7038f892ffa2cb404f80651ffd01a60168ddf24123dcc59697fd02622d347f4806580ca1022016c0390f9e10740168f9a809b432c87087cf21e50126024807b085a4f340048553231101260048553231201240048553085a003c03b800123361974afb911722ca45fc3e7919080931d4c004855322b210b4007817900ee000430c918926e642b47aa813101ca027c202804d009203bc8c8873309ca3f440a280fb11c5012621693730012154c7aa9159215a003c03b800101ca027c20285470aae10bc6da9435086e05e488b850f064603ec024917e809b10b400491590aa646249b98f55215a003c03b800101ca027c20285470aae10bc6da9435086e18640bc8259150a0c941fb8011002656bc7e884e52322445c2878a6f2a22021c07d85cb0b9e01a41c19413049d01262e585b70266036c045986f268d003e03b800f000100a6004986f2b0a16f448b4017a59e1aa45908085015e024c59b400f80f2005c0078009041200a40268423009242342108223009e4dcc83f404f809603ec3b1892703ca242a024c009009a108cc3785332d8e00a400b8209001e012c2af82870ab647540248f6101f6013c2108acd0c12180c515911706f210da027cd6b02d250d485889008093005c01480090abe47540258287009a) (ReplayFast.packedGroup 6 0x490787cf24e5008e00b80090abe01a200bc00700ee0004014800923aa10bc00b80231b6200b462691d0805b00a403b800723a200a40038077000247540118db10012005c2ad854b085e003c0bc9435086e52ec95e84cd0bf654441de80568047005c014800700ee00048ea842f00120884069802d189a008a016c077000e00a48e84023801e01dc0008f3301ca00242ad854b085e05e4a1a80fb214a52ec95e84cd084242bc281851b132e192403d40178052001c03b81390001001e0148023000e465c0038023001e01dc00080170faa1f24b0e917e802f003c03b8001005a001c01180371eaa007c098806b01ca36d4217802902f2002407d917f2c3a10843e28855007a08c454288c712160484211843b22ca045400b403d80ee000400780370046001c8bf961d0f8a21540bc802d01f63d54072801f005200d400e91652c021f3c561919b2322119c2878aef04910076014801d04cd00de0119189000f003c01480770002007c011802d0012157c2a5855b000e00f4143817901f62cbc01b91790842013c485842322bd00de03b8009050e10bc02086c90d865b1c6d28071006d0106004855b0a96003c0bc9435189a10dca5d92bd0bf6544426683bd00e100f62178db11ea6360c8c3943502624dc403582632211001e004855b0a96157c0168023085e003c03b8001003e00a40bc85410faa1f5c3e487df27562cbc02c8051000e00e401e961d1b623d4c8c3916302623284626804d02b253da01ec42f003e45e46d290a5286a01b49b88263220900b603b800900820a1c01e802d0066008c217800f000245e46d480eb0842013c8af842317ea2ef45c7890b08b6414c944404f9b5210bc04d87cf313a4612020c03d0046462201ec023085e00f46d2802722fd00f67b0802d0046003c03b8001001258743e387d30082157c01e404188be4dcc0148077001208c4020804e807b117c2178179000200f48d881012e0100f600f84052216459412c852f2c024e748cd402d804600a48cb8029004636c42179187004f00242af804100cd008e0078077000200a40048023004e00f49b9845f005a002c20c93e50f8e1f4c2918049050e013e21d8016809300a40058f61001e01dc000920f08121f3c97c9272807b009c011800f00ee00040148009007a012420c842307da0a7400593e50f964eac7d0920f081204c43e7810924e6022493f4049801201dc000800f0052008c013803d02f201246c180350ac2153c1fb800b1c3638745ac943504ce10dc9458325053e013a024c00900ee000400780290046009c01e854100ca3e8201ec5410abe152c2ad8d8300ca34dc69c9435189a10dc9b894bb257a5f0c7a28fa302464a7a013c0230052003c0bc80770002002401380fb007a114c1f683f30d6a115c02487630106587421087cb1216013c43382990462079c0f292f304d22ecc13584a30a9e252c98089750e220c2417289768107003c03b8001005200242a08e071c123e2403290e116b2099c501404982f203ec00082870a96012407580e5306e34d4a6340498a96157c2a0890b0842107c04180493096293c6eb94c68107129495e8170807b003c0bc8077004e03ec0118001005200242a0803d0abe0a1c2a5855b01061c8cb4c9511010a0124210890b084610ec6a28016809305e478b80491afa35ec79b90dd1f8650d4bfe93711999012600f8269009102160bc80eb01ca32b4c1b8f171a6a09a457f94350fb24dc440694971e81020e03b8009050e003c0bc80fb0002020c1f38085039e0312041c51b010502160bc83cf07ce2422041d5530e2e5f62038c07700120a1c014843b0a1e10fc28d890b0452245c96596032bad013601480092d8e108cc37928301fa2fdcb8a92bd30c20de484e403d804e003c03b8001003e05e43b1803d17662634204806b07961f643ea87d710521f249d582ab283e58740c7827f23ee0564941403d807a009c007817900ee00043b180fb004600a400480830a361c6c39084cd0952129c038804d1d1611ca038c17900021d8c07d80710d524bcc3708017060e3ffc927815b11c901c60bc80fb0a8201c439c85610a9e381c7048696810700f4013800f02f201dc000876301f6008c01480090a824b2c0268071006a15842a783f7083201643e387d301060a6404281e5260250d421d84ce810b01dc01a83f717ea000400f8123028a01ac12f808508761ce2042c02900ee000412b91f68107243c4868919089e11f492e407182f200043b180fb0462243c486891908fa43840328f88809b00a403b8001001201341188a97123211c42398045084661bc17e80dd00e6242c299857f05222fdc2d48cf6809b00a4004803517ea0fdc62581d9234210f415a403d804e003c0bc807700021d8c07d8023003e00a400495092a225efc29a81232a5600d45fa83f70832016403887c70f8a1f2c38d81450fa621549d592cb00d6097c01e8467158647dc0849214807b544437684a50a1e13ec191873901aa44d2013c023001e01dc00093731ec2117c20c80271d765efc4ad8be3024601c2013c02d00464dcc20c845f1ec2003c03b800102f2002401e802701c601643e387cd0fa620a429181013062019c204804d03fe369c1348aff2202049c808406788be152c2ad8084804f00a403b803d046200b4011845f1ec24dcc01980091322)))) (q (q (ReplayFast.packedGroup 6 0x177410b826b0196017402784690a6d032e09b80e90311023601480e0807f1c5c3d49571110a018c150800900c60184a3a80ed005200fc0a7803b300d005e00380170b76018c0468717137a032c06e80290202147c5c040cb8e2e018c2c280cb0f5228343d540cb85e60bdc031875108de036a046c063002e172420c84250b0a023417b874b20a61d3a046c0c700c60084363856525261614179889f0196145c413870d0e3a132434b819b0106022c04695be8197031c02b83f10cea032a00bc5bb0d8e159420c86910d2617a42b794d1294a096400380c7002e015c1f880cb821647ba00bc56d0bd254242dd94a50d161d2436385c90d221a4c2b7860f29a209640038017020e031c010856508320f34070847110d20424065805d23ce042e09b81a518d5032e0d881ca81330084399864d1996298c4d78ced19ae1a8c04c80ca8213008441384c510360fac10d90d719a24342083c02107ce2f84833906d19a241ba082d7152d89040e21e843b104d0406030802881ff52ec30281f281fb2b6c2478ace81f7092c14b40f785d60ba414b404b809610ca07ac04b01fd03ae02580fa81cf012c11940e5809608b2071c04b04610006115800081c310c400040df884e000206ec42b000100be017800080eb01d4000403b80760002007c04b001d036e61d8be281b30f540104033830600ca06acdeb0041034e0048302819b001c86640c980122292062c0dd0429030e42c82e0817b2b8401040bb84b63eea05cc6ff065502deb6382188007000c18840b5a1920082059c805004100160028020815f059c1ec40ab80123f62054d6c70a5102861048020813717240ed409784d60082049c0090ad102460e68020811700242d94089928e0082043cb1100410216b6b91a881070024b6c407d80c23b6a03bc161027901c60048bbe80db0114af4406980123df2033c0091efd01960048f3e80bb00247bd405980123e0202bc0091f05014e0048f2280a3002478a404f80123da2026c0091e6901260048d2e80830024698403d84460082011c05f20d5008621780071b4200ac81c806100423f2c8b9916d2b7e00449b282548043001c8b68007005640e48b9803d22e2008c0048f4d02563d74421916b01d21084007c021000e01ac3ea87c914aa0164229800e807b001c015903900c245bc7ae80091e9a3684217916b29923cec8ad4023800e45cc6d0842f04b2008c8ad803d26e214a4019403d800e36842179103171a098c0638549214500ce00385ed26e20aec305402384b2001c8b980091e9a00ac81c812b010200cc8ba8f5d004200e401191712cd2215c3f6800d021606d419382392b7a440a011c033000e00ac81c8c1b004645aa019c00700c645ca015c007002d003ea4e93028013002401591e500560024007956323d500ae00788af005603d4007c00f006648a201bd2370c8e1c0c5b44033801e329200ecb150035003e004800f22b610bc0518dbd003a217c03e401da2e6003e007801782f200b2007c01d002e003c00480a3006601d401b93028067005c0079069044636f4000401d802e36f400b800f29d64c0a00bc00920aa01d4c0c400f8012028c0078209003a217c01b9392801f00ccb1280170012028c007885f21aa00de22f81491f5600ccb129285008a513c8d888c30a9e147ca1c8c10801f003c80d40179b7a0004019980d002e15049424017838a012cb12880f104a08c400480a3250a117c0a18017076a01f4030885f02922da497884e11292273c323805d2bbe0acc19f8053018d005e00480a3002e2d74c098276802f117c00480a304fa09e4a87801704fe0a440e682ae802f4a0c086807d03322a7a004c017001200b602f8029809601f200bc01719cd009e0318259273a063200bc01707fe01d4c05402380ea0004030916f22ea1c0403d401d85860af4afc401799ce005c6bc8d7710be435200bc45f00ea0ffc5f79373083201d4000803900c245cc91891d30f8a215424680f280130ffc0048001002e4194942906b00c6154c0fe4017a0ca003ea75906a8013000c22f9064800f00a400780770002002400f8007002e007411191d50016157c0118f61241e07ec3e387d30a460122011c0090052001c03b8001003a47542af822324d1007600b801d08be002400380770052008a00ec017000e01dc000802900123b1400e9163005a05aa00ec00700ee00a4004801d004747442af9188803b005c762842f000e01dc00080290046009c00e81388047003c03b80011b4a1f3c011401d8012157c014801d232d008e34386c511fa36b200ec0090abe153c2b080770002005c01983f7083210bc00791b1080a04d400e919b23c20944233852f311a5e843e8401d803e02cc8bf4017800e01dc0008009002e157c01182231eaa007403b8001000e008c1118009002e157c8bf401d801e01dc00080e5000e008c1118009002e157c01a802902f203ec00e80371faa1f3c8cd91892322143c0a38248806f01dc0008023002e00740038223001200b62af91648047002400b855f0a9e003c03b80010052008c005801d005a143c25284af271e00dc907801f03f61f1c3e591971c361f4c9d59557311a04242668bb30e3649fa01bc023005a143c252938f002e007425780090a9e00a4007812302625efc69b9556805b005c00e8029001600242af800f00ee) (ReplayFast.packedGroup 6 0x31c298800b011a50fa005c02100c201f402e9233224a007c09b835d00d63fc43ec82d52ee1000600380c70012002c26b8013000250fc29894cb0aa6156c2a580171be641a40348d830a3e04dc163923b25961fec263803e802f00240098001287e14c42a5855b0aa6532c06380630016135c018803b002e147c9658783007e4e34626403ba87e002400985310aa600c42a580630042038cb49803b005e61bc9be83f708ae5564aab886925e6184c13b8043063e0f6c03a864b20d9010e1178bd905fa081c1028657011d00c617782ff045e1aea000c0630042004c20c80010062127400a8d911be637ec0b180a28063002c01880090002031c03184d70026157c1f6855b0a96532c023851f007e010c43486c71be637ecbf780a2808f0084834805320da406c00b82c70c96038cb4980df1872159c82a403f80c6008428f8869008608441e68079007e0b1c024804700d100fe6178c27187a30fc01f81af092e02e203cc2111aee360c023d4350d9a06a4648403f984e255c6204017802e0082018c001018e018c01086c30fca00542af92f32596147c00bd06900a641b480d864b043a618a00ac0130c1e14c401f881a8003004c0008d430aa61b0c2ec85311ec651c2005c013001600043618d430aa614c4b5d943f006a55642ec971a8017001c0e580c700c6002c26b801310d2005c8a78031002a183c298803f810a556200ac4d700c600c42298869004209ac00485410abe152c1f683f32df6580cb35801509520804091803f008e01e4651841720d901e6010905521825a7405380811fc1011e0278ca300b100fe010988d084202cc3ea880f0099005622e914f002a555a018d14f099a5aec0b784a90ab6005617386e11701002e26b8013000e00240108063018e41a40e5923900d25a7491d8ff306ba449c36e849d0186360c16381cb2476002c6f98df10ab6152c0b79435048a47a48b48074801737cc6f884d70ab6152c0b7943508ae09141f6847123d230ac005401380261c5c003802100c6031c43480312cb20f9c0008061002e072c02e807d245e09ac00a4017802e031a018c00700c621a406380130e2e1c34018800126a65384956803f01ee51d43e1804707e2015c02190d901d204dc26588cc808f018c01081cb079a48cc02e90d10c9a2f4201fc717000e018c386801300620004956832126a621a40638021007e072c1e6804700be01f40729066808f008401480612466017432680e912d100fe010871707e2015c09b819b0052132c0308042806321a406396530062005e1f88675002d00c601083cd0422209c6428c910e92142c366806120d1004e38b84bb098a132401f803117d2010c03c843726e252ec1f3860500265e8c95695610cb5010e094807b24460fc402b826b1e76005cb3a91ee806312ec9b88031007e12ec95e84c90e3a1c5c0218079086e52ec1f385e90c0a004c956965305d60ba4190837101824a0c21d9684808700c4386871709764af401f87490992131438e8009018e2e34a4e82e304ee010cb2c89fb000208441a640438042031c1e68b9f16da27bc5cc861f026e016201fc4c90e2e0184287950928ea0f9c5f080c70c0a2e3404189ee806312ec95e84c90e2e09fc01f9475006203dcbd48000807f12ec95e84c90e2e00fc03c843726e252ec1f3860501ee5ea4009403f8e3a1c5c58e84bb257a132426280090042031c1e6949d05c614ac01f80010aa659d4b50953f255a0274176830500ba016423b8098807f527404b92bd042200fc017807d082e0ff4399860d178d00fe1089653012e008407191d5076a0d944f19665033e0474045403189764af438b80610a1e5424a3a8be1018e08443028b8d034d005e91d8057002b04dc0594013807e004c265881a8027000401f80310e2e42ac07794f50c221c7438680150086004c00b8aa500e5004e07b97210025010e07780da8027467c02181f32876520c6c68013037203ec05f97d505f61692021c20701cd00c6021803b2b464fcc18980e6802f000438b90ab0c2253d4077803f002a17a4ab9871d00e6030406880c7080a2fa402382030206209c26280311b1a03ac00b80ff079e4a342cf9050806354640188c692df6039c50c91530335034632d80dd04063634a8c8c69303e039c44d915303360082060c2ef11ee0c1a00ac0790012031c00a865b1b1a0bac18980f7303e4fcc44d88a1247500fe38b90ab01de53d4308871d0002030403c8009018e21a4171803f0cb6005697b965d2b7e0054a5f403f80f2031c04b8021027e1324265973d007e0d1407191d501f9030638b90ab01de00040768101104e00fc03d80c123aa041c265867501a203f400541078e2e2fa4a7a95730c22133c083865b057a596c42c82ef08c1041e38b8be900f64bdcb2e9619082a066a080c717000e14aa076c0ef01c6036e01f82030a5500fe413820307e100060038000802f1014668809d1ec9000606d80010a3e00fa000c0db0e2e018c01080170052017c041906d1a8617b4815929f203600048a640db818e018c06d806101cb51d406ec0290042017c1f8805320da40ac32682811981036e00b80db0aa600bc1fc40db802e036c2a985e481b7018c4348017287e154c1fa85310bb6131410580e505da0c7ca46896e802f005c00380c7011a01840708063004210642a9842510d2)) (q (ReplayFast.packedGroup 6 0x4b2c00d88bf037622ac9ff8094802b002c01a801126fa0014003800f10d2004ca27801507fa153ca4a401584e259ec22b8011000a001c007886900260034004800b006a005407b972101ea518404795a52e26059c0d9401588ae00d49be80070012513c030800103760a3400d801528c2023c17680d7036610dc70582a1097e153ca7783f91e92171404d87a926fe0f9200ac1bb019e504c0478315063e5dc412093b2802301bc006400f800e002c0308005002e01140088015001d005e0058035000e00149be80170022003e009800e802f002c01a937d000e009c006944f00c2001400096c7304a18c401b801726ca5db400d8b2d07fa07a40ee8ad9007a48da00bd6c72d8a01b431b9494801b002ca278035002e0114b639625291e0034ac7801900da2cb465a4019802e4a0c0b3800b304a0114a27800700c200043358949054228fc4504017800e002c00080610022019c00380050002005c79d9230802f001c00091ea802701840098040801f001c0078004802b01246f68f3b1ba10046003800510d237946f3800f9b6e012c5ac400d80c201ccac7948f0189002e0008007000a00840308067246203cc86a821b04d23cec8f5800b018e003400784250cde48dc6cf80550165003e000800701e601849188067000a3cec8f58df5171e4d94adf8055016648dcafb80a9135219b2006c001000e001403380f321aa008410d82690016031c0a5806124623cec8f580e916d21d4c282800d084a57dc5c7923d012203bc9b287332b7e0154531400d80c2001400080e3006e2d2c0d68916801703a404f84190195001603a80070046000600380010052005a000c0170002196407c8061000a198c33088690016016402e805719ba1c04027400b80021964002866310d2005c0108061003e03e4074800b0026003cadf97710022006403f80150072107479d943d24661f1c2a9805b256e00341fc83fd0b82175c2299883014a555c19b80b4802b000432c80612ee251e4adf8019002212ac330866301f2479c8f691ef0aa61ccc1fc83fd0b82620caab870d00ee5a7426180c7035a0f344b6400f8002198c00f8055002a3f8400e8553010201ac00787d508a603c200ac0550002198c01c841d1e7650f47f887c70aa6020402d936f001d004e0518f3b1bdd003e0008659293a0fd4007841918b2031c13580cb0436430479d90d0801f007c044806b0fb21f4440a88550162123406c91ec8017000400a8005804a005c010801f000219643238007001202dc434866f0e2e147cb4e800500d203a479d805523d2002c13f8013001e01ac20c87d9287e20a48ea82ae8027001c12c825f0066449a002c001000e19bc38b851f2d3a1964434801700421084002800710d2012ca1f801300b23cec8f640138842001c0438ab9009e430409580e904d2003a002c03d0002001c33787170a3e5a7432c8021003e02dc00486470016004c13f805900a200140328b31006609cc0268259018e0abc9648aec804b005c03080010cb2001c434805d246648bc29d801323cd005e03a8016803b0084135825f04d2031c88c92c32181005e0008659040621a400b805f20aa357c000865920da008407c802520d2007420d82d302c640aa012c02f0aa603841fc401da036415402980250002196483680210c8e41a406a821d28ea419ca6e844d10ae15043e98c590191005e101805f0042000432c906d002e41a400e901b036e40ac01780df28ea5bea00ec0df287d005e000801581f23372009c0010cde1c5c00496c70cb203e432380290a3e21a4005827f017a09646c282450999002e00086590a3e0184022948f25065514a6b80c502ca2e3cb62965f07de0072000c0070026005c005806300420004710801507e2015c920912d24760a0412f864b036e4b7c05e80cc802b005c000801507ba018c030800b2e82052c3919331061600ac0d497c3237612a4253860f00aa156c2a580aa8057018c030800b002a5d04000814b0e46005c1ee933106164b7c0108e2100564cdc307837307da0fccbb896fb00aa034a015c4350985005e000801507ba018c030800b2e821c8c5ea8017005a154c22b845d1a8661c430b85eb0bd20d441b980ab2ee2015200ac015002e00b400a80170056002c00087230a2e115c22e8d430d8661c417394d2805b0004391800b1bfe37f46f040178002052c39197c31a85005601580010296002c03180211c421c8c00b97c31b5e183c13a92cb0a82145c00a83f080570184005806301dd005e000800b00c6388439191d710d2145c1f89241225a48ec2108004802b490489690d923aa01c405d400b80c60004391800b00260184368814b2bbe26a41f0851f17f25e3c25487af015e1d42009c013005a000402980250142388481592df002a406a009c02d00023ed4009901a802b018c83680210502517c40988090a82154c6229550801700041ef800b00264b7c80d401380c641b40008e21205600846ad8d5f0e464a7c0db809320d23784b4c400b80020f7c01640018056001c00b80010042031c005806100fa0174917826b026e02cc079400b818e018c010800b002e000400980a100a6419c8369069004a5424a3a864b0c0640ac5e28281111e064c549400b802e00040098617093a02b412c8007018e002c6af8014802f001c00985530c2e0964056849d0002) (q (ReplayFast.packedGroup 2 0x115c19280f72e4211cc07a80170032156485f801b0cda175c4d482df2855006e07b800116d21d4cb28987103a60edc5328516803321a40008091000a012c33598a107b5005ec12810480070054005803500224df40028007001e21a4009800d00c2000400183fd2716153c966866b12925b143a993652ca2) (ReplayFast.packedGroup 1 0x1c6738007000200a40024001801601840028001000e00d4a278009001a003c434801300224df400a84350006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36465 : (runProg 6 (evenMask 217) (s36465,get4 s36465 0) p36465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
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
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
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
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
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
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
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
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h38 h70 h71 h72 h88 h98 h103 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u40 := (R u38 (R u37 (R u6 Z1909 6) 37) 38)
  have u46 := (R u38 (R u37 (R u6 Z1914 6) 37) 38)
  have u54 := (R u38 (R u37 (R u6 Z1915 6) 37) 38)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s36465 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3471,(R Z7381 u108 108),(R u1 Z3 1)⟩,⟨(R u27 Z945 27),Z5110,(R (R Z7784 u46 46) u54 54),(R u27 Z945 27)⟩,⟨Z1773,Z5572,Z1773,Z1773⟩,⟨Z2784,(R (R Z6632 u46 46) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R u1 Z411 1),Z3789,(R Z7477 u46 46),(R u1 Z411 1)⟩,⟨Z1152,Z5212,Z1152,Z1152⟩,⟨Z2228,Z5732,Z2228,Z2228⟩,⟨(R u121 Z2934 121),Z6797,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4937,(R Z7567 u88 88),(R Z616 u108 108)⟩,⟨(R u91 Z1392 91),Z5350,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2434 u103 103),Z5972,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R Z3180 u54 54),Z6877,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z783,Z5026,(R (R Z7671 u88 88) u108 108),Z783⟩,⟨Z1535,Z5435,Z1535,Z1535⟩,⟨Z2644,(R Z6380 u46 46),Z2644,Z2644⟩,⟨Z3291,(R Z7270 u40 40),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,Z7407,(R u1 Z37 1)⟩,⟨Z1005,Z5138,(R (R Z7801 u40 40) u108 108),Z1005⟩,⟨Z1838,Z5600,Z1838,Z1838⟩,⟨(R (R Z2827 u39 39) u53 53),Z6698,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z481,Z3858,(R Z7503 u88 88),Z481⟩,⟨Z1208,Z5255,Z1208,Z1208⟩,⟨Z2245,Z5762,Z2245,Z2245⟩,⟨(R u57 Z2953 57),Z6814,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4953,(R (R Z7605 u40 40) u108 108),(R Z670 u69 69)⟩,⟨(R u91 Z1429 91),Z5370,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2481,Z6016,Z2481,Z2481⟩,⟨Z3203,Z7193,Z3203,Z3203⟩⟩,⟨⟨(R u72 Z814 72),Z5043,(R Z7697 u40 40),(R u72 Z814 72)⟩,⟨Z1552,Z5465,Z1552,Z1552⟩,⟨Z2660,(R (R Z6464 u40 40) u88 88),Z2660,Z2660⟩,⟨Z3307,(R Z7287 u54 54),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3596,(R Z7430 u88 88),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,Z5165,(R Z7817 u40 40),Z1070⟩,⟨(R (R Z2058 u102 102) u103 103),Z5649,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨(R Z2856 u103 103),(R Z6761 u54 54),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z508,Z3887,(R Z7531 u40 40),Z508⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5305,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2362,Z5792,Z2362,Z2362⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6832 u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z703,Z4971,Z7623,Z703⟩,⟨Z1499,Z5392,Z1499,Z1499⟩,⟨Z2541,Z6236,Z2541,Z2541⟩,⟨Z3245,(R Z7220 u108 108),Z3245,Z3245⟩⟩,⟨⟨(R u65 Z875 65),Z5065,(R Z7714 u108 108),(R u65 Z875 65)⟩,⟨(R u91 Z1592 91),Z5493,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2679,(R Z6510 u46 46),Z2679,Z2679⟩,⟨Z3339,(R Z7312 u40 40),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z182,Z3708,Z7459,Z182⟩,⟨Z1100,Z5188,(R Z7833 u46 46),Z1100⟩,⟨Z2162,Z5709,Z2162,Z2162⟩,⟨Z2896,Z6779,Z2896,Z2896⟩⟩,⟨⟨Z560,Z4919,(R (R Z7549 u54 54) u108 108),Z560⟩,⟨Z1357,Z5328,Z1357,Z1357⟩,⟨(R (R Z2403 u39 39) u45 45),Z5850,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R Z3102 u108 108),(R Z6861 u40 40),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u71 Z752 71),Z5002,(R Z7655 u88 88),(R u71 Z752 71)⟩,⟨Z1515,Z5412,Z1515,Z1515⟩,⟨(R u98 Z2587 98),(R Z6322 u108 108),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3271,Z7243,Z3271,Z3271⟩⟩,⟨⟨Z920,Z5083,Z7732,Z920⟩,⟨Z1651,Z5535,Z1651,Z1651⟩,⟨Z2697,Z6594,Z2697,Z2697⟩,⟨Z3417,(R Z7362 u40 40),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3491,(R Z7387 u46 46),(R u1 Z10 1)⟩,⟨(R u91 Z970 91),Z5119,(R Z7788 u54 54),(R u91 Z970 91)⟩,⟨(R Z1789 u33 33),Z5579,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2792,(R (R Z6644 u54 54) u108 108),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z443 65),Z3818,Z7481,(R u65 Z443 65)⟩,⟨(R Z1174 u7 7),Z5225,(R Z1174 u7 7),(R Z1174 u7 7)⟩,⟨Z2232,Z5736,Z2232,Z2232⟩,⟨(R u121 Z2938 121),Z6801,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4941,(R Z7574 u88 88),(R (R Z642 u5 5) u45 45)⟩,⟨(R u27 Z1398 27),Z5357,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2445,Z5980,Z2445,Z2445⟩,⟨Z3186,(R Z6881 u54 54),Z3186,Z3186⟩⟩,⟨⟨Z790,Z5030,(R (R (R Z7675 u46 46) u54 54) u88 88),Z790⟩,⟨Z1540,Z5443,Z1540,Z1540⟩,⟨Z2648,(R Z6392 u54 54),Z2648,Z2648⟩,⟨Z3295,(R (R Z7275 u54 54) u108 108),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,Z7414,(R u1 Z43 1)⟩,⟨Z1030,Z5142,(R (R (R Z7805 u40 40) u46 46) u54 54),Z1030⟩,⟨Z1850,Z5606,Z1850,Z1850⟩,⟨Z2833,Z6710,Z2833,Z2833⟩⟩,⟨⟨Z485,Z3863,(R Z7507 u88 88),Z485⟩,⟨Z1219,Z5273,Z1219,Z1219⟩,⟨(R u101 Z2310 101),Z5766,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2974 121),(R Z6818 u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z674,Z4957,(R (R Z7609 u40 40) u54 54),Z674⟩,⟨Z1455,Z5375,Z1455,Z1455⟩,⟨Z2485,Z6024,Z2485,Z2485⟩,⟨Z3207,Z7197,Z3207,Z3207⟩⟩,⟨⟨Z819,Z5049,(R Z7702 u54 54),Z819⟩,⟨(R u27 Z1560 27),Z5469,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2664,(R (R Z6472 u46 46) u88 88),Z2664,Z2664⟩,⟨Z3311,Z7293,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R Z7436 u40 40),(R u65 Z130 65)⟩,⟨Z1079,Z5173,(R (R Z7821 u46 46) u108 108),Z1079⟩,⟨(R u121 Z2100 121),Z5661,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2864,Z6765,Z2864,Z2864⟩⟩,⟨⟨(R u27 Z518 27),Z4906,Z7535,(R u27 Z518 27)⟩,⟨Z1329,Z5315,Z1329,Z1329⟩,⟨Z2371,Z5811,Z2371,Z2371⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6836 u54 54),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z710,Z4980,(R Z7634 u88 88),Z710⟩,⟨Z1503,Z5398,Z1503,Z1503⟩,⟨Z2571,(R Z6264 u40 40),Z2571,Z2571⟩,⟨Z3258,(R Z7227 u88 88),Z3258,Z3258⟩⟩,⟨⟨Z901,Z5070,(R Z7718 u46 46),Z901⟩,⟨Z1606,Z5506,Z1606,Z1606⟩,⟨Z2683,(R Z6522 u54 54),Z2683,Z2683⟩,⟨Z3353,(R Z7325 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z191,Z3750,(R Z7464 u40 40),Z191⟩,⟨(R u6 Z1107 6),Z5192,(R (R Z7837 u46 46) u54 54),(R u6 Z1107 6)⟩,⟨Z2175,Z5714,Z2175,Z2175⟩,⟨(R Z2907 u88 88),Z6784,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z580,Z4924,(R Z7553 u46 46),Z580⟩,⟨(R u91 Z1379 91),Z5335,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2411,Z5854,Z2411,Z2411⟩,⟨(R u57 Z3118 57),(R Z6865 u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u71 Z759 71),Z5008,(R Z7659 u88 88),(R u71 Z759 71)⟩,⟨Z1519,Z5416,Z1519,Z1519⟩,⟨Z2604,Z6330,Z2604,Z2604⟩,⟨Z3275,(R Z7257 u40 40),Z3275,Z3275⟩⟩,⟨⟨Z925,Z5087,(R Z7772 u40 40),Z925⟩,⟨(R Z1657 u88 88),Z5543,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u101 Z2732 101),(R (R Z6606 u40 40) u46 46),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3437,(R Z7367 u54 54),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R Z7396 u54 54),(R u65 Z21 65)⟩,⟨(R u91 Z979 91),Z5124,Z7792,(R u91 Z979 91)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5591,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z2802 u102 102),(R Z6660 u46 46),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z459,Z3823,Z7485,Z459⟩,⟨(R u71 Z1190 71),Z5240,(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z2236,Z5747,Z2236,Z2236⟩,⟨(R u121 Z2942 121),Z6805,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z648,Z4945,Z7583,Z648⟩,⟨(R u91 Z1421 91),Z5361,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2464,(R Z5998 u40 40),Z2464,Z2464⟩,⟨Z3194,(R Z7176 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R Z799 u8 8),Z5035,(R (R Z7679 u54 54) u88 88),(R Z799 u8 8)⟩,⟨Z1544,Z5454,Z1544,Z1544⟩,⟨Z2652,(R Z6420 u40 40),Z2652,Z2652⟩,⟨Z3299,(R Z7279 u46 46),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3570,Z7419,(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),Z5146,(R (R Z7809 u40 40) u54 54),(R Z1038 u88 88)⟩,⟨(R u98 Z1860 98),Z5634,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2839,(R Z6752 u88 88),Z2839,Z2839⟩⟩,⟨⟨Z495,Z3874,(R Z7511 u88 88),Z495⟩,⟨(R Z1225 u8 8),Z5285,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2317 101),Z5774,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2978 121),(R (R Z6823 u46 46) u88 88),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u6 Z682 6),Z4961,(R Z7613 u108 108),(R u6 Z682 6)⟩,⟨Z1481,Z5379,Z1481,Z1481⟩,⟨(R u57 Z2490 57),(R Z6204 u40 40),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3211,Z7201,Z3211,Z3211⟩⟩,⟨⟨(R u72 Z823 72),Z5054,(R (R Z7706 u40 40) u46 46),(R u72 Z823 72)⟩,⟨(R u27 Z1570 27),Z5473,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2670,(R Z6480 u88 88),Z2670,Z2670⟩,⟨Z3315,(R Z7299 u40 40),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3619,Z7440,(R Z162 u8 8)⟩,⟨(R Z1091 u69 69),Z5177,(R Z7825 u108 108),(R Z1091 u69 69)⟩,⟨(R Z2112 u97 97),Z5687,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R (R Z2883 u40 40) u54 54),(R Z6771 u40 40),(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩⟩,⟨⟨(R u91 Z544 91),Z4910,(R Z7541 u40 40),(R u91 Z544 91)⟩,⟨Z1345,Z5319,Z1345,Z1345⟩,⟨(R Z2379 u102 102),Z5828,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3074,(R Z6850 u46 46),Z3074,Z3074⟩⟩,⟨⟨(R Z719 u70 70),Z4985,(R Z7638 u88 88),(R Z719 u70 70)⟩,⟨Z1507,Z5402,Z1507,Z1507⟩,⟨Z2578,(R Z6302 u88 88),Z2578,Z2578⟩,⟨Z3263,(R (R Z7232 u46 46) u88 88),Z3263,Z3263⟩⟩,⟨⟨Z907,Z5074,Z7723,Z907⟩,⟨Z1626,Z5513,Z1626,Z1626⟩,⟨Z2688,(R Z6570 u40 40),Z2688,Z2688⟩,⟨Z3372,(R (R Z7340 u54 54) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z334 71) 72),Z3756,(R (R Z7468 u46 46) u108 108),(R u72 (R u71 Z334 71) 72)⟩,⟨Z1128,Z5198,(R Z7842 u46 46),Z1128⟩,⟨(R Z2217 u108 108),Z5720,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2911 u88 88),Z6788,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z592,Z4928,Z7557,Z592⟩,⟨(R u91 Z1383 91),Z5340,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2420,Z5866,Z2420,Z2420⟩,⟨(R u121 Z3138 121),(R Z6869 u46 46),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u71 Z765 71),Z5014,(R (R Z7663 u40 40) u88 88),(R u71 Z765 71)⟩,⟨Z1526,Z5423,Z1526,Z1526⟩,⟨Z2626,Z6350,Z2626,Z2626⟩,⟨Z3279,Z7261,Z3279,Z3279⟩⟩,⟨⟨Z930,Z5092,(R (R Z7776 u46 46) u108 108),Z930⟩,⟨(R u98 Z1754 98),Z5548,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u101 Z2740 101),(R Z6614 u40 40),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3447,(R Z7372 u40 40),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3536,Z7402,(R u65 Z31 65)⟩,⟨Z996,Z5131,(R (R (R Z7797 u40 40) u46 46) u108 108),Z996⟩,⟨Z1818,Z5595,Z1818,Z1818⟩,⟨Z2806,Z6688,Z2806,Z2806⟩⟩,⟨⟨Z472,Z3828,(R Z7494 u108 108),Z472⟩,⟨Z1202,Z5245,Z1202,Z1202⟩,⟨Z2240,Z5751,Z2240,Z2240⟩,⟨(R u57 Z2947 57),(R Z6810 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4949,(R Z7597 u40 40),(R Z665 u69 69)⟩,⟨(R u91 Z1425 91),Z5366,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2471,(R Z6008 u46 46),Z2471,Z2471⟩,⟨Z3199,(R Z7182 u46 46),Z3199,Z3199⟩⟩,⟨⟨(R u72 Z808 72),Z5039,(R Z7684 u88 88),(R u72 Z808 72)⟩,⟨Z1548,Z5460,Z1548,Z1548⟩,⟨Z2656,(R Z6450 u88 88),Z2656,Z2656⟩,⟨Z3303,Z7283,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,(R (R Z7426 u40 40) u88 88),(R u1 Z92 1)⟩,⟨Z1047,Z5152,(R Z7813 u40 40),Z1047⟩,⟨Z2054,Z5643,Z2054,Z2054⟩,⟨Z2847,(R Z6757 u108 108),Z2847,Z2847⟩⟩,⟨⟨Z501,Z3881,Z7517,Z501⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5296,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2356,Z5780,Z2356,Z2356⟩,⟨(R u121 Z2982 121),(R Z6827 u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z694 u46 46),Z4965,(R Z7617 u108 108),(R Z694 u46 46)⟩,⟨Z1494,Z5386,Z1494,Z1494⟩,⟨(R u121 Z2525 121),Z6220,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3234,(R Z7209 u46 46),Z3234,Z3234⟩⟩,⟨⟨(R u65 Z859 65),Z5058,(R Z7710 u40 40),(R u65 Z859 65)⟩,⟨(R u91 Z1585 91),Z5485,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2675,(R Z6490 u88 88),Z2675,Z2675⟩,⟨Z3320,Z7303,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3645,(R Z7455 u46 46),(R Z166 u8 8)⟩,⟨Z1095,Z5183,(R Z7829 u108 108),Z1095⟩,⟨Z2150,Z5693,Z2150,Z2150⟩,⟨Z2888,Z6775,Z2888,Z2888⟩⟩,⟨⟨(R u91 Z554 91),Z4914,(R Z7545 u40 40),(R u91 Z554 91)⟩,⟨Z1352,Z5323,Z1352,Z1352⟩,⟨Z2388,Z5843,Z2388,Z2388⟩,⟨Z3096,(R (R Z6857 u40 40) u46 46),Z3096,Z3096⟩⟩,⟨⟨Z724,Z4996,(R Z7642 u88 88),Z724⟩,⟨Z1511,Z5406,Z1511,Z1511⟩,⟨(R u98 Z2583 98),(R Z6317 u40 40),(R u98 Z2583 98),(R u98 Z2583 98)⟩,⟨Z3267,(R Z7237 u88 88),Z3267,Z3267⟩⟩,⟨⟨Z913,Z5079,(R Z7727 u54 54),Z913⟩,⟨Z1635,Z5526,Z1635,Z1635⟩,⟨Z2693,(R Z6580 u46 46),Z2693,Z2693⟩,⟨Z3378,(R Z7347 u46 46),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z388 71) 72),Z3776,(R Z7473 u108 108),(R u72 (R u71 Z388 71) 72)⟩,⟨(R (R Z1144 u70 70) u88 88),Z5204,(R Z7846 u54 54),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2222,Z5728,Z2222,Z2222⟩,⟨(R u121 Z2930 121),Z6792,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z612,Z4932,Z7562,Z612⟩,⟨(R u91 Z1388 91),Z5345,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2429 u103 103),Z5872,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u121 Z3149 121),(R Z6873 u46 46),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z777,Z5020,(R (R (R Z7667 u46 46) u88 88) u108 108),Z777⟩,⟨Z1531,Z5428,Z1531,Z1531⟩,⟨Z2636,(R Z6372 u40 40),Z2636,Z2636⟩,⟨Z3283,(R (R Z7266 u40 40) u46 46),Z3283,Z3283⟩⟩,⟨⟨Z934,Z5100,(R Z7780 u108 108),Z934⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5564,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2748,(R Z6622 u40 40),Z2748,Z2748⟩,⟨Z3463,(R Z7376 u40 40),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,(R Z7382 u108 108),(R u1 Z5 1)⟩,⟨(R u27 Z954 27),Z5111,(R Z7785 u46 46),(R u27 Z954 27)⟩,⟨(R (R Z1786 u33 33) u39 39),Z5574,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2786,(R Z6638 u108 108),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z434 65),Z3792,(R Z7478 u46 46),(R u65 Z434 65)⟩,⟨(R Z1171 u7 7),Z5214,(R Z1171 u7 7),(R Z1171 u7 7)⟩,⟨Z2229,Z5733,Z2229,Z2229⟩,⟨(R u121 Z2935 121),(R Z6798 u40 40),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z617 u108 108),Z4938,(R (R Z7570 u40 40) u88 88),(R Z617 u108 108)⟩,⟨(R u91 Z1393 91),Z5352,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2435,Z5974,Z2435,Z2435⟩,⟨(R Z3181 u46 46),(R Z6878 u54 54),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z784,Z5027,(R (R Z7672 u88 88) u108 108),Z784⟩,⟨Z1536,Z5436,Z1536,Z1536⟩,⟨Z2645,Z6386,Z2645,Z2645⟩,⟨Z3292,(R Z7271 u40 40),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R Z7408 u54 54),(R u1 Z38 1)⟩,⟨Z1008,Z5139,(R (R Z7802 u40 40) u108 108),Z1008⟩,⟨(R u98 Z1845 98),Z5601,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2829 u39 39) u53 53),Z6700,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z482,Z3859,(R (R Z7504 u40 40) u88 88),Z482⟩,⟨Z1210,Z5256,Z1210,Z1210⟩,⟨Z2249,Z5763,Z2249,Z2249⟩,⟨(R u57 Z2954 57),(R Z6815 u54 54),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z671,Z4954,(R (R Z7606 u40 40) u46 46),Z671⟩,⟨(R u91 Z1430 91),Z5371,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2482 u108 108),(R Z6018 u54 54),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3204,(R Z7194 u40 40),Z3204,Z3204⟩⟩,⟨⟨Z815,Z5044,(R Z7699 u46 46),Z815⟩,⟨(R u27 Z1554 27),Z5466,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2661,(R (R Z6466 u88 88) u108 108),Z2661,Z2661⟩,⟨Z3308,Z7288,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3602,(R (R Z7431 u54 54) u88 88),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1072,Z5170,(R (R Z7818 u46 46) u108 108),Z1072⟩,⟨(R u57 Z2067 57),Z5655,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2857 u103 103),Z6762,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z509,Z3890,(R Z7532 u108 108),Z509⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5310,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2365,Z5793,Z2365,Z2365⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6833 u46 46),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z704,Z4975,Z7626,Z704⟩,⟨Z1500,Z5393,Z1500,Z1500⟩,⟨(R Z2565 u34 34),Z6250,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3246,(R Z7221 u46 46),Z3246,Z3246⟩⟩,⟨⟨Z878,Z5066,(R (R Z7715 u54 54) u108 108),Z878⟩,⟨(R u91 Z1596 91),Z5503,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2680,(R Z6512 u46 46),Z2680,Z2680⟩,⟨Z3341,(R Z7313 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3724,(R (R Z7461 u40 40) u108 108),(R u72 Z184 72)⟩,⟨(R u6 Z1101 6),Z5189,(R (R Z7834 u46 46) u54 54),(R u6 Z1101 6)⟩,⟨(R u98 Z2163 98),Z5710,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2897,Z6780,Z2897,Z2897⟩⟩,⟨⟨Z565,Z4920,(R Z7550 u108 108),Z565⟩,⟨Z1358,Z5329,Z1358,Z1358⟩,⟨(R (R Z2404 u39 39) u45 45),Z5851,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R Z3103 u108 108),(R Z6862 u40 40),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z754,Z5003,(R Z7656 u88 88),Z754⟩,⟨Z1516,Z5413,Z1516,Z1516⟩,⟨Z2589,(R Z6324 u108 108),Z2589,Z2589⟩,⟨Z3272,(R Z7245 u54 54),Z3272,Z3272⟩⟩,⟨⟨Z921,Z5084,(R (R Z7769 u40 40) u108 108),Z921⟩,⟨(R Z1653 u88 88),Z5537,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2698,Z6600,Z2698,Z2698⟩,⟨Z3418,(R Z7363 u108 108),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3493,Z7390,(R u1 Z15 1)⟩,⟨(R u91 Z971 91),Z5120,Z7789,(R u91 Z971 91)⟩,⟨Z1799,Z5583,Z1799,Z1799⟩,⟨Z2794,(R Z6646 u108 108),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z447 65),Z3820,Z7482,(R u65 Z447 65)⟩,⟨(R u71 Z1186 71),Z5228,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨Z2233,Z5737,Z2233,Z2233⟩,⟨(R u121 Z2939 121),Z6802,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4942,(R (R Z7575 u54 54) u88 88),(R (R Z643 u5 5) u45 45)⟩,⟨(R u27 Z1400 27),Z5358,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2454,(R Z5982 u88 88),Z2454,Z2454⟩,⟨Z3187,(R Z6882 u54 54),Z3187,Z3187⟩⟩,⟨⟨Z793,Z5032,(R (R Z7676 u46 46) u88 88),Z793⟩,⟨Z1541,Z5447,Z1541,Z1541⟩,⟨Z2649,(R Z6402 u88 88),Z2649,Z2649⟩,⟨Z3296,(R Z7276 u108 108),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3563,(R Z7415 u40 40),(R u65 Z63 65)⟩,⟨Z1031,Z5143,(R (R Z7806 u40 40) u46 46),Z1031⟩,⟨Z1854,Z5609,Z1854,Z1854⟩,⟨Z2834,Z6748,Z2834,Z2834⟩⟩,⟨⟨Z488,Z3864,(R Z7508 u88 88),Z488⟩,⟨(R Z1222 u8 8),Z5275,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2311 101),Z5771,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2975 121),(R Z6820 u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u6 Z676 6),Z4958,(R Z7610 u40 40),(R u6 Z676 6)⟩,⟨Z1469,Z5376,Z1469,Z1469⟩,⟨(R Z2486 u108 108),Z6028,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3208,Z7198,Z3208,Z3208⟩⟩,⟨⟨(R u72 Z820 72),Z5051,Z7703,(R u72 Z820 72)⟩,⟨(R u27 Z1564 27),Z5470,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2665,(R Z6474 u88 88),Z2665,Z2665⟩,⟨Z3312,Z7294,Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z141,Z3615,(R Z7437 u108 108),Z141⟩,⟨Z1081,Z5174,(R (R Z7822 u46 46) u108 108),Z1081⟩,⟨(R u121 Z2102 121),Z5665,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2866,(R Z6767 u88 88),Z2866,Z2866⟩⟩,⟨⟨(R u27 Z522 27),Z4907,(R Z7536 u54 54),(R u27 Z522 27)⟩,⟨Z1330,Z5316,Z1330,Z1330⟩,⟨Z2374,Z5813,Z2374,Z2374⟩,⟨Z3052,Z6837,Z3052,Z3052⟩⟩,⟨⟨Z713,Z4981,(R (R Z7635 u40 40) u88 88),Z713⟩,⟨Z1504,Z5399,Z1504,Z1504⟩,⟨(R u98 Z2573 98),Z6296,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3259,(R Z7229 u88 88),Z3259,Z3259⟩⟩,⟨⟨Z904,Z5071,(R Z7719 u46 46),Z904⟩,⟨Z1620,Z5507,Z1620,Z1620⟩,⟨Z2684,(R Z6524 u54 54),Z2684,Z2684⟩,⟨Z3355,(R (R Z7335 u40 40) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R u6 (R Z268 u5 5) 6) u8 8),Z3752,(R (R Z7465 u40 40) u54 54),(R (R u6 (R Z268 u5 5) 6) u8 8)⟩,⟨(R u6 Z1109 6),Z5193,(R Z7839 u46 46),(R u6 Z1109 6)⟩,⟨Z2193,Z5715,Z2193,Z2193⟩,⟨(R Z2908 u88 88),(R Z6785 u40 40),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z583,Z4925,(R (R Z7554 u46 46) u54 54),Z583⟩,⟨(R u91 Z1380 91),Z5337,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2414,Z5857,Z2414,Z2414⟩,⟨(R u121 Z3132 121),(R (R Z6866 u54 54) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z760,Z5010,(R (R (R Z7660 u40 40) u88 88) u108 108),Z760⟩,⟨Z1520,Z5417,Z1520,Z1520⟩,⟨Z2616,Z6334,Z2616,Z2616⟩,⟨Z3276,(R Z7258 u108 108),Z3276,Z3276⟩⟩,⟨⟨Z926,Z5089,(R (R Z7773 u40 40) u54 54),Z926⟩,⟨(R Z1658 u88 88),Z5544,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u101 Z2734 101),(R (R Z6608 u40 40) u46 46),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3441,Z7368,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,Z7398,(R u65 Z22 65)⟩,⟨(R u91 Z980 91),Z5125,Z7793,(R u91 Z980 91)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5592,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R Z2803 u102 102),(R (R Z6662 u46 46) u54 54),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z462,Z3824,(R Z7486 u54 54),Z462⟩,⟨(R u71 Z1193 71),Z5241,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2237,Z5748,Z2237,Z2237⟩,⟨(R u121 Z2943 121),(R Z6806 u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z654,Z4946,Z7584,Z654⟩,⟨(R u91 Z1422 91),Z5363,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2465,(R Z6000 u40 40),Z2465,Z2465⟩,⟨Z3195,Z7179,Z3195,Z3195⟩⟩,⟨⟨(R Z801 u8 8),Z5036,(R Z7680 u88 88),(R Z801 u8 8)⟩,⟨Z1545,Z5455,Z1545,Z1545⟩,⟨Z2653,(R Z6428 u46 46),Z2653,Z2653⟩,⟨Z3300,(R (R Z7280 u46 46) u54 54),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3572,(R Z7420 u54 54),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1040 u88 88),Z5148,(R Z7810 u40 40),(R Z1040 u88 88)⟩,⟨(R Z1869 u108 108),Z5635,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2841,Z6753,Z2841,Z2841⟩⟩,⟨⟨Z497,Z3875,(R Z7514 u40 40),Z497⟩,⟨(R Z1227 u8 8),Z5289,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2320 101),Z5775,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2979 121),(R Z6824 u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z683,Z4962,(R Z7614 u108 108),Z683⟩,⟨Z1482,Z5380,Z1482,Z1482⟩,⟨(R u121 Z2516 121),(R Z6206 u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3219,(R Z7203 u88 88),Z3219,Z3219⟩⟩,⟨⟨Z826,Z5055,(R Z7707 u40 40),Z826⟩,⟨(R u27 Z1572 27),Z5474,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2672,(R (R Z6482 u54 54) u88 88),Z2672,Z2672⟩,⟨Z3316,(R Z7300 u108 108),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3620,(R Z7441 u54 54),(R Z163 u8 8)⟩,⟨(R Z1092 u69 69),Z5178,(R Z7826 u108 108),(R Z1092 u69 69)⟩,⟨Z2117,Z5688,Z2117,Z2117⟩,⟨(R Z2884 u40 40),(R Z6772 u108 108),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u91 Z546 91),Z4911,(R Z7542 u40 40),(R u91 Z546 91)⟩,⟨Z1347,Z5320,Z1347,Z1347⟩,⟨(R Z2380 u102 102),Z5829,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3075,(R Z6853 u54 54),Z3075,Z3075⟩⟩,⟨⟨(R Z721 u70 70),Z4986,(R Z7639 u88 88),(R Z721 u70 70)⟩,⟨Z1508,Z5403,Z1508,Z1508⟩,⟨(R u98 Z2579 98),(R Z6304 u88 88),(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3264,(R Z7234 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z908,Z5075,(R Z7724 u54 54),Z908⟩,⟨Z1628,Z5514,Z1628,Z1628⟩,⟨Z2690,(R Z6572 u40 40),Z2690,Z2690⟩,⟨Z3373,(R Z7342 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3757,(R Z7470 u108 108),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1130,Z5201,(R Z7843 u54 54),Z1130⟩,⟨(R Z2219 u108 108),Z5721,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2915 57),Z6789,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z593,Z4929,(R Z7558 u54 54),Z593⟩,⟨(R u91 Z1384 91),Z5341,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2421,Z5869,Z2421,Z2421⟩,⟨(R u121 Z3142 121),(R Z6870 u46 46),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u71 Z768 71),Z5017,(R (R (R Z7664 u40 40) u54 54) u88 88),(R u71 Z768 71)⟩,⟨Z1528,Z5424,Z1528,Z1528⟩,⟨Z2627,(R Z6354 u88 88),Z2627,Z2627⟩,⟨Z3280,(R Z7262 u54 54),Z3280,Z3280⟩⟩,⟨⟨Z931,Z5095,(R Z7777 u108 108),Z931⟩,⟨(R u98 Z1758 98),Z5549,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u101 Z2742 101),(R Z6616 u40 40),(R u101 Z2742 101),(R u101 Z2742 101)⟩,⟨Z3449,(R Z7373 u40 40),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3539,(R Z7403 u40 40),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1001,Z5133,(R (R Z7798 u40 40) u108 108),Z1001⟩,⟨Z1826,Z5596,Z1826,Z1826⟩,⟨Z2811,(R Z6690 u54 54),Z2811,Z2811⟩⟩,⟨⟨Z475,Z3829,(R Z7495 u46 46),Z475⟩,⟨Z1203,Z5251,Z1203,Z1203⟩,⟨Z2241,Z5752,Z2241,Z2241⟩,⟨(R u57 Z2948 57),(R Z6811 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4950,(R Z7598 u108 108),(R Z666 u69 69)⟩,⟨(R u91 Z1426 91),Z5367,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2475,Z6010,Z2475,Z2475⟩,⟨Z3200,(R Z7185 u54 54),Z3200,Z3200⟩⟩,⟨⟨(R u72 Z811 72),Z5040,(R (R Z7685 u54 54) u88 88),(R u72 Z811 72)⟩,⟨Z1549,Z5461,Z1549,Z1549⟩,⟨Z2657,(R Z6452 u88 88),Z2657,Z2657⟩,⟨Z3304,(R Z7284 u54 54),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3579,(R (R Z7427 u88 88) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5153,(R Z7814 u40 40),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u72 Z2055 72),Z5644,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2850,(R Z6758 u46 46),Z2850,Z2850⟩⟩,⟨⟨Z504,Z3882,Z7518,Z504⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5298,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2358,Z5783,Z2358,Z2358⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6828 u88 88),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z698,Z4967,(R Z7618 u46 46),Z698⟩,⟨Z1495,Z5387,Z1495,Z1495⟩,⟨(R u121 Z2529 121),(R Z6222 u54 54),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3239,Z7211,Z3239,Z3239⟩⟩,⟨⟨(R u65 Z862 65),Z5060,(R Z7711 u40 40),(R u65 Z862 65)⟩,⟨(R u91 Z1586 91),Z5487,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2676,(R Z6492 u88 88),Z2676,Z2676⟩,⟨Z3321,(R Z7304 u54 54),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3647,Z7456,(R Z167 u8 8)⟩,⟨Z1096,Z5184,(R (R Z7830 u54 54) u108 108),Z1096⟩,⟨(R u98 Z2152 98),Z5695,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2890,(R Z6776 u54 54),Z2890,Z2890⟩⟩,⟨⟨(R u91 Z555 91),Z4916,(R (R Z7546 u46 46) u108 108),(R u91 Z555 91)⟩,⟨Z1354,Z5324,Z1354,Z1354⟩,⟨Z2389,Z5847,Z2389,Z2389⟩,⟨(R Z3099 u108 108),(R Z6858 u40 40),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z728,Z4997,(R (R Z7652 u40 40) u88 88),Z728⟩,⟨Z1512,Z5408,Z1512,Z1512⟩,⟨(R u98 Z2584 98),(R Z6318 u40 40),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3268,(R Z7240 u40 40),Z3268,Z3268⟩⟩,⟨⟨Z914,Z5080,Z7729,Z914⟩,⟨Z1636,Z5529,Z1636,Z1636⟩,⟨Z2694,Z6582,Z2694,Z2694⟩,⟨Z3412,Z7348,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u72 Z397 72),Z3784,(R Z7474 u46 46),(R u72 Z397 72)⟩,⟨(R (R Z1145 u70 70) u88 88),Z5205,(R Z7847 u54 54),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2224,Z5729,Z2224,Z2224⟩,⟨(R u121 Z2931 121),Z6793,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z613 u108 108),Z4933,Z7563,(R Z613 u108 108)⟩,⟨(R u91 Z1389 91),Z5347,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2430 u103 103),Z5966,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z3150 121),Z6874,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z778,Z5021,(R (R Z7668 u88 88) u108 108),Z778⟩,⟨Z1532,Z5431,Z1532,Z1532⟩,⟨Z2639,(R Z6374 u108 108),Z2639,Z2639⟩,⟨Z3284,(R Z7267 u40 40),Z3284,Z3284⟩⟩,⟨⟨Z935,Z5103,(R Z7781 u108 108),Z935⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5567,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2780,(R Z6624 u40 40),Z2780,Z2780⟩,⟨Z3465,(R (R Z7377 u46 46) u108 108),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3488,(R Z7384 u46 46),(R u1 Z6 1)⟩,⟨(R u91 Z964 91),Z5115,(R Z7786 u46 46),(R u91 Z964 91)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5577,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2788,(R Z6640 u108 108),Z2788,Z2788⟩⟩,⟨⟨(R u65 Z437 65),Z3795,Z7479,(R u65 Z437 65)⟩,⟨(R Z1172 u7 7),Z5215,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z2230,Z5734,Z2230,Z2230⟩,⟨(R u121 Z2936 121),(R Z6799 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z621,Z4939,(R (R Z7571 u88 88) u108 108),Z621⟩,⟨Z1394,Z5353,Z1394,Z1394⟩,⟨Z2441,Z5976,Z2441,Z2441⟩,⟨(R (R Z3182 u46 46) u54 54),Z6879,(R (R Z3182 u46 46) u54 54),(R (R Z3182 u46 46) u54 54)⟩⟩,⟨⟨Z787,Z5028,(R (R Z7673 u46 46) u88 88),Z787⟩,⟨Z1537,Z5439,Z1537,Z1537⟩,⟨Z2646,Z6388,Z2646,Z2646⟩,⟨Z3293,(R (R Z7272 u46 46) u108 108),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3547,Z7409,(R u6 (R u1 Z40 1) 6)⟩,⟨Z1018,Z5140,(R (R Z7803 u40 40) u46 46),Z1018⟩,⟨(R u98 Z1847 98),Z5603,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z6702 u54 54),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z483,Z3860,(R (R Z7505 u88 88) u108 108),Z483⟩,⟨Z1212,Z5258,Z1212,Z1212⟩,⟨(R u101 Z2304 101),Z5764,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2955 57),Z6816,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z672,Z4955,(R Z7607 u40 40),Z672⟩,⟨Z1446,Z5372,Z1446,Z1446⟩,⟨(R Z2483 u108 108),(R Z6020 u54 54),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3205,(R Z7195 u108 108),Z3205,Z3205⟩⟩,⟨⟨(R u72 Z817 72),Z5047,Z7700,(R u72 Z817 72)⟩,⟨(R u27 Z1558 27),Z5467,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2662,(R (R Z6468 u88 88) u108 108),Z2662,Z2662⟩,⟨Z3309,(R Z7290 u54 54),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3603,(R Z7432 u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1073,Z5171,(R (R Z7819 u46 46) u108 108),Z1073⟩,⟨(R u121 Z2093 121),Z5656,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2858 u103 103),Z6763,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z510,Z4904,(R Z7533 u46 46),Z510⟩,⟨Z1307,Z5313,Z1307,Z1307⟩,⟨Z2367,Z5799,Z2367,Z2367⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6834,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z707,Z4976,(R Z7627 u54 54),Z707⟩,⟨Z1501,Z5394,Z1501,Z1501⟩,⟨Z2568,Z6251,Z2568,Z2568⟩,⟨Z3247,Z7223,Z3247,Z3247⟩⟩,⟨⟨Z883,Z5067,(R Z7716 u108 108),Z883⟩,⟨(R u91 Z1597 91),Z5504,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2681,Z6514,Z2681,Z2681⟩,⟨Z3351,Z7316,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3727,(R (R Z7462 u40 40) u46 46),(R u72 Z185 72)⟩,⟨(R u6 Z1103 6),Z5190,(R Z7835 u46 46),(R u6 Z1103 6)⟩,⟨(R Z2166 u108 108),Z5712,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2899,(R Z6781 u88 88),Z2899,Z2899⟩⟩,⟨⟨Z576,Z4921,(R Z7551 u108 108),Z576⟩,⟨(R u27 Z1377 27),Z5333,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2406 u39 39) u45 45),Z5852,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨(R u57 Z3106 57),(R (R Z6863 u46 46) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u71 Z755 71),Z5004,(R (R Z7657 u54 54) u88 88),(R u71 Z755 71)⟩,⟨Z1517,Z5414,Z1517,Z1517⟩,⟨Z2594,(R Z6326 u46 46),Z2594,Z2594⟩,⟨Z3273,Z7246,Z3273,Z3273⟩⟩,⟨⟨Z922,Z5085,(R (R Z7770 u40 40) u46 46),Z922⟩,⟨(R Z1654 u88 88),Z5538,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2699,(R (R Z6602 u40 40) u108 108),Z2699,Z2699⟩,⟨Z3432,(R Z7364 u46 46),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3495,Z7391,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u91 Z973 91),Z5122,Z7790,(R u91 Z973 91)⟩,⟨Z1811,Z5587,Z1811,Z1811⟩,⟨Z2797,(R Z6652 u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z450 65),Z3821,(R Z7483 u54 54),(R u65 Z450 65)⟩,⟨(R u71 Z1188 71),Z5232,(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨Z2234,Z5739,Z2234,Z2234⟩,⟨(R u121 Z2940 121),(R Z6803 u54 54),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z645,Z4943,(R Z7580 u40 40),Z645⟩,⟨(R u27 Z1401 27),Z5359,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2461 u40 40) u46 46),(R Z5984 u88 88),(R (R Z2461 u40 40) u46 46),(R (R Z2461 u40 40) u46 46)⟩,⟨Z3192,Z6883,Z3192,Z3192⟩⟩,⟨⟨Z796,Z5033,(R (R Z7677 u46 46) u88 88),Z796⟩,⟨Z1542,Z5450,Z1542,Z1542⟩,⟨Z2650,Z6406,Z2650,Z2650⟩,⟨Z3297,(R Z7277 u108 108),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R Z7416 u108 108),(R u65 Z64 65)⟩,⟨(R Z1036 u88 88),Z5144,(R (R Z7807 u40 40) u46 46),(R Z1036 u88 88)⟩,⟨(R u98 Z1856 98),Z5615,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2836,Z6749,Z2836,Z2836⟩⟩,⟨⟨Z491,Z3866,(R (R Z7509 u54 54) u88 88),Z491⟩,⟨Z1223,Z5277,Z1223,Z1223⟩,⟨(R u101 Z2313 101),Z5772,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2976 121),(R (R Z6821 u40 40) u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z677,Z4959,(R Z7611 u40 40),Z677⟩,⟨Z1475,Z5377,Z1475,Z1475⟩,⟨(R Z2487 u108 108),Z6190,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3209,(R Z7199 u54 54),Z3209,Z3209⟩⟩,⟨⟨(R u72 Z821 72),Z5052,Z7704,(R u72 Z821 72)⟩,⟨(R u27 Z1565 27),Z5471,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2666,(R Z6476 u88 88),Z2666,Z2666⟩,⟨Z3313,(R Z7295 u88 88),Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z150,Z3616,(R Z7438 u46 46),Z150⟩,⟨Z1083,Z5175,(R Z7823 u108 108),Z1083⟩,⟨(R u121 Z2106 121),Z5668,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2868,Z6768,Z2868,Z2868⟩⟩,⟨⟨(R u27 Z531 27),Z4908,(R (R Z7539 u40 40) u108 108),(R u27 Z531 27)⟩,⟨Z1331,Z5317,Z1331,Z1331⟩,⟨(R Z2376 u102 102),Z5818,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3069,Z6838,Z3069,Z3069⟩⟩,⟨⟨Z716,Z4983,(R (R Z7636 u88 88) u108 108),Z716⟩,⟨Z1505,Z5400,Z1505,Z1505⟩,⟨Z2574,Z6298,Z2574,Z2574⟩,⟨Z3260,(R (R Z7230 u40 40) u88 88),Z3260,Z3260⟩⟩,⟨⟨Z905,Z5072,(R (R Z7720 u46 46) u54 54),Z905⟩,⟨Z1621,Z5508,Z1621,Z1621⟩,⟨Z2685,Z6530,Z2685,Z2685⟩,⟨Z3357,(R (R Z7336 u88 88) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z331 71) 72),Z3753,(R Z7466 u40 40),(R u72 (R u71 Z331 71) 72)⟩,⟨(R u6 Z1112 6),Z5195,(R (R Z7840 u46 46) u54 54),(R u6 Z1112 6)⟩,⟨Z2207,Z5717,Z2207,Z2207⟩,⟨(R Z2909 u88 88),(R Z6786 u108 108),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z588,Z4926,(R Z7555 u46 46),Z588⟩,⟨(R u91 Z1381 91),Z5338,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2415,Z5859,Z2415,Z2415⟩,⟨(R u121 Z3136 121),(R Z6867 u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u71 Z761 71),Z5011,(R (R (R Z7661 u40 40) u46 46) u88 88),(R u71 Z761 71)⟩,⟨Z1524,Z5420,Z1524,Z1524⟩,⟨Z2621,(R Z6338 u54 54),Z2621,Z2621⟩,⟨Z3277,(R Z7259 u46 46),Z3277,Z3277⟩⟩,⟨⟨Z927,Z5090,(R Z7774 u40 40),Z927⟩,⟨(R u98 Z1752 98),Z5545,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u101 Z2736 101),(R Z6610 u40 40),(R u101 Z2736 101),(R u101 Z2736 101)⟩,⟨Z3443,(R (R Z7370 u40 40) u108 108),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R Z7399 u88 88),(R u65 Z25 65)⟩,⟨(R u91 Z982 91),Z5126,(R Z7795 u54 54),(R u91 Z982 91)⟩,⟨(R Z1815 u97 97),Z5593,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2804 u102 102),(R (R Z6664 u46 46) u54 54),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z465,Z3825,(R Z7487 u54 54),Z465⟩,⟨(R u71 Z1194 71),Z5242,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2238,Z5749,Z2238,Z2238⟩,⟨(R u121 Z2944 121),Z6807,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z656,Z4947,(R Z7585 u54 54),Z656⟩,⟨(R u91 Z1423 91),Z5364,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2469,(R Z6002 u108 108),Z2469,Z2469⟩,⟨Z3196,(R Z7180 u40 40),Z3196,Z3196⟩⟩,⟨⟨(R Z803 u8 8),Z5037,(R Z7681 u88 88),(R Z803 u8 8)⟩,⟨Z1546,Z5456,Z1546,Z1546⟩,⟨Z2654,Z6434,Z2654,Z2654⟩,⟨Z3301,(R Z7281 u46 46),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3575,(R Z7423 u88 88),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1041 u88 88),Z5150,(R Z7811 u40 40),(R Z1041 u88 88)⟩,⟨(R u101 Z1901 101),Z5636,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2843,Z6755,Z2843,Z2843⟩⟩,⟨⟨Z498,Z3879,(R Z7515 u108 108),Z498⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5292,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2322 101),Z5776,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2980 121),(R Z6825 u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u6 Z685 6),Z4963,(R (R Z7615 u54 54) u108 108),(R u6 Z685 6)⟩,⟨Z1483,Z5382,Z1483,Z1483⟩,⟨(R u121 Z2519 121),(R Z6208 u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3232,(R Z7207 u40 40),Z3232,Z3232⟩⟩,⟨⟨Z830,Z5056,(R Z7708 u40 40),Z830⟩,⟨(R u91 Z1580 91),Z5478,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2673,(R (R Z6484 u54 54) u88 88),Z2673,Z2673⟩,⟨Z3317,(R Z7301 u46 46),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3642,(R Z7453 u40 40),(R Z164 u8 8)⟩,⟨(R Z1093 u69 69),Z5179,(R (R Z7827 u54 54) u108 108),(R Z1093 u69 69)⟩,⟨(R Z2140 u46 46),Z5690,(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨Z2886,(R Z6773 u46 46),Z2886,Z2886⟩⟩,⟨⟨(R u91 Z548 91),Z4912,(R (R Z7543 u40 40) u54 54),(R u91 Z548 91)⟩,⟨Z1350,Z5321,Z1350,Z1350⟩,⟨(R Z2381 u102 102),Z5832,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3076,Z6854,Z3076,Z3076⟩⟩,⟨⟨(R Z722 u70 70),Z4994,(R (R Z7640 u54 54) u88 88),(R Z722 u70 70)⟩,⟨Z1509,Z5404,Z1509,Z1509⟩,⟨Z2580,Z6314,Z2580,Z2580⟩,⟨Z3265,(R (R Z7235 u54 54) u88 88),Z3265,Z3265⟩⟩,⟨⟨Z909,Z5077,Z7725,Z909⟩,⟨Z1629,Z5516,Z1629,Z1629⟩,⟨Z2691,(R Z6574 u108 108),Z2691,Z2691⟩,⟨Z3375,(R Z7345 u40 40),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z384 71) 72),Z3760,(R (R Z7471 u54 54) u108 108),(R u72 (R u71 Z384 71) 72)⟩,⟨Z1139,Z5202,Z7844,Z1139⟩,⟨(R Z2220 u108 108),Z5725,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2923 57),(R Z6790 u54 54),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z603,Z4930,Z7560,Z603⟩,⟨(R u91 Z1385 91),Z5342,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2424,Z5870,Z2424,Z2424⟩,⟨(R u121 Z3143 121),(R (R Z6871 u46 46) u54 54),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u71 Z770 71),Z5018,(R (R Z7665 u40 40) u88 88),(R u71 Z770 71)⟩,⟨Z1529,Z5426,Z1529,Z1529⟩,⟨Z2630,(R Z6356 u88 88),Z2630,Z2630⟩,⟨Z3281,Z7263,Z3281,Z3281⟩⟩,⟨⟨Z932,Z5098,(R Z7778 u108 108),Z932⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5559,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u101 Z2745 101),(R (R Z6618 u40 40) u54 54),(R u101 Z2745 101),(R u101 Z2745 101)⟩,⟨Z3456,(R (R Z7374 u40 40) u54 54),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3540,(R Z7404 u108 108),Z35⟩,⟨Z1002,Z5134,(R (R Z7799 u40 40) u108 108),Z1002⟩,⟨Z1827,Z5598,Z1827,Z1827⟩,⟨Z2813,(R Z6692 u54 54),Z2813,Z2813⟩⟩,⟨⟨Z478,Z3830,Z7497,Z478⟩,⟨Z1205,Z5252,Z1205,Z1205⟩,⟨Z2242,Z5757,Z2242,Z2242⟩,⟨(R u57 Z2950 57),(R Z6812 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4951,(R Z7599 u46 46),(R Z668 u69 69)⟩,⟨(R u91 Z1427 91),Z5368,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2476,Z6012,Z2476,Z2476⟩,⟨Z3201,(R Z7190 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u72 Z812 72),Z5041,(R (R Z7686 u54 54) u88 88),(R u72 Z812 72)⟩,⟨Z1550,Z5462,Z1550,Z1550⟩,⟨Z2658,(R Z6458 u88 88),Z2658,Z2658⟩,⟨Z3305,Z7285,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R (R Z7428 u46 46) u88 88),(R u65 Z116 65)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5154,(R (R Z7815 u40 40) u54 54),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u72 Z2056 72),Z5647,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R Z2853 u103 103),Z6759,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z506,Z3884,(R Z7519 u54 54),Z506⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5300,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2359,Z5785,Z2359,Z2359⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6830,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z700,Z4969,(R (R Z7620 u46 46) u54 54),Z700⟩,⟨Z1496,Z5390,Z1496,Z1496⟩,⟨(R u121 Z2532 121),(R Z6224 u54 54),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3240,(R Z7212 u54 54),Z3240,Z3240⟩⟩,⟨⟨(R u65 Z866 65),Z5061,(R (R Z7712 u46 46) u108 108),(R u65 Z866 65)⟩,⟨(R u91 Z1590 91),Z5490,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2677,(R Z6502 u40 40),Z2677,Z2677⟩,⟨Z3326,Z7305,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z175,Z3649,Z7457,Z175⟩,⟨Z1097,Z5185,(R (R Z7831 u54 54) u108 108),Z1097⟩,⟨(R u98 Z2160 98),Z5699,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2891,Z6777,Z2891,Z2891⟩⟩,⟨⟨(R u91 Z557 91),Z4917,(R Z7547 u108 108),(R u91 Z557 91)⟩,⟨Z1355,Z5325,Z1355,Z1355⟩,⟨Z2392,Z5848,Z2392,Z2392⟩,⟨Z3100,(R Z6859 u40 40),Z3100,Z3100⟩⟩,⟨⟨Z747,Z4999,(R (R Z7653 u88 88) u108 108),Z747⟩,⟨Z1513,Z5409,Z1513,Z1513⟩,⟨Z2585,(R Z6319 u40 40),Z2585,Z2585⟩,⟨Z3269,(R Z7241 u108 108),Z3269,Z3269⟩⟩,⟨⟨Z916,Z5081,(R Z7730 u54 54),Z916⟩,⟨Z1644,Z5532,Z1644,Z1644⟩,⟨Z2695,Z6584,Z2695,Z2695⟩,⟨Z3413,Z7349,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R u72 (R Z405 u70 70) 72) u88 88),Z3786,(R Z7475 u46 46),(R (R u72 (R Z405 u70 70) 72) u88 88)⟩,⟨(R (R Z1147 u70 70) u88 88),Z5206,Z7848,(R (R Z1147 u70 70) u88 88)⟩,⟨Z2226,Z5730,Z2226,Z2226⟩,⟨(R u121 Z2932 121),(R Z6794 u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z614 u108 108),Z4934,(R Z7564 u54 54),(R Z614 u108 108)⟩,⟨(R u91 Z1390 91),Z5348,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2432 u103 103),Z5968,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3155,(R Z6875 u54 54),Z3155,Z3155⟩⟩,⟨⟨Z780,Z5022,(R (R Z7669 u88 88) u108 108),Z780⟩,⟨Z1533,Z5432,Z1533,Z1533⟩,⟨Z2641,(R Z6376 u108 108),Z2641,Z2641⟩,⟨Z3286,(R Z7268 u40 40),Z3286,Z3286⟩⟩,⟨⟨Z936,Z5104,(R Z7782 u46 46),Z936⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5568,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2781,(R Z6626 u40 40),Z2781,Z2781⟩,⟨Z3469,(R Z7379 u108 108),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R (R Z7385 u46 46) u54 54),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),Z5116,Z7787,(R u91 Z967 91)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5578,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2790,(R (R Z6642 u54 54) u108 108),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z441 65),Z3799,(R Z7480 u54 54),(R u65 Z441 65)⟩,⟨(R Z1173 u7 7),Z5221,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2231,Z5735,Z2231,Z2231⟩,⟨(R u121 Z2937 121),(R Z6800 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4940,(R (R Z7572 u46 46) u88 88),(R (R Z640 u5 5) u45 45)⟩,⟨(R u27 Z1395 27),Z5356,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2442,Z5978,Z2442,Z2442⟩,⟨(R (R Z3184 u46 46) u54 54),Z6880,(R (R Z3184 u46 46) u54 54),(R (R Z3184 u46 46) u54 54)⟩⟩,⟨⟨Z789,Z5029,(R (R Z7674 u46 46) u88 88),Z789⟩,⟨Z1539,Z5441,Z1539,Z1539⟩,⟨Z2647,(R Z6390 u54 54),Z2647,Z2647⟩,⟨Z3294,(R Z7274 u108 108),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3548,Z7412,(R u6 (R u1 Z41 1) 6)⟩,⟨Z1029,Z5141,(R (R Z7804 u40 40) u46 46),Z1029⟩,⟨(R u98 Z1848 98),Z5604,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2831 u39 39),(R Z6706 u54 54),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z484,Z3861,(R (R Z7506 u46 46) u88 88),Z484⟩,⟨Z1216,Z5261,Z1216,Z1216⟩,⟨(R u101 Z2307 101),Z5765,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2973 121),Z6817,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u6 Z673 6),Z4956,(R Z7608 u40 40),(R u6 Z673 6)⟩,⟨Z1447,Z5374,Z1447,Z1447⟩,⟨(R Z2484 u108 108),Z6022,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3206,(R Z7196 u46 46),Z3206,Z3206⟩⟩,⟨⟨(R u72 Z818 72),Z5048,Z7701,(R u72 Z818 72)⟩,⟨(R u27 Z1559 27),Z5468,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2663,(R (R Z6470 u46 46) u88 88),Z2663,Z2663⟩,⟨Z3310,(R Z7291 u54 54),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R Z7433 u88 88),(R u65 Z129 65)⟩,⟨Z1077,Z5172,(R (R (R Z7820 u46 46) u54 54) u108 108),Z1077⟩,⟨(R u121 Z2096 121),Z5659,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2859,Z6764,Z2859,Z2859⟩⟩,⟨⟨Z511,Z4905,Z7534,Z511⟩,⟨Z1324,Z5314,Z1324,Z1324⟩,⟨Z2368,Z5807,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6835,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z709,Z4979,(R Z7631 u54 54),Z709⟩,⟨Z1502,Z5397,Z1502,Z1502⟩,⟨(R u98 Z2570 98),(R Z6262 u40 40),(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3257,(R Z7224 u54 54),Z3257,Z3257⟩⟩,⟨⟨Z898,Z5068,(R Z7717 u108 108),Z898⟩,⟨(R u91 Z1598 91),Z5505,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2682,Z6516,Z2682,Z2682⟩,⟨Z3352,(R Z7324 u40 40),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3729,(R Z7463 u40 40),(R u72 Z186 72)⟩,⟨Z1106,Z5191,(R Z7836 u46 46),Z1106⟩,⟨Z2170,Z5713,Z2170,Z2170⟩,⟨Z2902,Z6782,Z2902,Z2902⟩⟩,⟨⟨Z578,Z4922,(R Z7552 u46 46),Z578⟩,⟨(R u91 Z1378 91),Z5334,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2409,Z5853,Z2409,Z2409⟩,⟨(R u57 Z3112 57),(R Z6864 u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u71 Z758 71),Z5005,(R Z7658 u88 88),(R u71 Z758 71)⟩,⟨Z1518,Z5415,Z1518,Z1518⟩,⟨Z2600,(R Z6328 u46 46),Z2600,Z2600⟩,⟨Z3274,Z7247,Z3274,Z3274⟩⟩,⟨⟨Z924,Z5086,(R Z7771 u40 40),Z924⟩,⟨(R Z1656 u88 88),Z5539,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u101 Z2729 101),(R (R Z6604 u40 40) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3433,Z7366,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R Z7392 u54 54),(R u65 Z19 65)⟩,⟨(R u91 Z977 91),Z5123,(R Z7791 u54 54),(R u91 Z977 91)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5588,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R Z2800 u102 102),(R Z6658 u46 46),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z455,Z3822,Z7484,Z455⟩,⟨Z1189,Z5235,Z1189,Z1189⟩,⟨Z2235,Z5743,Z2235,Z2235⟩,⟨(R u121 Z2941 121),Z6804,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z647,Z4944,(R Z7581 u108 108),Z647⟩,⟨(R u27 Z1404 27),Z5360,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2463,Z5994,Z2463,Z2463⟩,⟨Z3193,Z7173,Z3193,Z3193⟩⟩,⟨⟨(R Z798 u8 8),Z5034,(R Z7678 u88 88),(R Z798 u8 8)⟩,⟨Z1543,Z5452,Z1543,Z1543⟩,⟨Z2651,(R Z6418 u40 40),Z2651,Z2651⟩,⟨Z3298,(R Z7278 u46 46),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3569,(R Z7417 u46 46),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1037 u88 88),Z5145,(R Z7808 u40 40),(R Z1037 u88 88)⟩,⟨(R u98 Z1857 98),Z5621,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2837,Z6751,Z2837,Z2837⟩⟩,⟨⟨Z492,Z3868,(R Z7510 u88 88),Z492⟩,⟨(R Z1224 u8 8),Z5282,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2316 101),Z5773,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2977 121),(R (R Z6822 u88 88) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u6 Z679 6),Z4960,(R (R Z7612 u46 46) u108 108),(R u6 Z679 6)⟩,⟨Z1476,Z5378,Z1476,Z1476⟩,⟨Z2488,(R Z6202 u40 40),Z2488,Z2488⟩,⟨Z3210,Z7200,Z3210,Z3210⟩⟩,⟨⟨Z822,Z5053,(R (R Z7705 u40 40) u108 108),Z822⟩,⟨(R u27 Z1566 27),Z5472,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2667,(R Z6478 u88 88),Z2667,Z2667⟩,⟨Z3314,Z7298,Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z161,Z3617,Z7439,Z161⟩,⟨(R Z1089 u69 69),Z5176,(R (R Z7824 u54 54) u108 108),(R Z1089 u69 69)⟩,⟨(R u121 Z2109 121),Z5669,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2877,Z6770,Z2877,Z2877⟩⟩,⟨⟨(R u91 Z541 91),Z4909,(R (R Z7540 u40 40) u46 46),(R u91 Z541 91)⟩,⟨Z1344,Z5318,Z1344,Z1344⟩,⟨(R Z2377 u102 102),Z5820,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3073,(R Z6848 u40 40),Z3073,Z3073⟩⟩,⟨⟨(R Z718 u70 70),Z4984,(R (R Z7637 u46 46) u88 88),(R Z718 u70 70)⟩,⟨Z1506,Z5401,Z1506,Z1506⟩,⟨(R u98 Z2577 98),Z6300,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3262,(R (R Z7231 u88 88) u108 108),Z3262,Z3262⟩⟩,⟨⟨Z906,Z5073,(R Z7722 u46 46),Z906⟩,⟨Z1622,Z5511,Z1622,Z1622⟩,⟨Z2686,Z6532,Z2686,Z2686⟩,⟨Z3359,(R (R Z7337 u46 46) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z332 71) 72),Z3754,(R Z7467 u40 40),(R u72 (R u71 Z332 71) 72)⟩,⟨Z1126,Z5196,(R (R Z7841 u46 46) u54 54),Z1126⟩,⟨Z2209,Z5718,Z2209,Z2209⟩,⟨(R Z2910 u88 88),(R Z6787 u46 46),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z590,Z4927,(R Z7556 u46 46),Z590⟩,⟨(R u91 Z1382 91),Z5339,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2418,Z5863,Z2418,Z2418⟩,⟨(R u121 Z3137 121),(R Z6868 u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u71 Z764 71),Z5013,(R (R Z7662 u40 40) u88 88),(R u71 Z764 71)⟩,⟨Z1525,Z5421,Z1525,Z1525⟩,⟨Z2623,(R Z6340 u54 54),Z2623,Z2623⟩,⟨Z3278,Z7260,Z3278,Z3278⟩⟩,⟨⟨Z929,Z5091,(R Z7775 u40 40),Z929⟩,⟨(R u98 Z1753 98),Z5546,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u101 Z2738 101),(R Z6612 u40 40),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3446,(R (R Z7371 u40 40) u46 46),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3525,Z7400,(R u65 Z26 65)⟩,⟨Z989,Z5127,Z7796,Z989⟩,⟨(R (R Z1817 u97 97) u103 103),Z5594,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z2805 u102 102),Z6686,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z471,Z3827,(R Z7493 u40 40),Z471⟩,⟨(R Z1196 u88 88),Z5244,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2239,Z5750,Z2239,Z2239⟩,⟨(R u121 Z2945 121),Z6809,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z660,Z4948,Z7587,Z660⟩,⟨(R u91 Z1424 91),Z5365,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2470,(R Z6006 u46 46),Z2470,Z2470⟩,⟨Z3198,(R Z7181 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u72 Z805 72),Z5038,(R (R Z7682 u54 54) u88 88),(R u72 Z805 72)⟩,⟨Z1547,Z5457,Z1547,Z1547⟩,⟨Z2655,(R Z6438 u54 54),Z2655,Z2655⟩,⟨Z3302,(R Z7282 u46 46),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z88,Z3577,(R Z7425 u88 88),Z88⟩,⟨Z1042,Z5151,(R (R Z7812 u40 40) u54 54),Z1042⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z5637,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2845,(R Z6756 u40 40),Z2845,Z2845⟩⟩,⟨⟨Z499,Z3880,(R Z7516 u46 46),Z499⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5293,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2325,Z5779,Z2325,Z2325⟩,⟨(R u121 Z2981 121),(R (R Z6826 u54 54) u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u6 Z688 6),Z4964,(R Z7616 u108 108),(R u6 Z688 6)⟩,⟨Z1493,Z5383,Z1493,Z1493⟩,⟨(R u121 Z2523 121),Z6218,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3233,(R Z7208 u108 108),Z3233,Z3233⟩⟩,⟨⟨(R u1 Z836 1),Z5057,(R (R Z7709 u40 40) u54 54),(R u1 Z836 1)⟩,⟨(R u91 Z1584 91),Z5481,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2674,(R Z6486 u88 88),Z2674,Z2674⟩,⟨Z3319,Z7302,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z165,Z3644,(R Z7454 u108 108),Z165⟩,⟨(R Z1094 u69 69),Z5180,(R Z7828 u108 108),(R Z1094 u69 69)⟩,⟨(R u98 Z2148 98),Z5691,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2887,Z6774,Z2887,Z2887⟩⟩,⟨⟨(R u91 Z550 91),Z4913,(R Z7544 u40 40),(R u91 Z550 91)⟩,⟨Z1351,Z5322,Z1351,Z1351⟩,⟨Z2382,Z5834,Z2382,Z2382⟩,⟨Z3089,(R (R Z6856 u40 40) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R Z723 u70 70),Z4995,(R Z7641 u88 88),(R Z723 u70 70)⟩,⟨Z1510,Z5405,Z1510,Z1510⟩,⟨(R u98 Z2581 98),Z6316,(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨Z3266,(R Z7236 u88 88),Z3266,Z3266⟩⟩,⟨⟨Z910,Z5078,Z7726,Z910⟩,⟨Z1632,Z5525,Z1632,Z1632⟩,⟨Z2692,(R Z6576 u108 108),Z2692,Z2692⟩,⟨Z3376,(R Z7346 u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z386 71) 72),Z3763,(R Z7472 u108 108),(R u72 (R u71 Z386 71) 72)⟩,⟨(R (R Z1142 u70 70) u88 88),Z5203,Z7845,(R (R Z1142 u70 70) u88 88)⟩,⟨(R Z2221 u108 108),Z5727,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2926 57),Z6791,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z605,Z4931,(R Z7561 u54 54),Z605⟩,⟨(R u91 Z1387 91),Z5343,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2427,Z5871,Z2427,Z2427⟩,⟨(R u121 Z3144 121),(R Z6872 u46 46),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z773,Z5019,(R (R Z7666 u40 40) u88 88),Z773⟩,⟨Z1530,Z5427,Z1530,Z1530⟩,⟨Z2632,(R Z6370 u40 40),Z2632,Z2632⟩,⟨Z3282,(R (R Z7265 u40 40) u108 108),Z3282,Z3282⟩⟩,⟨⟨Z933,Z5099,(R (R Z7779 u54 54) u108 108),Z933⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5563,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u101 Z2746 101),(R (R Z6620 u40 40) u54 54),(R u101 Z2746 101),(R u101 Z2746 101)⟩,⟨Z3460,(R Z7375 u40 40),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3543,(R Z7405 u46 46),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1003,Z5136,(R (R (R Z7800 u40 40) u54 54) u108 108),Z1003⟩,⟨Z1828,Z5599,Z1828,Z1828⟩,⟨Z2815,Z6694,Z2815,Z2815⟩⟩,⟨⟨Z480,Z3854,(R Z7498 u54 54),Z480⟩,⟨Z1206,Z5253,Z1206,Z1206⟩,⟨Z2243,Z5761,Z2243,Z2243⟩,⟨(R u57 Z2952 57),Z6813,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4952,Z7600,(R Z669 u69 69)⟩,⟨(R u91 Z1428 91),Z5369,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2477,Z6014,Z2477,Z2477⟩,⟨Z3202,Z7191,Z3202,Z3202⟩⟩,⟨⟨Z813,Z5042,(R Z7687 u88 88),Z813⟩,⟨Z1551,Z5463,Z1551,Z1551⟩,⟨Z2659,(R (R Z6462 u40 40) u88 88),Z2659,Z2659⟩,⟨Z3306,Z7286,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,(R Z7429 u88 88),(R u65 Z118 65)⟩,⟨(R (R Z1067 u5 5) u53 53),Z5158,(R (R Z7816 u40 40) u54 54),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u72 Z2057 72),Z5648,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R Z2855 u103 103),Z6760,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z507,Z3886,Z7521,Z507⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5304,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2361,Z5789,Z2361,Z2361⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6831 u40 40),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z701,Z4970,(R Z7621 u46 46),Z701⟩,⟨Z1498,Z5391,Z1498,Z1498⟩,⟨(R Z2537 u97 97),Z6234,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3241,(R Z7219 u40 40),Z3241,Z3241⟩⟩,⟨⟨(R u65 Z868 65),Z5062,(R Z7713 u108 108),(R u65 Z868 65)⟩,⟨(R u91 Z1591 91),Z5491,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2678,(R Z6504 u40 40),Z2678,Z2678⟩,⟨Z3337,Z7306,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z177,Z3651,(R Z7458 u54 54),Z177⟩,⟨(R u6 Z1098 6),Z5187,(R Z7832 u108 108),(R u6 Z1098 6)⟩,⟨(R u98 Z2161 98),Z5700,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2893,Z6778,Z2893,Z2893⟩⟩,⟨⟨(R u91 Z558 91),Z4918,(R Z7548 u108 108),(R u91 Z558 91)⟩,⟨Z1356,Z5327,Z1356,Z1356⟩,⟨Z2401,Z5849,Z2401,Z2401⟩,⟨(R Z3101 u108 108),(R (R Z6860 u40 40) u54 54),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z749 u7 7),Z5000,(R (R Z7654 u46 46) u88 88),(R Z749 u7 7)⟩,⟨Z1514,Z5410,Z1514,Z1514⟩,⟨(R u98 Z2586 98),(R Z6320 u40 40),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3270,(R Z7242 u46 46),Z3270,Z3270⟩⟩,⟨⟨Z918,Z5082,(R Z7731 u54 54),Z918⟩,⟨Z1648,Z5534,Z1648,Z1648⟩,⟨Z2696,(R Z6590 u54 54),Z2696,Z2696⟩,⟨Z3415,(R Z7350 u54 54),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z406,Z3787,(R (R Z7476 u46 46) u54 54),Z406⟩,⟨Z1148,Z5208,(R Z7850 u54 54),Z1148⟩,⟨Z2227,Z5731,Z2227,Z2227⟩,⟨(R u121 Z2933 121),Z6795,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4935,(R Z7565 u54 54),(R Z615 u108 108)⟩,⟨(R u91 Z1391 91),Z5349,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2433 u103 103),Z5970,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3158,Z6876,Z3158,Z3158⟩⟩,⟨⟨Z781,Z5025,(R (R (R Z7670 u54 54) u88 88) u108 108),Z781⟩,⟨Z1534,Z5433,Z1534,Z1534⟩,⟨Z2642,(R Z6378 u46 46),Z2642,Z2642⟩,⟨Z3289,(R (R Z7269 u40 40) u54 54),Z3289,Z3289⟩⟩,⟨⟨(R u27 Z941 27),Z5108,(R Z7783 u46 46),(R u27 Z941 27)⟩,⟨Z1765,Z5569,Z1765,Z1765⟩,⟨Z2783,(R Z6628 u40 40),Z2783,Z2783⟩,⟨Z3470,(R (R Z7380 u54 54) u108 108),Z3470,Z3470⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36465 ok36465)
