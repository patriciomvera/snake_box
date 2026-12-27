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
private def s29753 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224751857) (lf 57349) (lf 57349)) (node (lf 15503515783) (lf 9297915703657241051164) (lf 15503515783) (lf 15503515783)) (node (lf 96718788228421268288241712) (lf 9298276037806919712880) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66527500509225) (lf 7674584206371291693076) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1204243) (lf 3260721) (lf 1204243) (lf 1204243)) (node (lf 846773498580123812) (lf 8855211866882985787432) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1513271053890756680) (lf 806237802793877540) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1080995317913796782) (lf 8191345275000580702288) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 720660063086346376) (lf 3539313) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103915996881045) (lf 7822284272944942678060) (lf 103915996881045) (lf 103915996881045)) (node (lf 16846151899) (lf 8781695088973470040072) (lf 16846151899) (lf 16846151899)) (lf 1728691)) (node (node (lf 18144022470681) (lf 9297933715856727310360) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570860085) (lf 9150485886046581620800) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010280529) (lf 127554758180906) (lf 70925010280529) (lf 70925010280529)) (lf 141304224522429))) (node (node (node (lf 2483101701) (lf 3195139) (lf 2483101701) (lf 2483101701)) (node (lf 128104447385737) (lf 9297996768450533867548) (lf 128104447385737) (lf 128104447385737)) (node (lf 9445602264933595545776) (lf 1071955126732570632) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16712016041) (lf 8191291202118238208026) (lf 16712016041) (lf 16712016041))) (node (node (lf 83418980732527781374738436) (lf 3440961) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 8855301938875533361192) (lf 11745452199) (lf 11745452199)) (node (lf 12544308438262711230484) (lf 130853897093208) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 62129722695761) (lf 1071978764487606360) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 102815008776339) (lf 3383707) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564839) (lf 8855446056262632734764) (lf 1564839) (lf 1564839)) (node (lf 139103053766813) (lf 130851816718356) (lf 139103053766813) (lf 139103053766813)) (lf 16443416757)) (node (node (lf 15100813471) (lf 8855274908481676066840) (lf 15100813471) (lf 15100813471)) (node (lf 106115557187741) (lf 9298167925027583557696) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214564843680) (lf 12617187388) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 69826438225983))) (node (node (node (lf 1237127) (lf 3277077) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 7379454321087469649950) (lf 102815948431523) (lf 102815948431523)) (node (lf 127008023044231) (lf 12617932860) (lf 127008023044231) (lf 127008023044231)) (node (lf 1639378441600868396) (lf 1153009474127724576) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 7822230218758660702340) (lf 3391829) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11216124826914795126824) (lf 8486466136592473571368) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1108007568553951430) (lf 120955406614536) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141303419363537)) (node (node (lf 51131384602653) (lf 9297861658262689251352) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416622745) (lf 9298059828740921819182) (lf 12416622745) (lf 12416622745)) (node (lf 1576312652513853470) (lf 90170691190816) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 1153058410315284712)) (node (node (lf 11476983971) (lf 8855392002071987912728) (lf 11476983971) (lf 11476983971)) (node (lf 139100905906333) (lf 9150593976835685220424) (lf 139100905906333) (lf 139100905906333)) (node (lf 1908901) (lf 120960238452816) (lf 1908901) (lf 1908901)) (lf 9408965512754617893054))) (node (node (node (lf 13490004101) (lf 3326241) (lf 13490004101) (lf 13490004101)) (node (lf 59926403964965) (lf 8265105202209998159902) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745161) (lf 15839158380) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438291503) (lf 8560226095687728234544) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7895918115861830975622) (lf 3228009) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 434227) (lf 7084333445201925619756) (lf 434227) (lf 434227)) (node (lf 53332287332377) (lf 792708307113869320) (lf 53332287332377) (lf 53332287332377)) (lf 9445818463007429755056)) (node (node (lf 990895282853224596) (lf 8264898033328603856920) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 103916399583387) (lf 8855337974269622157364) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690051161) (lf 108862657576996) (lf 53332690051161) (lf 53332690051161)) (lf 16846119099)) (node (node (lf 11611218085) (lf 9150666008041444212760) (lf 11611218085) (lf 11611218085)) (node (lf 12953575599) (lf 9372026969911710318676) (lf 12953575599) (lf 12953575599)) (node (lf 131407143297191) (lf 140752253354076) (lf 131407143297191) (lf 131407143297191)) (lf 70926889525313)))) (node (node (node (node (lf 286727) (lf 141304224555201) (lf 286727) (lf 286727)) (node (lf 57727649128487) (lf 7895981168451274506268) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691421873) (lf 1466487) (lf 106115691421873) (lf 106115691421873)) (node (lf 13282196226605859799080) (lf 936830092259754004) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 10403094675) (lf 3522869) (lf 10403094675) (lf 10403094675)) (node (lf 1062952877965025444) (lf 8264925063722461151272) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16175079633) (lf 1044933531249999914) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 8560289163674697580624) (lf 1974385) (lf 1974385))) (node (node (lf 828750302635262088) (lf 3408249) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9002839869819446395028) (lf 9150449846254446313516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029675162) (lf 87970862596116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8389566549)) (node (node (lf 53330676293661) (lf 7895990173451506008088) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738221977645) (lf 8486457142587358347328) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025212113) (lf 103365904662576) (lf 123710025212113) (lf 123710025212113)) (lf 139104127525053))) (node (node (node (lf 1122437) (lf 3318163) (lf 1122437) (lf 1122437)) (node (lf 8560081976655523119240) (lf 8486367050803601473564) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9445602263833815416992) (lf 12013797408) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040960235) (lf 7674638256163890004000) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657363) (lf 3211591) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452263) (lf 8265042157312772997160) (lf 16040452263) (lf 16040452263)) (node (lf 16443482325) (lf 1153049059969204328) (lf 16443482325) (lf 16443482325)) (node (lf 70926084153425) (lf 8781695135152958406748) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 981886983952629915) (lf 6198808653873847435288) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2023591) (lf 9150666019036560490540) (lf 2023591) (lf 2023591)) (node (lf 139103053717661) (lf 93468823470106) (lf 139103053717661) (lf 139103053717661)) (lf 974935)) (node (node (lf 15100813469) (lf 8265006119719660945432) (lf 15100813469) (lf 15100813469)) (node (lf 139100906021045) (lf 9298239982621621616704) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925347) (lf 129754989428796) (lf 1925347) (lf 1925347)) (lf 141304358985967))) (node (node (node (lf 13356032135) (lf 3408153) (lf 13356032135) (lf 13356032135)) (node (lf 129205167055019) (lf 7895981169550786134046) (lf 129205167055019) (lf 129205167055019)) (node (lf 1035945575462789254) (lf 13960110160) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16980484331) (lf 9445732852826087604256) (lf 16980484331) (lf 16980484331))) (node (node (lf 2080579607) (lf 3342685) (lf 2080579607) (lf 2080579607)) (node (lf 11879702701) (lf 8855446054063609479208) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348821) (lf 130851011411976) (lf 53332287348821) (lf 53332287348821)) (lf 132507057856721)) (node (node (lf 121506840682651) (lf 7822131139562495524888) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711688377) (lf 9150593962542034059310) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862871) (lf 108862389141536) (lf 140202833862871) (lf 140202833862871)) (lf 1153058410315186360)) (node (node (lf 24741763391523) (lf 8265105198911463276568) (lf 24741763391523) (lf 24741763391523)) (node (lf 9298023808194401632412) (lf 9298239987019668127816) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1099008067021586596) (lf 130855843250256) (lf 1099008067021586596) (lf 1099008067021586596)) (lf 70927023841377))) (node (node (node (lf 7379454317793297612932) (lf 3260709) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59927477755949) (lf 9371954882630858309662) (lf 59927477755949) (lf 59927477755949)) (node (lf 13490512009) (lf 16577839214) (lf 13490512009) (lf 13490512009)) (node (lf 13503584177088541540398) (lf 8707854091473201627184) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 18143619751945) (lf 3195245) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466531) (lf 8855220876281263800364) (lf 1466531) (lf 1466531)) (node (lf 66526963769417) (lf 8117459179931387346952) (lf 66526963769417) (lf 66526963769417)) (lf 2056437)) (node (node (lf 10805829787) (lf 9297915701458217795608) (lf 10805829787) (lf 10805829787)) (node (lf 7010609527555859234970) (lf 8855446060660679245876) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332690018385) (lf 122056797306916) (lf 53332690018385) (lf 53332690018385)) (lf 114852675792889672658419772)) (node (node (lf 1368103) (lf 9372062965723380514840) (lf 1368103) (lf 1368103)) (node (lf 12819325087) (lf 9150621006130030886998) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266164902) (lf 140752387571806) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 70926620958785)))) (node (node (node (node (lf 1204357) (lf 141303419248833) (lf 1204357) (lf 1204357)) (node (lf 57728186064937) (lf 9297933718055750565916) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115557171377) (lf 806234502379896840) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638257833) (lf 990873288056700948) (lf 15638257833) (lf 15638257833))) (node (node (lf 14161240211) (lf 3522871) (lf 14161240211) (lf 14161240211)) (node (lf 11142328842871013457958) (lf 7379508369780556333096) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14295916691) (lf 1071965574978715718) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946225) (lf 8707908152260916215888) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 32437673615379) (lf 3187075) (lf 32437673615379) (lf 32437673615379)) (node (lf 1515699) (lf 7896161321232462676012) (lf 1515699) (lf 1515699)) (node (lf 68725987057693) (lf 103364025614356) (lf 68725987057693) (lf 68725987057693)) (lf 2040053)) (node (node (lf 10625756967207516225564) (lf 6862999526919656341528) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723839311917) (lf 8486466149786613104704) (lf 68723839311917) (lf 68723839311917)) (node (lf 141302345490593) (lf 120958090969136) (lf 141302345490593) (lf 141302345490593)) (lf 9445872513899808129212))) (node (node (node (lf 1105927) (lf 3211529) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 8855337961075482624028) (lf 1400875) (lf 1400875)) (node (lf 1745029) (lf 11006828580) (lf 1745029) (lf 1745029)) (node (lf 16040943843) (lf 7674737335355692335136) (lf 16040943843) (lf 16040943843))) (node (node (lf 86321931657349) (lf 3342663) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737416622125) (lf 9298059825442386935848) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269653364884) (lf 87970057289736) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 111225898279995991730552880)) (node (node (lf 18143888236565) (lf 6862891440528599253016) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543157) (lf 8855247898978539700270) (lf 4362543157) (lf 4362543157)) (node (lf 1135028616763703452) (lf 114359544709146) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2023639)) (node (node (lf 123708011454617) (lf 7896107267041817853976) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557138605) (lf 9372081002112122585152) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772442787) (lf 13288276038) (lf 15772442787) (lf 15772442787)) (lf 141304358887615))) (node (node (node (lf 9740205143286557491204) (lf 3277083) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1053944579064430763) (lf 8264925058224903012382) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 57729796874311) (lf 2023512) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175177901) (lf 7674737337554715590692) (lf 16175177901) (lf 16175177901))) (node (node (lf 10671562903) (lf 3277151) (lf 10671562903) (lf 10671562903)) (node (lf 16174686383) (lf 8855473075661373751336) (lf 16174686383) (lf 16174686383)) (node (lf 53332287348809) (lf 8707583853505326350344) (lf 53332287348809) (lf 53332287348809)) (lf 132507057660081)) (node (node (lf 103914654638229) (lf 9150296712871999160344) (lf 103914654638229) (lf 103914654638229)) (node (lf 9150449853405299277976) (lf 9297996781644673400884) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699612319) (lf 122056528871456) (lf 140202699612319) (lf 140202699612319)) (lf 17114833147)) (node (node (lf 10773132750418941878306) (lf 9371909843336049639448) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 4362592287) (lf 9372081006510169096264) (lf 4362592287) (lf 4362592287)) (node (lf 108203214782563847118569510) (lf 15570108504) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 70927023808577))) (node (node (node (lf 11678236806) (lf 3244331) (lf 11678236806) (lf 11678236806)) (node (lf 130304007577771) (lf 6420241649148895789096) (lf 130304007577771) (lf 130304007577771)) (node (lf 15638012041) (lf 936847138716516372) (lf 15638012041) (lf 15638012041)) (node (lf 140203907735783) (lf 936857580050448454) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 48930482233353) (lf 3211631) (lf 48930482233353) (lf 48930482233353)) (node (lf 31339638464533) (lf 8264952087519248678956) (lf 31339638464533) (lf 31339638464533)) (node (lf 103971162662587912732344344) (lf 8707800026287440527368) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2056439)) (node (node (lf 122608365609119) (lf 7084324427007554584600) (lf 122608365609119) (lf 122608365609119)) (node (lf 9224227823600260169882) (lf 9372026952319524274228) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332689952801) (lf 140748495257636) (lf 53332689952801) (lf 53332689952801)) (lf 141304224768221)) (node (node (lf 11342766243) (lf 6641584557038233780252) (lf 11342766243) (lf 11342766243)) (node (lf 17114325151) (lf 9298194964217533874272) (lf 17114325151) (lf 17114325151)) (node (lf 62129454243913) (lf 130857722298476) (lf 62129454243913) (lf 62129454243913)) (lf 141304359002353)))) (node (node (node (node (lf 1335443) (lf 9482770506746634698944) (lf 1335443) (lf 1335443)) (node (lf 97318121824393) (lf 7379508363183486566428) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197695665) (lf 999897532694511624) (lf 141300197695665) (lf 141300197695665)) (node (lf 16712081641) (lf 7674566195271317061658) (lf 16712081641) (lf 16712081641))) (node (node (lf 46731190542357) (lf 3244349) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 7379562412976084877352) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 1112516665268830288) (lf 1744981) (lf 1744981)) (node (lf 70926084202577) (lf 9445795929609149972560) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1270046982634954770) (lf 3416479) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 2023609) (lf 8265105209906579554348) (lf 2023609) (lf 2023609)) (node (lf 139103322218715) (lf 120956211920916) (lf 139103322218715) (lf 139103322218715)) (lf 16980549845)) (node (node (lf 10805829789) (lf 8486313005409049673752) (lf 10805829789) (lf 10805829789)) (node (lf 68723570810909) (lf 9371909865326282195008) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564942032) (lf 130853695766576) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70927023824991))) (node (node (node (lf 1122439) (lf 3326217) (lf 1122439) (lf 1122439)) (node (lf 1342104577880981547) (lf 9150593952646429409308) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1468229559387750471) (lf 11811577904) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16846250155) (lf 8560226086891635212320) (lf 16846250155) (lf 16846250155))) (node (node (lf 117110136316053) (lf 3244369) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416605737) (lf 8855392010868080934952) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976631495) (lf 103363220307976) (lf 122609976631495) (lf 122609976631495)) (lf 132507192107185)) (node (node (lf 51129237069845) (lf 7895909108658213191704) (lf 51129237069845) (lf 51129237069845)) (node (lf 8120705081) (lf 8265006131814288850990) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 127553684439066) (lf 53332690001951) (lf 53332690001951)) (lf 113643749955258445950943288)) (node (node (lf 2885984291) (lf 9150485864056349065240) (lf 2885984291) (lf 2885984291)) (node (lf 139101174472877) (lf 8486466154184659615816) (lf 139101174472877) (lf 139101174472877)) (node (lf 1859749) (lf 129755660517446) (lf 1859749) (lf 1859749)) (lf 9445881521099734106334))) (node (node (node (lf 9740205152083657170948) (lf 3211553) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26941055131685) (lf 7896071241543333707806) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259986953) (lf 16577708126) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 1071946878650351652) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 3195235) (lf 14429642899) (lf 14429642899)) (node (lf 16174686377) (lf 9372026945722454507560) (lf 16174686377) (lf 16174686377)) (node (lf 48934106505241) (lf 8117306057544056471560) (lf 48934106505241) (lf 48934106505241)) (lf 9445818464107210014928)) (node (node (lf 846764701413228692) (lf 7084306412609045069848) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 94905178124558541550665770) (lf 7896071253637961613364) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1144037465621479582) (lf 140748226822176) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 17114816747)) (node (node (lf 10773132750418941878276) (lf 9298167903037351002136) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4228243487) (lf 8855446078252865290324) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777063) (lf 122060555403356) (lf 131407277777063) (lf 131407277777063)) (lf 70926889590897))) (node (node (node (lf 1450145) (lf 3440943) (lf 1450145) (lf 1450145)) (node (lf 103915728511141) (lf 7379472340983537303592) (lf 103915728511141) (lf 103915728511141)) (node (lf 761937) (lf 936836688792412192) (lf 761937) (lf 761937)) (node (lf 131407411994799) (lf 8781587036667273412678) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84122774184073) (lf 3342703) (lf 84122774184073) (lf 84122774184073)) (node (lf 93091568007182266614972436) (lf 8264979109117012951084) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832853203) (lf 1071931485487562760) (lf 14832853203) (lf 14832853203)) (lf 2056403)) (node (node (lf 14966579351) (lf 8264916047727113371672) (lf 14966579351) (lf 14966579351)) (node (lf 35738222026781) (lf 8855446063959214129210) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555800609) (lf 114360618450986) (lf 53332555800609) (lf 53332555800609)) (lf 141304224719085)) (node (node (lf 11745419427) (lf 7822176177757792567324) (lf 11745419427) (lf 11745419427)) (node (lf 70922862567473) (lf 9298276029010826690656) (lf 70922862567473) (lf 70922862567473)) (node (lf 57731273269289) (lf 6493974571253223391252) (lf 57731273269289) (lf 57731273269289)) (lf 141304358969569))))) (node (node (node (node (node (lf 155653) (lf 141304224751809) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 6641602571436743295004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268288241696) (lf 9372063014101892137072) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860044872) (lf 7674611227969055965204) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1812111379) (lf 3309873) (lf 1812111379) (lf 1812111379)) (node (lf 1062946280693907620) (lf 9150359772062875484200) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353737) (lf 936847139790258212) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374702) (lf 8707854109065387671632) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 828750302635278484) (lf 3539315) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 6936804533563976614036) (lf 7896071249239915102252) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967070875) (lf 9445777875628221857800) (lf 14967070875) (lf 14967070875)) (lf 9224480056518695862450)) (node (node (lf 35736342749213) (lf 9371720692151699734552) (lf 35736342749213) (lf 35736342749213)) (node (lf 33539064438813) (lf 9298059838636526469184) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332287299617) (lf 129753781469226) (lf 53332287299617) (lf 53332287299617)) (lf 139104664527069))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 128105521225897) (lf 7822284264148849655836) (lf 128105521225897) (lf 128105521225897)) (node (lf 9445602264933595545760) (lf 12013699092) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638012073) (lf 8560226083593100328986) (lf 15638012073) (lf 15638012073))) (node (node (lf 83418980840616371656237074) (lf 3522881) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12819226795) (lf 9150449844055423057960) (lf 12819226795) (lf 12819226795)) (node (lf 14832804051) (lf 1044956071842349148) (lf 14832804051) (lf 14832804051)) (node (lf 62129722695729) (lf 1153051255569743960) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 120409073901723) (lf 3408255) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564823) (lf 9150593961442522431532) (lf 1564823) (lf 1564823)) (node (lf 139103322218709) (lf 140747421515796) (lf 139103322218709) (lf 139103322218709)) (lf 991351)) (node (node (lf 10805813401) (lf 7379562404179991855128) (lf 10805813401) (lf 10805813401)) (node (lf 139101174472891) (lf 9371954901322555981888) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214430625952) (lf 120958896275516) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 115457138711704186634747998))) (node (node (node (lf 1368199) (lf 3293461) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 8855193846986918133790) (lf 129205167038635) (lf 129205167038635)) (node (lf 126458200129735) (lf 13289021510) (lf 126458200129735) (lf 126458200129735)) (node (lf 16175177963) (lf 8191345248612301635616) (lf 16175177963) (lf 16175177963))) (node (node (lf 7822230220957683957892) (lf 3227993) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11216124835161333678124) (lf 8855401018067335692328) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1108007568553951382) (lf 122054918258696) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141303419363505)) (node (node (lf 51131384569877) (lf 9371648634557661675544) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622837) (lf 8265096203806836424750) (lf 16711622837) (lf 16711622837)) (node (lf 1576329145255452702) (lf 93469226123296) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 9445854497302812360888)) (node (node (lf 15235113123) (lf 9150539907251877609496) (lf 15235113123) (lf 15235113123)) (node (lf 7084401006900703232156) (lf 8855473093253559795784) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 2007277) (lf 122059750096976) (lf 2007277) (lf 2007277)) (lf 2105473))) (node (node (node (lf 11342651529) (lf 3178789) (lf 11342651529) (lf 11342651529)) (node (lf 59927477723179) (lf 8855401012569777553438) (lf 59927477723179) (lf 59927477723179)) (node (lf 12101532530700077023240) (lf 15838666860) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1648386740367253606) (lf 8781587024572645507120) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 1253401) (lf 3309929) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 7379481350381815316524) (lf 483379) (lf 483379)) (node (lf 66526426865737) (lf 8117360100739585015816) (lf 66526426865737) (lf 66526426865737)) (lf 958547)) (node (node (lf 1302559) (lf 8486258962213521129496) (lf 1302559) (lf 1302559)) (node (lf 138001394393259) (lf 9298059832039456702516) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332690051153) (lf 114360215797796) (lf 53332690051153) (lf 53332690051153)) (lf 2072701)) (node (node (lf 12148088997) (lf 9298239960631389061144) (lf 12148088997) (lf 12148088997)) (node (lf 12953575583) (lf 8855446079352376918102) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266394310) (lf 127558247841886) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 70926889394241)))) (node (node (node (node (lf 286739) (lf 141303956250849) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 8264916049926136627228) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691421857) (lf 12013600776) (lf 106115691421857) (lf 106115691421857)) (node (lf 16175145191) (lf 8191291198819703324692) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161191059) (lf 3359031) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 8855220874082240544808) (lf 1433647) (lf 1433647)) (node (lf 131956429430984) (lf 936847140595564592) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856946281) (lf 8707863116264642429008) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269787) (lf 3424633) (lf 1269787) (lf 1269787)) (node (lf 9002857884217955877012) (lf 9298023798844391161900) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810525) (lf 90169885884436) (lf 1810525) (lf 1810525)) (lf 8389566517)) (node (node (lf 53330676293657) (lf 8264925054926368129048) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221977629) (lf 8855392024062220468288) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345490653) (lf 108863462883376) (lf 141302345490653) (lf 141302345490653)) (lf 9445872513900345131228))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 8560118005452542083208) (lf 8855301932278463594524) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1745097) (lf 16577200160) (lf 1745097) (lf 1745097)) (node (lf 15906726115) (lf 792721501253402656) (lf 15906726115) (lf 15906726115))) (node (node (lf 117108257235091) (lf 3227975) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 8486403086197690269736) (lf 16040583343) (lf 16040583343)) (node (lf 14832803989) (lf 1153052358504087662) (lf 14832803989) (lf 14832803989)) (node (lf 70926084153393) (lf 8781713149551467921500) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 981886983818403986) (lf 6346382606463792283672) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023575) (lf 9298239971626505338924) (lf 2023575) (lf 2023575)) (node (lf 1135030266232520916) (lf 96767358402586) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2040055)) (node (node (lf 123708011454621) (lf 8855301930079440338968) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399599773) (lf 9372026958916594040896) (lf 103916399599773) (lf 103916399599773)) (node (lf 1859747) (lf 130854501072956) (lf 1859747) (lf 1859747)) (lf 141304358985951))) (node (node (node (lf 1122313) (lf 3162395) (lf 1122313) (lf 1122313)) (node (lf 129205167022243) (lf 8264916051025648255006) (lf 129205167022243) (lf 129205167022243)) (node (lf 126458200121478) (lf 13959618640) (lf 126458200121478) (lf 126458200121478)) (node (lf 15906726061) (lf 8781415881189735350308) (lf 15906726061) (lf 15906726061))) (node (node (lf 5838725143) (lf 3162463) (lf 5838725143) (lf 5838725143)) (node (lf 11879702697) (lf 9150593959243499175976) (lf 11879702697) (lf 11879702697)) (node (lf 48934106603593) (lf 140746616209416) (lf 48934106603593) (lf 48934106603593)) (lf 132507057856689)) (node (node (lf 103914386186389) (lf 7895918115857467949080) (lf 103914386186389) (lf 103914386186389)) (node (lf 12416524441) (lf 9298167915131978907694) (lf 12416524441) (lf 12416524441)) (node (lf 123710025162911) (lf 114359947362336) (lf 123710025162911) (lf 123710025162911)) (lf 2056315)) (node (node (lf 29140078338083) (lf 8855401009271242670104) (lf 29140078338083) (lf 29140078338083)) (node (lf 9298010295745849426076) (lf 9372026963314640552008) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1892455) (lf 140751448047696) (lf 1892455) (lf 1892455)) (lf 70927023841345))) (node (node (node (lf 1302663) (lf 3309861) (lf 1302663) (lf 1302663)) (node (lf 59927477723173) (lf 9150666011339979096094) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035271) (lf 17181335680) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507192090855) (lf 8781641067768174051376) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 48930482233365) (lf 3309933) (lf 48930482233365) (lf 48930482233365)) (node (lf 1466515) (lf 9150368781461153497132) (lf 1466515) (lf 1466515)) (node (lf 53332287234073) (lf 936823495189987336) (lf 53332287234073) (lf 53332287234073)) (lf 2007267)) (node (node (lf 10805829783) (lf 9371702677753190219800) (lf 10805829783) (lf 10805829783)) (node (lf 9224227824150620029098) (lf 8855473082258443518004) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 70925010329689) (lf 127554355527716) (lf 70925010329689) (lf 70925010329689)) (lf 114852675792889672658288700)) (node (node (lf 3154452519) (lf 8855148809891132719132) (lf 3154452519) (lf 3154452519)) (node (lf 17114325179) (lf 9150666042126304673878) (lf 17114325179) (lf 17114325179)) (node (lf 9076870067985174806694) (lf 129757942218856) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 70926084087873)))) (node (node (node (node (lf 1335429) (lf 9482770506747171700960) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 8855220867485170778140) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115557105825) (lf 891811141637423112) (lf 106115557105825) (lf 106115557105825)) (node (lf 136905372803303) (lf 1044916484390453268) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7748434236364146507923) (lf 3359035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11142328850567662002214) (lf 8855247895680004816936) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14698602707) (lf 999913478498795600) (lf 14698602707) (lf 14698602707)) (node (lf 70926084202601) (lf 8781695128555888640080) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10404224882845128286226) (lf 3219847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1564857) (lf 8265096202707324796972) (lf 1564857) (lf 1564857)) (node (lf 68725718556701) (lf 108861583835156) (lf 68725718556701) (lf 68725718556701)) (lf 16712114389)) (node (node (lf 10625756967207516225560) (lf 7084360455804573614104) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723839311901) (lf 8855401031261475225664) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345474257) (lf 122057602613296) (lf 141302345474257) (lf 141302345474257)) (lf 9335178535360133824700))) (node (node (node (lf 1543577607) (lf 3227913) (lf 1543577607) (lf 1543577607)) (node (lf 32438747504683) (lf 9150485866255372320796) (lf 32438747504683) (lf 32438747504683)) (node (lf 14228717700) (lf 16577232932) (lf 14228717700) (lf 14228717700)) (node (lf 16846282987) (lf 936836689329520672) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516339658901) (lf 3490121) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622121) (lf 7896161319033439420456) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 90169080578056) (lf 1761367) (lf 1761367)) (lf 132507192107241)) (node (node (lf 33537319477275) (lf 7084252369413516525592) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825639449) (lf 8855274920576303972398) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232471708) (lf 10335485978) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 2039929)) (node (node (lf 15101075617) (lf 8265042148516679974936) (lf 15101075617) (lf 15101075617)) (node (lf 106115557138589) (lf 8265096218100487585864) (lf 106115557138589) (lf 106115557138589)) (node (lf 15906709731) (lf 120959567364166) (lf 15906709731) (lf 15906709731)) (lf 141304358756543))) (node (node (node (lf 9740205152082650513412) (lf 3293467) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1053944578930204834) (lf 8486285987109820284958) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535120453641) (lf 14765416540) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104396091565) (lf 8191291207615796346916) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268893319) (lf 3318163) (lf 10268893319) (lf 10268893319)) (node (lf 12953460909) (lf 9150620980841263448104) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769431) (lf 9445453616455050592264) (lf 66526963769431) (lf 66526963769431)) (lf 141303419314385)) (node (node (lf 121506840682645) (lf 6346436649659320827928) (lf 121506840682645) (lf 121506840682645)) (node (lf 1531963) (lf 9371783757939645825076) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 127554087092256) (lf 140202699579551) (lf 140202699579551)) (lf 16980599019)) (node (node (lf 10773096719422698307588) (lf 8486511163792654336024) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8523358271) (lf 8265105231896812109908) (lf 8523358271) (lf 8523358271)) (node (lf 131407277777123) (lf 15838576728) (lf 131407277777123) (lf 131407277777123)) (lf 70927023743073))) (node (node (node (lf 1319049) (lf 3309867) (lf 1319049) (lf 1319049)) (node (lf 103915460059301) (lf 6641602578033813061672) (lf 103915460059301) (lf 103915460059301)) (node (lf 1044949476249747592) (lf 1112503467102568468) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507192058031) (lf 8191291226307494019142) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48932092846089) (lf 3244399) (lf 48932092846089) (lf 48932092846089)) (node (lf 33538661720085) (lf 8855247897879028072492) (lf 33538661720085) (lf 33538661720085)) (node (lf 103972048137830297584074776) (lf 999873890375893000) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2023635)) (node (node (lf 10671579287) (lf 7379472332187444281368) (lf 10671579287) (lf 10671579287)) (node (lf 1548349) (lf 7896071256936496496698) (lf 1548349) (lf 1548349)) (node (lf 70925010329633) (lf 96768432144426) (lf 70925010329633) (lf 70925010329633)) (lf 139105067180253)) (node (node (lf 11745435815) (lf 6862945485923151052828) (lf 11745435815) (lf 11745435815)) (node (lf 1581121) (lf 9150666047623862812768) (lf 1581121) (lf 1581121)) (node (lf 62129454243881) (lf 140753327095916) (lf 62129454243881) (lf 62129454243881)) (lf 141304359002337)))) (node (node (node (node (lf 89070240841860) (lf 9482770504547611443392) (lf 89070240841860) (lf 89070240841860)) (node (lf 128104984289447) (lf 9297969746852769595420) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197695649) (lf 1044933528968298504) (lf 141300197695649) (lf 141300197695649)) (node (lf 16175145161) (lf 7674584209669826576410) (lf 16175145161) (lf 16175145161))) (node (node (lf 46732801155093) (lf 3326269) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 7822284270745919422504) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369429) (lf 1062963873282097232) (lf 48933972369429) (lf 48933972369429)) (node (lf 70926084202545) (lf 9445804936808404729936) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 87421711769747) (lf 3441021) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564851) (lf 8855401020266358947884) (lf 1564851) (lf 1564851)) (node (lf 123709890977949) (lf 122055723565076) (lf 123709890977949) (lf 123709890977949)) (lf 16980549813)) (node (node (lf 10805829785) (lf 8855247886883911794712) (lf 10805829785) (lf 10805829785)) (node (lf 68723570745373) (lf 8486511185782886891584) (lf 68723570745373) (lf 68723570745373)) (node (lf 1013431976714698912) (lf 140749300564016) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 70927023726687))) (node (node (node (lf 10134560903) (lf 3178773) (lf 10134560903) (lf 10134560903)) (node (lf 1342104577746755618) (lf 8855473069064303984668) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1468220762355195910) (lf 12013928496) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 9224444023324234498218) (lf 8781587015776552484896) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 6641530511650192507012) (lf 3260753) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446957) (lf 9150539916047970631720) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631447) (lf 108860778528776) (lf 122609976631447) (lf 122609976631447)) (lf 141303419363561)) (node (node (lf 51131384569883) (lf 8264843990133075312664) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639513) (lf 7896107279136445759534) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701855) (lf 129752707727386) (lf 69825498701855) (lf 69825498701855)) (lf 113643749955258445950812216)) (node (node (lf 11208532131) (lf 9298059816646293913624) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472861) (lf 8855401035659521736776) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443613417) (lf 130855172161606) (lf 16443613417) (lf 16443613417)) (lf 9445881521099734106302))) (node (node (node (lf 13490004103) (lf 3244321) (lf 13490004103) (lf 13490004103)) (node (lf 33538393350187) (lf 9298059819944828796958) (lf 33538393350187) (lf 33538393350187)) (node (lf 57730333810761) (lf 15570722920) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826572574823) (lf 8781641061171104284708) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671546503) (lf 3457383) (lf 10671546503) (lf 10671546503)) (node (lf 16174817457) (lf 9298275998224501112872) (lf 16174817457) (lf 16174817457)) (node (lf 66526426882073) (lf 9445471630853560107016) (lf 66526426882073) (lf 66526426882073)) (lf 9445818464107210014896)) (node (node (lf 990879889489084564) (lf 7379454317788934766616) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 94905178124558541550665754) (lf 8855301945472603127860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144037465621446814) (lf 93469494558756) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 17114816731)) (node (node (lf 11342749859) (lf 9371954879332323426328) (lf 11342749859) (lf 11342749859)) (node (lf 8523341871) (lf 9150593983432754987092) (lf 8523341871) (lf 8523341871)) (node (lf 128108608413863) (lf 127558113624156) (lf 128108608413863) (lf 128108608413863)) (lf 70926889590881))) (node (node (node (lf 1712289) (lf 3178801) (lf 1712289) (lf 1712289)) (node (lf 130304007577765) (lf 7895981175048344272936) (lf 130304007577765) (lf 130304007577765)) (node (lf 893009) (lf 936847139521822752) (lf 893009) (lf 893009)) (node (lf 140203773485231) (lf 8560280150977884684358) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 101715631349909) (lf 3375473) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916265447589) (lf 8855274919476792344620) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846135515) (lf 8560280116893024223240) (lf 16846135515) (lf 16846135515)) (lf 2056371)) (node (node (lf 14966841503) (lf 8486276976612030644248) (lf 14966841503) (lf 14966841503)) (node (lf 68723839311931) (lf 7896107289032050409536) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010313297) (lf 11409227818) (lf 70925010313297) (lf 70925010313297)) (lf 141304224719069)) (node (node (lf 15503515811) (lf 8264898035527627112476) (lf 15503515811) (lf 15503515811)) (node (lf 70922862567457) (lf 9372063005305799114848) (lf 70922862567457) (lf 70922862567457)) (node (lf 66528037642313) (lf 7674566191972782178324) (lf 66528037642313) (lf 66528037642313)) (lf 141304358904033))))) (node (node (node (node (node (lf 286725) (lf 141304224686305) (lf 286725) (lf 286725)) (node (lf 1384489) (lf 6862963500321660567580) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268019740704) (lf 9372081028500401651824) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13282160193960348811304) (lf 792714904183635988) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1812127763) (lf 3375413) (lf 1812127763) (lf 1812127763)) (node (lf 1062952877965025450) (lf 9371720700947792756776) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 15101206729) (lf 846775147645337642) (lf 15101206729) (lf 15101206729)) (node (lf 1144046262788341934) (lf 8781641085360360095824) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 828746454143238280) (lf 3252619) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9002857885867424759972) (lf 8265006130714777223212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569883) (lf 9445804897225986129928) (lf 14698569883) (lf 14698569883)) (lf 8389599349)) (node (node (lf 35736342749209) (lf 6641611576436974796824) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860077) (lf 7896161332227578953792) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010280481) (lf 130853293113386) (lf 70925010280481) (lf 70925010280481)) (lf 139104664527037))) (node (node (node (lf 10000343173) (lf 3227907) (lf 10000343173) (lf 10000343173)) (node (lf 6789194545579406164104) (lf 7896071240443822080028) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602264933595480224) (lf 12013748250) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136905372803273) (lf 7674584212968361459744) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 83418980840616371454885892) (lf 3547567) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131404458746027) (lf 9371810772940340330536) (lf 131404458746027) (lf 131404458746027)) (node (lf 121510330785941) (lf 1071984262045827123) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926084186193) (lf 9445732885811436437596) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 837756402579759250) (lf 3473791) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023615) (lf 9298167914032467279916) (lf 2023615) (lf 2023615)) (node (lf 123709890928797) (lf 87971265249306) (lf 123709890928797) (lf 123709890928797)) (lf 1040503)) (node (node (lf 106113677893785) (lf 7822284261949826400280) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399665325) (lf 8855473088855513284672) (lf 103916399665325) (lf 103916399665325)) (node (lf 194620404031522) (lf 122058407919676) (lf 194620404031522) (lf 194620404031522)) (lf 115457138711704186634747966))) (node (node (node (lf 1630343) (lf 3326229) (lf 1630343) (lf 1630343)) (node (lf 102816082649251) (lf 9371702681051725103134) (lf 102816082649251) (lf 102816082649251)) (node (lf 117661167575174) (lf 16577511494) (lf 117661167575174) (lf 117661167575174)) (node (lf 139104396091627) (lf 8781641058972081029152) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822230220957885309060) (lf 3277145) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11216124835161333678120) (lf 9150548923247225389096) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1108003719927611542) (lf 127552476479496) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 132507191877809)) (node (node (lf 88521223397525) (lf 6346391613663047041048) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526441) (lf 8265105211006091182126) (lf 12953526441) (lf 12953526441)) (node (lf 123710025195735) (lf 96767761055776) (lf 123710025195735) (lf 123710025195735)) (lf 1153058410315284664)) (node (node (lf 8338730055520019054755) (lf 9298113859841822457880) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9298023808194401697964) (lf 9150620998433449492552) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1941669) (lf 127557308317776) (lf 1941669) (lf 1941669)) (lf 70927023841401))) (node (node (node (lf 13490135177) (lf 3195173) (lf 13490135177) (lf 13490135177)) (node (lf 33538393350181) (lf 9150548917749667250206) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027399367) (lf 16577822828) (lf 14027399367) (lf 14027399367)) (node (lf 1648379043718676526) (lf 1044931877553242160) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 18143619768341) (lf 3342697) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482931) (lf 8264925065921484406828) (lf 1482931) (lf 1482931)) (node (lf 48933972287513) (lf 7674737322161552801800) (lf 48933972287513) (lf 48933972287513)) (lf 111830139851395718072385586)) (node (node (lf 52229017165851) (lf 8855193843688383250456) (lf 52229017165851) (lf 52229017165851)) (node (lf 138001394393243) (lf 8855392017465150701620) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010329693) (lf 11006574628) (lf 70925010329693) (lf 70925010329693)) (lf 70926889492573)) (node (node (lf 12148056197) (lf 9372026936926361485336) (lf 12148056197) (lf 12148056197)) (node (lf 17114341567) (lf 9150593984532266614870) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266394278) (lf 129757271130206) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 70926621089889)))) (node (node (node (node (lf 1161947396767268868) (lf 141303956250817) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 57727649128485) (lf 8855211860285916020764) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197744829) (lf 16577003528) (lf 141300197744829) (lf 141300197744829)) (node (lf 16712016103) (lf 8560226080294565445652) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403111059) (lf 3424567) (lf 10403111059) (lf 10403111059)) (node (lf 61026184060971) (lf 6862999535715749363752) (lf 61026184060971) (lf 61026184060971)) (node (lf 14430150867) (lf 936857586157355078) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202605) (lf 8781650092559614853200) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 32437673631771) (lf 3449251) (lf 32437673631771) (lf 32437673631771)) (node (lf 466983) (lf 8855337969871575646252) (lf 466983) (lf 466983)) (node (lf 68725987057749) (lf 93468420816916) (lf 68725987057749) (lf 68725987057749)) (lf 7852433461)) (node (node (lf 10625612834976808796184) (lf 8855220865286147522584) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311925) (lf 9150539929242110165056) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025212065) (lf 114361021104176) (lf 123710025212065) (lf 123710025212065)) (lf 9445872513900345131196))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034123400) (lf 9150449837458353291292) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14295834757) (lf 11006271524) (lf 14295834757) (lf 14295834757)) (node (lf 16846266603) (lf 8781442900588476366880) (lf 16846266603) (lf 16846266603))) (node (node (lf 117108525670547) (lf 3260743) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 8855337967672552390696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134705007206549) (lf 81372987424776) (lf 134705007206549) (lf 134705007206549)) (lf 62129454063665)) (node (node (lf 981886983952621714) (lf 6420169582758764707864) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9076653869361316282518) (lf 7084360467899201519662) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1008927827197329564) (lf 103364428267546) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2089207)) (node (node (lf 12953329817) (lf 9298023787849274884120) (lf 12953329817) (lf 12953329817)) (node (lf 139100906021037) (lf 9298276011418640646208) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772475619) (lf 140750105870396) (lf 15772475619) (lf 15772475619)) (lf 141304358985919))) (node (node (node (lf 22541666164743) (lf 3195163) (lf 22541666164743) (lf 22541666164743)) (node (lf 837765199746654370) (lf 9371720695450234617886) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1646665) (lf 16577593424) (lf 1646665) (lf 1646665)) (node (lf 139104127639725) (lf 7674638258362913259556) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84023517438318590189256710) (lf 3211615) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953460911) (lf 9298167911833444024360) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882133) (lf 7674512142180183867400) (lf 66526426882133) (lf 66526426882133)) (lf 141303419347153)) (node (node (lf 121506572230805) (lf 8264852997332330070040) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711622825) (lf 9298239972726016966702) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862815) (lf 10738139168) (lf 140202833862815) (lf 140202833862815)) (lf 8523849851)) (node (node (lf 29140078370853) (lf 9150548914451132366872) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808193998979228) (lf 9298276015816687157320) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 61029942616135) (lf 14764703832) (lf 61029942616135) (lf 61029942616135)) (lf 70927023808625))) (node (node (node (lf 1433735) (lf 3162411) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 9298239963929923944478) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147913) (lf 17181892736) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203907735787) (lf 8781695110963702595632) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 48929945329673) (lf 3342701) (lf 48929945329673) (lf 48929945329673)) (node (lf 1482805) (lf 6862999537914772619308) (lf 1482805) (lf 1482805)) (node (lf 66526963769369) (lf 8117504215927661133832) (lf 66526963769369) (lf 66526963769369)) (lf 2007251)) (node (node (lf 12819112095) (lf 6420241640352802766872) (lf 12819112095) (lf 12819112095)) (node (lf 9224227824150620029082) (lf 9150666023434607001652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690018337) (lf 129753378816036) (lf 53332690018337) (lf 53332690018337)) (lf 114852675792886373586534460)) (node (node (lf 6912548903) (lf 6346436651858344083484) (lf 6912548903) (lf 6912548903)) (node (lf 12819226783) (lf 9298239994716249522262) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 130857453863016) (lf 1908841) (lf 1908841)) (lf 116061638501487749844697152)))) (node (node (node (node (lf 1204359) (lf 9482770506747171700928) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 6862999529118679597084) (lf 57728185999369) (lf 57728185999369)) (node (lf 141300197728433) (lf 936847137911209992) (lf 141300197728433) (lf 141300197728433)) (node (lf 132506789404841) (lf 1062930883168370708) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1220629) (lf 3178813) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 9297969753449839362088) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 1112511167710609488) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 9445777915210640457808) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1270031589472165906) (lf 3375485) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1515687) (lf 8855392013067104190508) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441811996) (lf 114359142055956) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16712114357)) (node (node (lf 10625756967207516209176) (lf 7379508360984463310872) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 33538661785629) (lf 9150548936441364922432) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890896033) (lf 127555160834096) (lf 123709890896033) (lf 123709890896033)) (lf 9445872510601273245884))) (node (node (node (lf 2617319431) (lf 3260681) (lf 2617319431) (lf 2617319431)) (node (lf 10994520702001000833058) (lf 8486511165991677591580) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1630279) (lf 12013879338) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 8117504229121800667168) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525703317) (lf 3178833) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695688745) (lf 8265096200508301541416) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232775721031) (lf 93467615510536) (lf 52232775721031) (lf 52232775721031)) (lf 141303419363565)) (node (node (lf 51129505521691) (lf 7379400274593406222360) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639541) (lf 7379562416274619760686) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 120956614574106) (lf 1826911) (lf 1826911)) (lf 66528306077785)) (node (node (lf 8265006124671624773784) (lf 8486403077401597247512) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472885) (lf 8855392028460266979400) (lf 139101174472885) (lf 139101174472885)) (node (lf 1908963) (lf 122059079008326) (lf 1908963) (lf 1908963)) (lf 140204578824415))) (node (node (node (lf 79791760605869319544422404) (lf 3326235) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1053944579064422562) (lf 8855247890182446678046) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 57730333745223) (lf 16577691740) (lf 57730333745223) (lf 57730333745223)) (node (lf 16980484269) (lf 8707800041680603316260) (lf 16980484269) (lf 16980484269))) (node (node (lf 14429659287) (lf 3342687) (lf 14429659287) (lf 14429659287)) (node (lf 16174686381) (lf 9150666016837537234984) (lf 16174686381) (lf 16174686381)) (node (lf 53332287348761) (lf 7674584199774221926408) (lf 53332287348761) (lf 53332287348761)) (lf 141303419314353)) (node (node (lf 121508719763613) (lf 6420223625954293252120) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064422427) (lf 7379562419573154644020) (lf 33539064422427) (lf 33539064422427)) (node (lf 1144037465621479638) (lf 129753110380576) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 16980599003)) (node (node (lf 10773132748219717271556) (lf 8855446045267516456984) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4228341791) (lf 8855401042256591503444) (lf 4228341791) (lf 4228341791)) (node (lf 128108608643271) (lf 15972810840) (lf 128108608643271) (lf 128108608643271)) (lf 70927023743041))) (node (node (node (lf 1450121) (lf 3326251) (lf 1450121) (lf 1450121)) (node (lf 130303739125925) (lf 6862963506918730334248) (lf 130303739125925) (lf 130303739125925)) (node (lf 1925339) (lf 98416223518740) (lf 1925339) (lf 1925339)) (node (lf 140203907735727) (lf 8560226107782356140102) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84628054252200188107210772) (lf 3285391) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 93091568025198314593337380) (lf 9297969755648862617644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103972048137830297449857048) (lf 1044909887320686600) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 2023603)) (node (node (lf 12819095707) (lf 7822194189957278826520) (lf 12819095707) (lf 12819095707)) (node (lf 35738222026805) (lf 8855301948771138011194) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555800657) (lf 103365502009386) (lf 53332555800657) (lf 53332555800657)) (lf 139105067180221)) (node (node (lf 11342766215) (lf 7084306414808068325404) (lf 11342766215) (lf 11342766215)) (node (lf 35738356162593) (lf 9298240000213807661152) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500755017) (lf 140753461313646) (lf 66527500755017) (lf 66527500755017)) (lf 141304359002305)))) (node (node (node (node (lf 1089541) (lf 9482761497348356702400) (lf 1089541) (lf 1089541)) (node (lf 101716705222821) (lf 7084387479601361141788) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197630113) (lf 1112516660436992008) (lf 141300197630113) (lf 141300197630113)) (node (lf 16175145129) (lf 7674737332057157451802) (lf 16175145129) (lf 16175145129))) (node (node (lf 46732801187861) (lf 3350935) (lf 46732801187861) (lf 46732801187861)) (node (lf 131404458762415) (lf 7896071247040891846696) (lf 131404458762415) (lf 131404458762415)) (node (lf 51133264076821) (lf 1112519963803762768) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129856716849) (lf 1062970465587003480) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 102815008792731) (lf 3539325) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466535) (lf 9150548925446248644652) (lf 1466535) (lf 1466535)) (node (lf 139103053766869) (lf 127553281785876) (lf 139103053766869) (lf 139103053766869)) (lf 2007253)) (node (node (lf 106113677910169) (lf 9297969744653746339864) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714830349899919622172) (lf 8855446067257749012544) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1153045214564941984) (lf 108864268189756) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023595583))) (node (node (node (lf 11208302727) (lf 3195157) (lf 11208302727) (lf 11208302727)) (node (lf 96218878664867) (lf 9150666010240467468316) (lf 96218878664867) (lf 96218878664867)) (node (lf 1468229558448218118) (lf 11812134960) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1941613) (lf 9445669802431304302624) (lf 1941613) (lf 1941613))) (node (node (lf 7822122132367603810436) (lf 3293521) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446953) (lf 9298113868637915480104) (lf 62126769446953) (lf 62126769446953)) (node (lf 118211661586583) (lf 114358336749576) (lf 118211661586583) (lf 118211661586583)) (lf 132507192074449)) (node (node (lf 33537319477269) (lf 8855139800492854706200) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953526453) (lf 8265042160611307880494) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 130852219371546) (lf 69825364418591) (lf 69825364418591)) (lf 141303956283625)) (node (node (lf 11476967587) (lf 7896161310237346398232) (lf 11476967587) (lf 11476967587)) (node (lf 103915996946589) (lf 9150548940839411433544) (lf 103915996946589) (lf 103915996946589)) (node (lf 1941737) (lf 140750776959046) (lf 1941737) (lf 1941737)) (lf 9445881521099733975230))) (node (node (node (lf 10268778629) (lf 3277089) (lf 10268778629) (lf 10268778629)) (node (lf 59926672416811) (lf 7896161313535881281566) (lf 59926672416811) (lf 59926672416811)) (node (lf 48933703852041) (lf 16577790056) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856897071) (lf 936845485422542896) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14429708439) (lf 3178857) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827497320616) (lf 9372062974519473537064) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332287332425) (lf 9445498652451324379144) (lf 53332287332425) (lf 53332287332425)) (lf 8892402629997261095088)) (node (node (lf 990895282853224602) (lf 7822176175558769311768) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 105016045559979) (lf 9298023803242437673012) (lf 105016045559979) (lf 105016045559979)) (node (lf 1144036915530088606) (lf 96768029491236) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 17114816699)) (node (node (lf 11611185315) (lf 8855473066865280729112) (lf 11611185315) (lf 11611185315)) (node (lf 8523341855) (lf 8855473099850629562452) (lf 8523341855) (lf 8523341855)) (node (lf 131407143526599) (lf 129757136912476) (lf 131407143526599) (lf 131407143526599)) (lf 70926889590849))) (node (node (node (lf 1712305) (lf 3211569) (lf 1712305) (lf 1712305)) (node (lf 130304812916909) (lf 8264916056523206393896) (lf 130304812916909) (lf 130304812916909)) (node (lf 893021) (lf 936836691409895456) (lf 893021) (lf 893021)) (node (lf 140203773452463) (lf 999913472794493008) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715094446217) (lf 3457393) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916265447573) (lf 9297996777246626889772) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832853147) (lf 8781641045777941495816) (lf 14832853147) (lf 14832853147)) (lf 1859795)) (node (node (lf 8191210140627843104918) (lf 8855211858086892765208) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064504365) (lf 8265042170506912530496) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555735073) (lf 120957688315946) (lf 53332555735073) (lf 53332555735073)) (lf 141304224653533)) (node (node (lf 11745419399) (lf 8855193845887406506012) (lf 11745419399) (lf 11745419399)) (node (lf 35737953509409) (lf 9372081019704308629600) (lf 35737953509409) (lf 35737953509409)) (node (lf 66528037642281) (lf 8707583860102396117012) (lf 66528037642281) (lf 66528037642281)) (lf 141304358904001))))) (node (node (node (node (node (lf 155655) (lf 141304224686273) (lf 155655) (lf 155655)) (node (lf 26940786663461) (lf 7084324429206577840156) (lf 26940786663461) (lf 26940786663461)) (node (lf 96718788228420168508112928) (lf 9372081032898448162936) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 108807751488355205487591464) (lf 7674737328758622568468) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10134659219) (lf 3391797) (lf 10134659219) (lf 10134659219)) (node (lf 1062952877763674276) (lf 7379481348182792060968) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16174948553) (lf 936847140192911402) (lf 16174948553) (lf 16174948553)) (node (lf 1144045712696983726) (lf 9445723872015111913552) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 828750302635278472) (lf 3375481) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9002857885867424759956) (lf 8855301941074556616748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846119067) (lf 84672327663636) (lf 16846119067) (lf 16846119067)) (lf 8121131061)) (node (node (lf 53330676293663) (lf 7822203197156533583896) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860061) (lf 8265096213702441074752) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010214945) (lf 140748897910826) (lf 70925010214945) (lf 70925010214945)) (lf 139104664395965))) (node (node (node (lf 11074084997) (lf 3293443) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034123428) (lf 8265006121918684200988) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9445602264933327044768) (lf 16577151002) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9150666052579047833768) (lf 7674611234566125731872) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 83418980840616371656237060) (lf 3162439) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16040452267) (lf 7896107275837910876200) (lf 16040452267) (lf 16040452267)) (node (lf 14295916693) (lf 1071984266676387944) (lf 14295916693) (lf 14295916693)) (node (lf 70926084186161) (lf 8707908158857985982556) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 981871590655615122) (lf 3342721) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1368215) (lf 9371954890327439704108) (lf 1368215) (lf 1368215)) (node (lf 139103322218653) (lf 90170288537626) (lf 139103322218653) (lf 139103322218653)) (lf 974951)) (node (node (lf 12953329821) (lf 7896071238244798824472) (lf 12953329821) (lf 12953329821)) (node (lf 103916399665309) (lf 9150666030031676768320) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892579) (lf 127555966140476) (lf 1892579) (lf 1892579)) (lf 115457138711704186634616894))) (node (node (node (lf 13355901063) (lf 3326231) (lf 13355901063) (lf 13355901063)) (node (lf 129204361715875) (lf 7379472335485979164702) (lf 129204361715875) (lf 129204361715875)) (node (lf 126457260597382) (lf 13959299123) (lf 126457260597382) (lf 126457260597382)) (node (lf 132507057873069) (lf 9445723845626832846880) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1237015) (lf 3195229) (lf 1237015) (lf 1237015)) (node (lf 11216124835161333661736) (lf 8486511172588747358248) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1108007568553853078) (lf 129751499767816) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141303419347177)) (node (node (lf 103914654638235) (lf 7379409281792660979736) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526425) (lf 8855446057362144362542) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862875) (lf 103364830920736) (lf 140202833862875) (lf 140202833862875)) (lf 1121531563521933496)) (node (node (lf 1351717) (lf 9371900836136794882072) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697948) (lf 9150666034429723279432) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 2007205) (lf 129756331606096) (lf 2007205) (lf 2007205)) (lf 70927023841393))) (node (node (node (lf 13490266249) (lf 3227941) (lf 13490266249) (lf 13490266249)) (node (lf 59926672416805) (lf 8855446048566051340318) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638012103) (lf 15973376110) (lf 15638012103) (lf 15638012103)) (node (lf 1648386740367253550) (lf 8560280138883256778800) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 48929945346057) (lf 3178861) (lf 48929945346057) (lf 48929945346057)) (node (lf 1532083) (lf 8486285994806401679404) (lf 1532083) (lf 1532083)) (node (lf 66526426865689) (lf 891787498916200456) (lf 66526426865689) (lf 66526426865689)) (lf 2023669)) (node (node (lf 52231030448159) (lf 9150341748868272947224) (lf 52231030448159) (lf 52231030448159)) (node (lf 138001260044443) (lf 8855401024664405458996) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332690051105) (lf 120957285662756) (lf 53332690051105) (lf 53332690051105)) (lf 70926889492541)) (node (node (lf 6641602578041397330052) (lf 9298275989428408090648) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325103) (lf 8855473100950141190230) (lf 12819325103) (lf 12819325103)) (node (lf 9076843046387410583718) (lf 130856782774366) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 70926621089857)))) (node (node (node (node (lf 1106053) (lf 141303956119745) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 9150359765465805717532) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744817) (lf 806229004821676040) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638257865) (lf 8781587009179482718228) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161207443) (lf 3473719) (lf 14161207443) (lf 14161207443)) (node (lf 11142112670088899674150) (lf 7084360464600666636328) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 14698586323) (lf 1112503470458011718) (lf 14698586323) (lf 14698586323)) (node (lf 62129856946257) (lf 9445732879214366670928) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 32437539397651) (lf 3506553) (lf 32437539397651) (lf 32437539397651)) (node (lf 93696104730989123072213014) (lf 9298059827641410191404) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332555767837) (lf 96766955749396) (lf 53332555767837) (lf 53332555767837)) (lf 16980582645)) (node (node (lf 10625756950164884652056) (lf 9150368770466037219352) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221912093) (lf 8265105220901695832128) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345490641) (lf 11811881008) (lf 141302345490641) (lf 141302345490641)) (lf 9445872513900345000124))) (node (node (node (lf 1351813) (lf 3178761) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034107016) (lf 7822320292945868685340) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1646725) (lf 12013830180) (lf 1646725) (lf 1646725)) (node (lf 15906726059) (lf 8781496943784004911136) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283283) (lf 3293511) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 9150485872852442087464) (lf 1450033) (lf 1450033)) (node (lf 16443416725) (lf 84671522357256) (lf 16443416725) (lf 16443416725)) (lf 70926083956785)) (node (node (lf 1286173) (lf 6641530511643681980440) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 7379508373079091216430) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520860) (lf 108861986488346) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2023655)) (node (node (lf 15100813465) (lf 7822320290746845429784) (lf 15100813465) (lf 15100813465)) (node (lf 139100906021021) (lf 9372062987713613070400) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504007331) (lf 114362497499206) (lf 15504007331) (lf 15504007331)) (lf 141304358887647))) (node (node (node (lf 9740061028098481635332) (lf 3244315) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1053937981860438178) (lf 7379481342685233922078) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 48933703852103) (lf 1466456) (lf 48933703852103) (lf 48933703852103)) (node (lf 16980517101) (lf 8117360116132747804708) (lf 16980517101) (lf 16980517101))) (node (node (lf 10268893331) (lf 3244383) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607919) (lf 9371954888128416448552) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106603545) (lf 8707529810309797806088) (lf 48934106603545) (lf 48934106603545)) (lf 141303419347121)) (node (node (lf 121508719730843) (lf 8855148807692109463576) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622809) (lf 7084387492795500675124) (lf 16711622809) (lf 16711622809)) (node (lf 122610245099679) (lf 120957017227296) (lf 122610245099679) (lf 122610245099679)) (lf 8523833403)) (node (node (lf 88253503491431971867082756) (lf 9298122867041077215256) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592303) (lf 9372062992111659581512) (lf 4362592303) (lf 4362592303)) (node (lf 57731273252903) (lf 14898937944) (lf 57731273252903) (lf 57731273252903)) (lf 70927023808609))) (node (node (node (lf 1433759) (lf 3195179) (lf 1433759) (lf 1433759)) (node (lf 103915728511147) (lf 9372026940224896368670) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638077641) (lf 806237801720135700) (lf 15638077641) (lf 15638077641)) (node (lf 132507192090799) (lf 8781641074365243818044) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 31338296188937) (lf 3162479) (lf 31338296188937) (lf 31338296188937)) (node (lf 33538930286613) (lf 7084360466799689891884) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426767385) (lf 8560226073697495678984) (lf 66526426767385) (lf 66526426767385)) (lf 2007219)) (node (node (lf 14966595743) (lf 6641602569237720039448) (lf 14966595743) (lf 14966595743)) (node (lf 9224218816401005428890) (lf 9298239976024551850036) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 70925010329681) (lf 130852890460196) (lf 70925010329681) (lf 70925010329681)) (lf 141304224768237)) (node (node (lf 6912598055) (lf 6420223628153316507676) (lf 6912598055) (lf 6912598055)) (node (lf 17114325167) (lf 8855473106447699329120) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642343) (lf 140753058660456) (lf 66528037642343) (lf 66528037642343)) (lf 141304359002361)))) (node (node (node (node (lf 1335431) (lf 9482770506747171569856) (lf 1335431) (lf 1335431)) (node (lf 97318121824421) (lf 7084360458003596869660) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197728417) (lf 98415418212360) (lf 141300197728417) (lf 141300197728417)) (node (lf 136904835915945) (lf 1153002877057957908) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 29139004497941) (lf 3195197) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403519221931) (lf 7379535391378320605224) (lf 131403519221931) (lf 131403519221931)) (node (lf 981902380739747986) (lf 1044949474772582480) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 62129856913457) (lf 8781713142954398154832) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1270046982769180699) (lf 3391869) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1515671) (lf 9150539918246993887276) (lf 1515671) (lf 1515671)) (node (lf 123709890978005) (lf 9932832788) (lf 123709890978005) (lf 123709890978005)) (lf 2072821)) (node (node (lf 88521357631641) (lf 8264952076524132401176) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723570810925) (lf 9298122889031309770816) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345474209) (lf 129754184122416) (lf 141302345474209) (lf 141302345474209)) (lf 2089087))) (node (node (node (lf 4764803079) (lf 3293449) (lf 4764803079) (lf 4764803079)) (node (lf 1342097980676988962) (lf 8855446047466539712540) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 56630687899719) (lf 16577282090) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772442795) (lf 8191291205416773091360) (lf 15772442795) (lf 15772442795))) (node (node (lf 117108257235077) (lf 3211601) (lf 117108257235077) (lf 117108257235077)) (node (lf 62126769446959) (lf 8486457129393218813992) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232775720983) (lf 96766150443016) (lf 52232775720983) (lf 52232775720983)) (lf 132507192107217)) (node (node (lf 33537051025429) (lf 7822122132363240767512) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362543129) (lf 7822284274044454305838) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 122056126218266) (lf 69825498701911) (lf 69825498701911)) (lf 70926621024345)) (node (node (lf 1335331) (lf 8855337958876459368472) (lf 1335331) (lf 1335331)) (node (lf 106115557073053) (lf 8265105225299742343240) (lf 106115557073053) (lf 106115557073053)) (node (lf 1941731) (lf 127556637229126) (lf 1941731) (lf 1941731)) (lf 140203773386943))) (node (node (node (lf 9740205152083657170950) (lf 3178785) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1417261) (lf 7379562407478526738462) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 14899634270) (lf 48933166964745) (lf 48933166964745)) (node (lf 1135039063399415980) (lf 9445669804630327558180) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10671546515) (lf 3514795) (lf 10671546515) (lf 10671546515)) (node (lf 12953460905) (lf 9298239969427482083368) (lf 12953460905) (lf 12953460905)) (node (lf 66526426882121) (lf 738665111585325064) (lf 66526426882121) (lf 66526426882121)) (lf 132506789224625)) (node (node (lf 121508719730837) (lf 6862945483724127797272) (lf 121508719730837) (lf 121508719730837)) (node (lf 34638576050203) (lf 7822284277342989189172) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708973726) (lf 130852622024736) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 16980598971)) (node (node (lf 10773132750418740527108) (lf 9150593950447406153752) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8523341883) (lf 9150548947436481200212) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777095) (lf 17180917848) (lf 131407277777095) (lf 131407277777095)) (lf 70927023611969))) (node (node (node (lf 1712265) (lf 3359023) (lf 1712265) (lf 1712265)) (node (lf 130304812884139) (lf 7084324435803647606824) (lf 130304812884139) (lf 130304812884139)) (node (lf 1917146) (lf 1112503467505221658) (lf 1917146) (lf 1917146)) (node (lf 140203773485287) (lf 8707800060372300988486) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 88520954929301) (lf 3309935) (lf 88520954929301) (lf 88520954929301)) (node (lf 93091568025198314593337364) (lf 7084387488397454164012) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967087323) (lf 1062924286098604040) (lf 14967087323) (lf 14967087323)) (lf 2056419)) (node (node (lf 14966579355) (lf 7895981166252251250712) (lf 14966579355) (lf 14966579355)) (node (lf 35738222026797) (lf 9298023806540972556346) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010313305) (lf 108863060230186) (lf 70925010313305) (lf 70925010313305)) (lf 139105067049149)) (node (node (lf 15503532199) (lf 7379454319987958022172) (lf 15503532199) (lf 15503532199)) (node (lf 35738221944865) (lf 9372026976508780085344) (lf 35738221944865) (lf 35738221944865)) (node (lf 66527500754985) (lf 7674539170375017906196) (lf 66527500754985) (lf 66527500754985)) (lf 141304358969585)))) (node (node (node (node (lf 1409359877) (lf 3162371) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160357) (lf 8264979100320919928860) (lf 128105521160357) (lf 128105521160357)) (node (lf 7121298999747529801888) (lf 1062947927477813256) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16712016073) (lf 8117504225823265783834) (lf 16712016073) (lf 16712016073))) (node (node (lf 83417800140907063963435012) (lf 3375425) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 8265006128515753967656) (lf 16040468655) (lf 16040468655)) (node (lf 12544200349672429731860) (lf 1153035865829670992) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 70926084186217) (lf 1044957166320730200) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 120409073885339) (lf 3359103) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466519) (lf 9371909854331165917228) (lf 1466519) (lf 1466519)) (node (lf 121510733455517) (lf 129752305074196) (lf 121510733455517) (lf 121510733455517)) (lf 2007221)) (node (node (lf 12953329823) (lf 7379535382582227583000) (lf 12953329823) (lf 12953329823)) (node (lf 95509714830349899516968988) (lf 9150593972437638709312) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9445746397716005126304) (lf 114361826410556) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 69827243663455))) (node (node (node (lf 13355786375) (lf 3227925) (lf 13355786375) (lf 13355786375)) (node (lf 102816082665643) (lf 9372026939125384740892) (lf 102816082665643) (lf 102816082665643)) (node (lf 127008023060679) (lf 16577331248) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389533805) (lf 1062937480238137376) (lf 8389533805) (lf 8389533805))) (node (node (lf 7822230220957885309074) (lf 3342673) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11215908654132681343016) (lf 8265105207707556298792) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 122609976533143) (lf 9127526408) (lf 122609976533143) (lf 122609976533143)) (lf 132507192074417)) (node (node (lf 51129505521685) (lf 9150287705672744402968) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416622761) (lf 9150485876150976970798) (lf 12416622761) (lf 12416622761)) (node (lf 1576329145255452758) (lf 140747824168986) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 141303956185273)) (node (node (lf 15235063971) (lf 8265096191712208519192) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971885) (lf 9298122893429356281928) (lf 139100905971885) (lf 139100905971885)) (node (lf 2007273) (lf 13959364688) (lf 2007273) (lf 2007273)) (lf 9445881518900173848766))) (node (node (node (lf 11342520453) (lf 3293473) (lf 11342520453) (lf 11342520453)) (node (lf 33538124898341) (lf 9150539910550412492830) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874249) (lf 15838576691) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826572574767) (lf 8191291214212866113584) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429642887) (lf 3211625) (lf 14429642887) (lf 14429642887)) (node (lf 1466419) (lf 9372080988917983051816) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 7674638242969750470664) (lf 66526963769429) (lf 66526963769429)) (lf 9445818464106941382832)) (node (node (lf 990895282651873428) (lf 7895963151853741735960) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 105016045559963) (lf 8265042163909842763828) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 103365099356196) (lf 1843297) (lf 1843297)) (lf 16846250171)) (node (node (lf 12148056227) (lf 9150620972045170425880) (lf 12148056227) (lf 12148056227)) (node (lf 12953575611) (lf 9150666041026793046100) (lf 12953575611) (lf 12953575611)) (node (lf 127008828350631) (lf 130856648556636) (lf 127008828350631) (lf 127008828350631)) (lf 70926889525345))) (node (node (node (lf 114361021759624) (lf 3244337) (lf 114361021759624) (lf 114361021759624)) (node (lf 130304812884133) (lf 8486276985408123666472) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 1044933530578911264) (lf 1712209) (lf 1712209)) (node (lf 1144046262788374758) (lf 1044949469739286608) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 6789122479188201341064) (lf 3482023) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973625493) (lf 7379562415175108132908) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070931) (lf 8560289124092278980616) (lf 14967070931) (lf 14967070931)) (lf 1859763)) (node (node (lf 1318945) (lf 9150359763266782461976) (lf 1318945) (lf 1318945)) (node (lf 33539064504349) (lf 8486403099391829803072) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010313249) (lf 122057199960106) (lf 70925010313249) (lf 70925010313249)) (lf 141304224653501)) (node (node (lf 15503581351) (lf 9150341751067296202780) (lf 15503581351) (lf 15503581351)) (node (lf 70922862469153) (lf 9150666050922397696102) (lf 70922862469153) (lf 70922862469153)) (node (lf 62129453998121) (lf 9445453623052120358932) (lf 62129453998121) (lf 62129453998121)) (lf 141304358772929))))))
set_option maxRecDepth 524288 in
private def p29753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fe247bc1bd003520fe24c8905107e0282101c2990405234e46988f6a01316d42df87028ccf1e6c3334f4f89ee16347a7403d807600f419646038b9a180a803c01f01da014241cc89d1071401638b878ca00700bc21950018c6a0a5c1274fff81e215e40ca4ff1806e3fc27fec48f0a113fee0b9832c9ff313e43814eb79d6e3f14780836f0c663f927e5cfcb1a952296439885291230c3c4528890909b244c4264fc5854e3f3a70fc05710bb3f1442e4e199c3e04ec0a08e189c3f38d40998e1e9fef0d1420f4f958c6e3e527fac73d103934b66a38d2d026a368a7f9c21300ad07860f082289fe303c422b80509fdf095c133825d1abe3dc46ba4fed85ce3ada7f5c4f70a593fa60b48f6c95bf1d6c3de4adb95b62b343e78ade9fcf0a8c1964fe58f620aac3414fe3906201427f0c3471f6e03fa1b6c2e707d20db27efc0f100a13f767ee8133028234d27eecd4f0276349279ac7311e693f6e173836c898b1cc42624fd985da03027ebc6390e053f5624687029fa71cfc1964fd184263b6a7acc289050a0a9c31a8f589f9f18d43414f99854e18d47cc4fcd89b628927e5c1331a613f2633d84769f8f11c47a64fc591ea20d27e1c2131f8303c402b4fbf8ada03c40c74fbd81423eee418883d922620f202cc83100a9015e02c800100ad3ee62378fa49f6f0c8c20f4fb19f6214aa7dac4a909463e727d9c3f10f793ec62548faf89463e7a79bc7311e6d3eb635e848a9f57241441f4fa98c6e11da7d3c6390c6e1c0a7d2c6d309153e8e0c6884b9096244442b4f3d89ee3cf27d0c8bf10c322744304f9f88ee3e7631986310e053e6e1fb81909f33095400b807091830a145034849909223027cbc0e9003e020c04f4f2389ee3dcc79185589f2b070c12a47b78f6e15627c9c66f08ed3e463608f8f8f5e1a0a290c52108ed3e363ab836a9f1715b407881949f1306f40f3439d86aa0e7244bc913112d3e1e1a3841e9f0b03f41964f8384d236e27c0c6bb0f521a0a7bfc8f510b93df643e82c290db21b4488887a918f244c4634f7b8c6a11da7bcc4f70ab13dde01c807e9ee713dc3d78f729eeb13dc7b9c58b0ab13dc615386351e153dbe38c878c9edb02243ca4f6b8c6a09527b4c0891ecf140c0934f65910622f27b1c7310e5a15727b0c7310e5a15527afc31d0dfe1792428c8f510a13d760de82889eb71b0c3414f59837a09527abc03f08d2111a7aac2eb05d2006a2bacdd90aea373a7a9c5d708ce111a7a8c81d0cea205a441c8d311053d3e0b785569e9b00b425584329e9718bc23b4f4982d605b419648eb91a623aa7a3c34b020d3d1623a85568cdb19b423b4f4381b2130a445c72d07d6222a3dec72d0f790eb61d687570f193d06044801a86d30b9c1b44f3f894e1c0a79ec58d0a5d0da61f483688e8b1cac3a24f3b80a620ce48288328e931cac3a4491f893214aa483c907123d23a648988e89d8b1cac762435b8bba111a171c2e3021a0d6a79cc323084d3cde06e8f35891a1312799c8cb122222d2449c92111253cc678e82f69e2f1cac1a68f169e5f1cac31087429e5b1abc353869b1d2d3cae37c878e91130fbc340482b9056222217bc2e105ed3ca639687510f713c9e48489191181241e49089069e4b2284485c90d12150c2e172830a9e471d443c64f2185ca0cf41834f1f8e5a0f943dd4f1d910e242247fc1391a49228e41588a291b723fc46d4f1b8e561c541a18742909324644244f198b4e179a443c919110d222e3ae87bc905b20b4445830e9e2f1c3c3a148fd91fe23f278ac71f06113c4e173872d0eba1c0a182c2e506090c2617283089e2305543c64d739ae63c3e1308d9686b30b8c1ac4f0d8ea21eea785c1bd049d3c264bf84df12e9080e0dd8202908323d4420479589fa049a181c2e506051e463ca86e90f213c1e39880d5091a130a782c72b0e223b8a781c6f70b913c0617383689dcf1c643c94405879e101475ec30f1d7a227a551c72b1dcd2a6e39781fb0b5e1792214caa3153a133454d41098dd21be4258410182120c5c080442588520c4c2124eff954a2a7c3e78aa29dfb2e8c5fb87e717f53bee5d38c010f96300a77cc153095614b2471c34b0459103e20c840f065920a641488e29def0d1411684218642108277ac3490e913bce1498ef1861e21e4486888c9ddf1cac1a68748845f08bc19187be9ddb03540834eeb8f5e163c34184750aa908be39684c30df21ee2114c229062a08ba771c34d0e8d270e77189c3139a13244eb4ee9869e1d22773c34f0e8d3b967728ac51596132455d4ee59dca2afc2668ab49dcb134c26f8ab29dc727a44e484cd137d27a626984df1379271e4f489d1099a271a770c1ff0b4e179276fc7110e813b7606e855307e2130c37c87bc9db711647644ed9922221b2437c2970d01208e411886f046d3b5e3148ed70b8a071276bc1fb03f21a0276ac7170e053b4e010820f00a521ce41488729da318a423b486b91a621aa767c4ff0e053b36489886e9d97140c23b4ec9806e014a763c28d046d3b1638787449d870d2c1134ec1868e109a453c911114d3afe432891310613af6490888a9d77175c2234eb981d2063a433c911109502c64828866815302a4058801a9d6f0fac3ae836c9d6b0d1c0d6810683ef07dc2f24eb381aa130a758c22304360cb2757c7270e522fa2756c0470895) (ReplayFast.packedGroup 6 0x116c67349c39ed63e541748ff88e4f270c3938bd309aa133c5ed4bd397ae13845f2472789ce1c9c26d8bd2a1e300ac05f80bd05ca43c201ec03d00d1455e6c984b51b1d45560da91391f31454e360848a9eb71ebc7ad515182921e528a7c62f04a54536095914b8032094a8a4c0370875451e1b0812aa28b19cc0ff85e48c43188411351438a0604a28a0c01b1eaa07e419647558ea61d5423b513f869e041a11cc28d047111b6236803f1d7544f640d88190e1e3b8a89dc6351e1512f637e8327097a17aa89cc3df1fb544de0cc817ca26b1d343d251338fe20fbc33a8f0c88070f4420151318cda1eea897c11d06d93c961e887dd06721c8c7928402a25b18a432b512b8ea21ef2894c46b0866182c0078446a24f1ae434051258b9a4482891c7af0d0944863028829115d447e1f887c0a23b3d142aa83f10f75446e27b8556a23313f4296511788ea14b288ac58b203d41c600f90709e7f12bc79f51138952128c27b9064a21b367c8868472a22320cc7f8510f89fa04aa886c47b0b7a36a2885c6fd0c754426316862b220f12a42518702a20b20e445f510389ee15527ecc865001a07540408fd8a2031df429550ff8372074a87ec88f117143ee8248f9ca1f3169c22350f78b1614ba855d0ab08ed43d63148682a1e714c43a9863a9ed305dc7b4504d8c6a4132878c087065943be1b5875f08ed42b622b90ac815b02b400d50ed8b4e1c0a875c5010c7211da874c50109fe4322873c5ab03f20712872c50108ed438e31a8ecaa1c3002c11b50df866a1ce286dd0db01414376297852d0e321d4c38150db800e014286cc0832135435e3ae83eb0f7543564238540a1a7231445650d1891a12c2867c85d031d433623b90cb8a0e1414864c5b70b861c0a863c037003e11647ae902120e143162348f4ca187009425580bd01861c7c07e8304a18312d458c50bf81ba131a85ec7170b91232624b8702908b211446450bb85520aac19650b9894a417285bc16306a6044a7f3c2a11fcd42d60bc817b065942ce24a84c4a163006c0ef80c2a15f0534044812aa15b3fc401b900f896a403a839c0c302e641ca855c12b0ebe0daa854c4f70a55429e25d8496a14b022c851c4b9092d428627b8476a13f077c00d509d862605f284dc1650229426654d844aa12f0104021832ca12b141c2828fe89ff705d47fd5093811224642989091825605d444e508f87d61d741b5508d9096063a845c4a71fd14226341860b0d0d421e3d785a2a1031274840490d829a2432842c0490659420e04180a0a10303ac050507f8f0612b4298507d8c523b2a83dc4b320f341243815077841e3b6a83ac469005a12ac05e80c301a241ce1a08106a0e303a4028506f83e60ab2836ced9046d41ae38a83430e8941a625a905ea0cf128c8275065a0ba11da831c5970a5d418619f8304a0bf173421c505d8c5a18ac381505b817602f43908304a0b31c7c185505789fa11da82ac8830581414e25a843aa0a3022c381504f9ff21c0c3168476a09b0a9c12a504b8dfa130a07dc6290d6603ea824c08b092d0316259843a817f031400880bea08f18bc138824ea08b05a403850438b6e170c2158ff90a6241063248476a07f3fe47a5503d8a0a1c0a81dc873108540e6004843ca06f207440d90358ea21f02819c19900e140c61f5875d0f8140be2d385e491b71fbc3c7430f91b60c3a816cff908ed40ae24684c2a05306f412950278a82409646888aca04713dc7a55021914e20ba80fc7af0aa940763b0836ca0370cb406dc0d701b6006a80cc0830229405e0dc8236a02b175c22150138e3a1722808c03f0035403e41788a70875403614d836aa017011414580709fdf06ec00d4fe98b72171c3814f8d9d7a100a7c0c7110c1a169c2e44f5f810604627aec5cd08793c3e21e89e98cca248646988ae92330224093491788ce3d3207dc5d70d0103de07b80fb0659244637089109227011403849118e6e2ca2486c0890179241627c84fb0b721c0a481c6351ed63d7412848f58b1a3de2477c0451ea523861348fee91b318cc7c0473b84b23c3a117c72d045d1c9e27689e88ba31c9c2e847238e461cea39cc7230e711e9e39287a68f471c943d147a58e4a1e9217ac2e105e90be617082f891af05147f4489d85ce3e32410c90d1041033644e80cc9137227444d4875913a21d242ac89d10a9211644e88448b4b244c2d2400d92260032432c91310c922ce46b88b29197246448b4877924221da462c8f51189209648288249187241447048ab920a230a447c9051155207e488881e911b244447748479222232a372c9030dc9169646c85a4861f223c1874821911a0c3a066c84701990036410800c904f209c0064825904a003240fc81f00193d0e24a8f429e1b1cb47864f2f869a3cba78cc72f1e313b763968edc9dd31cac7744edf8e563b7a77ac72b1de93b8e3958ee29dc31cbc77047b98e5a1ee21b8c2e706e10dbe173836e8f831cb43e047bb8e5a1eea1b5c2e706d51d1e39587468e871cac3a147418e561d023dfc72d0f7d024e1758092860f0b9418345e78e5e179a2f5c72f0bd5178e39785e283ef1cbc0fb45e58e5e17922f4c72f0bd1071617481c49d671cc475944c18e621302261c7310985131e39884c68deb1bd47af4f058c423c12757c7231d5d234647a88d09e1709b47854ff989f6)) (q (ReplayFast.packedGroup 6 0x1e9a8d0c3e706e1467e1f38682a33b374c8cdc47d1b9946663888aa2a32f16340da51958f0214ba8c9c6b7091511ae2358ebaa31f1c548c7519187c6108a8c7c3430e8d46361a187150609462e0dc81cea3131b3c8c3c77f0cad1ece3c4865682e31ecc0b88558a30b0edc212518383723b1a8a3c4fd228d1e1e3c38702a2ff13dc8bf517d89fa053c8be517981da45e2416c03310594606022801a843f0bec10f81e6a2ff16242ac517d86c204a28bdc1b904752f4e1328bd2a2f3118402b51779f3a4282855c175011242aa8bac13f1d7140660989018a2e70d0418148238372208a8b8c1c50035208e160882310f919a60228668a2db0d5411d51638b9a2aaa8b0c0171536111a8aec4590b9a10f445788d30cc541de010907693d327a421e515b8cca23e643a88f8a2af00fc2234f118a5614b437686f91e2145562d385e29f7701547dd809ea26b408402a5131849a00640955085879e3bca76dc03708b23b6c8108f5ca04f0cfc1814ff58602079a7edc0451d753d460a58f689e4b021c07c80c08cd322f445a88d3108e150c29f8163096601c4225828b0b9619a2789c1a100e13af620b84130dbd0d6e022835a9d5f1ab42404e9f86c20942673c46b0916152480a4bd387ee0b1a5dfc457006e12d4813843a887b00dc21e4b8d87fe16140ca4b838b6e170c7fc852a96fb1d648984b7b837a09325b1c60b1dc12d7e232843296af140c25c8b558122125a553c58308ba03c455384809683104416e46e389ee162c88044a18a9626ca24fc4a10dc6127a59fc50d0e1212823d1c74d0f452cf619a8722808f011c8424b3b82ee04b257bcaf709c613745cf4b3589be2df2597c58109012bde5c384e9171920b601a882c9563006400980c09217242c558809915ed2bf6882848095ef025c5ab4aed8d5e1202558cab1126524be179892e9563264c04e89a4954f441402b4a91808a111252dc0d50989295e1918313020d293e01b905285f33c7417c49c385a61092485c933142e026c511487982ae02fa394c5230e321e2a05bc0b70156006a338c38f072a0e0c5a7441b88360dfc5018375140d0dfe20d837906fe2bba28ecce7155e17bc555441d8986112a20dca0515da0e2c57b440785ce0b948b04405a2ae362a1ecc77b1fe90e960aa83c8854b0a945858af506ea2bf2152c2a515ee0e0457742a586f60e3457642919fda1a0a0d2c0b92269032e0d28431034a12ac254851d00e63c4c20280cb1ea2106c082832b16be033a065c729034a12a47ed8f130a3a107425584f7080a3c1c039823109f613f423a87c30cb245744e18b5f22aa033c1278373082e09dc082827322da0e9440e8817065e0d2c338842b088613dc0bf819b01962f4c8b140cb9d5e0a940658b35167e2cf459d8b2f149e1c1c2698f2481973abc14880cb0566295c5be8b8116fe2dec2fb84d30a723a7a065ca4115322a445538aab07b2100c17080cb03de3af2148ceaf052229045488aa715560f6417080cb03de3bca148c1eb052221e443b890b113e101c5aa8b8116fe17dc48e42a59706296c5b18ab1177e2d041e782e103d60acc0658ef2834b0a940d240d39fda1a1a067c0d3019e006a152c7290ef63f6c3be916b09f213ec27e8475054a3fa4153915c9fb71aec2da8ce51ff10a962e481c30b4e0a9433f86811fda456a152c6c30fe20a243438253054a3f6a0d2d16b1e26101427d84fd0a6610748aa81a5103a3d4435a89028e530b9c37782a70e5145be0a984ab005a030a8b6c6c1035a20743c08288a2d705548b4c7810a6545860aa84170f020f1a789c711080a0d3c39584f90e8e1aec8b08155082e1e0440c85b51ff23c4c17283c6a2c31c44202834f0e8e1aec3958b5f09fa11d430686810cfe0a5c7f682530b7a1704144515b84a60a5c14448bb88f6365a428c851117545567f69139102d107620e86c310393ade10682f303b1174e35a912c880b11d427e840502aa174a5dec5b31ff12ede06c801a96bf0ba40e18ff88e5345744e145d3854e40cc00b804500863dac1738fed1d6e1a1c35d8f18880b13ec27e82a722ba10148aa901d177a270a202d15b02fe105c3c081b50a6601ec039806b02d612a4137827304ee0a9c8ae84f909ee1f0c4e182e7074a3fe426191650ba608a4239916317a62edc2028daf1b86358c6df84b5041e2a9a202d167080a12de23d8dd2880b26c42b491610e8e2cf45548b5f16fa1ca425b832f05c210128b3c47b1bc92ede6618cbb197a32fc2b484b5176d174e23a86bb0ba61a028b2c5dd0895458e2398de3198a37446db84b51b8a45862b4845d176d457e23d8d8ca2bb11d4397872d0d0d456e15384f909fa11d41278251002e0ba40e18071033e40743c083cd0a661c847fc8f130e56205a89ac72106112f961328d6c977b1dec38e8532939b1d3489a876b1196248a4d8c9cd13622ef44d984d313712ef626d84d5178126c64e68bb7136213b45de49cda2b62f944e484e913992f9627784eb17c9456e26884d709b2275a202c2b303d610128acc3110e8d3ab62ee8eaca1bf099c1348d5e9ce314cc2159152923b1c1c86f482b8e160e6417b876d1056247248ac8931229339e2fe85f317892b4e2f885fb0bfe2b4a672c47517b71cbc396867e97af011c2234bd397a62f5c22a845919d52f5e5e98e7108c233925e9c45108be) (ReplayFast.packedGroup 6 0x2f1c5e185f715590ef61de80c0a5c7087410b832ca5c30e840964a1985e628628a0c00720a507f68a081fd065901360e78007009a027a898c36122614b7e27384e1164541e683f85310ee641e296ec119001608ea8b6c1b922d9477627b815323b9212623a853081eb212407a4feb8b123faa1d4c3a901854b6e3cd8ad8a5530bac954491982962462313c72f0e56189a96cc2e505d2079a437c63510dd451e0a79146a003083c87f4ec59d8a1d1438985308407011410b85e104053f3e14b8fce8ebb1d74800411386aa08ec0058112a5af105416e439f8ece0fec1cf51c7a38e43fa3aec29f1ed63f14137875d06d94b5631d8476a06f0b9c17482549dc740dc89e8ee30dd21f02966c7c3259a1a7c74952d38bae40545eb867f1112130c37c87bca5a30a5c967c26f05b94b36345868d1d294b2e01f8448a5931be43c54c1d983a306c19652c78e5a1a12962c72b0e5a206a961c71315451ec636a85d70f622f5c14e8eb08f631b543d852c1a40204b244ec89d211e20623d8c5d71d76189c5eb80490e7e0cb414ec29d0f621a1295fc73309e94af623b8683214213ec7d952bb8b26454a95cc9b7091226ca91ac4fd029e14ba849c14d09fa424a7d2c5931f493f5e0a692349f2b09547ca8fd6a153162485442ed85da079a062c8a7018a3d3a95bc15701f14ad62b69256a437140c90d52b3829a3da292dc15724b545a60ab9168a16f244c85b824ca4f7021c93d52b182a614ca957c2131db54ab67fd8912a5570ffc0ca41bf837e006a954c2e501814a9e1b0828885871a9c16152a5854e01c2951c4fd02594a8617d8350a53f229c8ea529d82aa14ca94dc6150db90bf62c38480817f0bf405f529981da04e4050423986aa08e294bd08f0ab14a560b7807085ff0bfc05f52938e621cb42ad529182de3dca947c5cd0c094a361348daa81a70a9c0de80d31ee11fd63fa8f0ca2a305a48a8423f847e0a0a945c3f91c79045e099811710963e6a944c84d21353e8e0b28fa321b1382607880e91c1148ce0759232a50f0f943df40d384e6034c7b5528588ee4a0e3af836ea50305942a1527f8bc2112a93ec133022f0d5408b527b811205f2776cf43018602f41a08eeca4f3062c163527782c6064a93ac133032943de27b90f6a4e701bc34252718bae112a937c58b0a55402e8058190a4db152c2d0526b83ba02a2934c72d0e5e0a9c31a8686a4470c9c19081bb2445499e191832705593c761c68f1ca4cb0c541565263811a006a930c5cd2449497e7b282c081f3009407c80870179497635782c2a4b71e042c58532a4b3052c0955257896a48c2158c2b905622a2292ac0d106593fd60de8ff48243035c0904ff584e63fd27cdc1651f35494e0ab852ca4a309cc7b843e787ce0ab2927c0dd205549362c18480a497160c6e7500b82c6402a924c01903cd45f60bb917ca48f01944e55245860221e27cdc1331f35490e1558912a4831ebc7e2523f9e86006a476c89b11d948f607490d910a6213c43591bd906646f2917d22f0c8148ee155817b00e148e61ff8573032148de046812ca46b13f42985233827a0652918c1650a8148be16388e910f948b63cd8baaa45713f409451ff8a0647fa914d0dd08ed489e0a78128a44b0a34332522382fa046c00d412187d204840be522187fe0b1a775c6291dd542ae27e90aaa15f13f4857521f8072009c7aa509f83ca427a90ec16123fe057290dc177243301c400a812ca42f104c1e6521588ea195a724c72f0e6215ee022844a8ac7158c2bd8e48a4271cbc225521184fa1eca848c08921222462907c0e920e2001c04f411782ca045a906c62f052a0942905c2e505ce0f2a904c2eb05ce04aa752c5710b0e3a92903c177059201c2902c5cd0879480e044814b00560c0406152018a0e40f28a5c62f229542ae7b6814d215527a62e689e8a3ff022409643058e3e0c128fec73101ba0cb28fdc3c5023a0f328fcc77f22553bae2eb8eeaa3ef103c16e51d18f12055479e507581a2040a75bc0231d6d19c683a8f4c86ff19c41bf4f1d866a3c720b8c59102e11476569851c8197165c0654eeb853e449a2d8c6c11dd5092e2d8824a9e4b09dc8e847a7804a3c921e9c3d30f4d45ae2cb916aa3eb035489f51f382723d7a8f8c17b07de01c28d5c3b5235506961a081a4a3df035479a4f438e623d0a797c7111e5d47b63be852ea3d713f40a4852e85870ffc16151e98f12474a8f3c6910cc947960b1812c84971d7c125863aa2970d848a58124a3c70a5c74f4889911219fa8f0c5a70c2207da8efc4f723bb16342964ff580563fd28edc0e9013d476622e90069edb05347b651d789f643228eac4530879474e27e814f0a614746317835d04a1473e2b684b50a8147361a78744a397160c8e4c0eb031d471e0588870a38b12cc27951c39f521c0a86cc13121b1470631a8250a10703a40989082a37f1c4c3a051bd809e46ee00481d2a373128c28b8f9ea36f44148bc51b58c5e093a8d9c0e9125146c6014846908654076091901ca35f123426051ad88b23d7289dc3e711393c768d68f1d12393fbe04481249fbb01247f74d2d852e44ea449cfdd1a5922164498884904f21ac41351ad8e0e0bd28d5c33d0e371c6c18251a990060d2476251a78e6e37aa59ec7071679469638787408ed71c2c3b551a387de1efa3d3c7cb0e9a))) (q (q (ReplayFast.packedGroup 6 0x157c23384470baa176c6248c4d20e6370c25f84b91b7e16146e586d507b3103c1ec87030eaa1fb2839c56d1b7d2ef64d58187129d243674385671d1d2276166889c91e70a5413788f280b301d402880591961186e2de861b21e5016602c8051177a24346aa4bbd9aa6226445788291a961a542e28d41041e4a3a486c05108f6352a476c0891eda0534839890c80b301444768d4a80a3014402c8bbd221a01d483d9324a21b01d42de931e977b014498e439f8b762ef2028c39f00b201442de85c5221a2d24898930ea21b01d421a85bd0c452d2623c8d6680a30e7c02c805120f61972028c39f00a219725a1c4791bb9197623c847b1bb901461cf80591e9a12ac30f85c100a22d0c5a4865d0042356c6198c2f0c352d266bd8c4f18a2186e14a826f0c352d0e2e084ab0cb208c425b8b43004230cc61790f29687114c7f890ad106622e498d847b1be6496c6f2405180ea014425b932b0cbb160c2298ff1215a20bc41988a7117247548a4931b08f6120432e8df31bca360c2c58295168613345a4405188a600dc21a910d096e160c078912100a24cae010932388f635b2890c453106220bc4198ecd114e22e48ea847b090219746b6825f202d0e7e991839ea0f710d403a862388e63d321cfc39f1b8d186e01681571e9a12ac30d85b50b7e188c7fc82dd0a620ed43c38f0b8116030a1cfc059073e35e47858d63224237140e58059073e35e47858d63004231246268f4d095611342da85bf1b7e3fe47f890ad105e370c45390eb20f64522785c02d052a3124626843500ea3c2c2e086391fd2129c994c47308654c9e0ab87892416424a1cfc39f264717146b180210b7a371481c80f11b7d424e0ab90431e990e7e02c9093073e08c432c8c4d1892371c6b191211b8a072c879c157095616d42df8ff921e611da937d1d70395424e9378dc72126358a888cf4d0395424e6cf82630396008402c8d9f046212ac8498dbf1a620d548bd911110e149be02c839fa4de0e7a980c44d1e9949be21a807523af3d347f1c5c108e520960dc882480b301d402c8d4b197a34547f190c71b8946b6847855c9263367c6bc8d3102b20d549418930a2fb05dc0384fbb8a0605dc2ab405980b201d47dd8fe322fa171498f517da2fa11ec2e28d1ea2fb431c23d85c51bd53f8e2e080589f7701644ccc5c51331016602c8d6300ea32cc6858d41218e266e23d889b9ad616f46b64059a646226c02c499988f635524cac7550e05249e27c91d69137226c0108d091a9a03b481c8d5311db11ec2de8d54913701d40808453004244c444d882f1066229c45c847b11da114c8a484b3263611e48ea9131006e10d403a80e9124e16f46ed8dd108e637bc2c190531366162c6f1492788f64c6c23c8ddd1ba637cc2c190530902379432e858b223601bc4c548ed9a3e16f468e489b806e3fc48388d16913300dc8d6405980b2352a40fc4f724dd0b2e16580708c7f059498090d8876704f4179826b0ece23b202cd3230042382481c80591b8a16f41cfcdc7039711f46e041c98afe25e202cd3230042382481c80590b7a371202cce0900ea04040108dc71a2a36fc1cf8059025e04c469881c9215a370a0e4c02102ee45f48a18ff11af20d4c41882611d9a45ea02ccdbf08ae008481c8dc5006e0ecc02c863f1a6207246bc826f0c3625ca0e4c0830042226202cc02104ae09846bc829511e634c404181c90396073400680588393008404f8fbb1076072440f463f829e0b5449543b388ae008481c8dc51892313401b83b30d1a18fc6e58781082a16fc2da89410fda053c6e18d310ada05945df43b3936e24f40a78d310106226c1308d79052a188c1d9489b804225f41378d79113306e40068fe28fdb3fe42c5852b1032128c3d587028767095c4b282dd039a0ecc4cd439f88ae008481c8dc51a2a371c6cf813d04d60bcc4ca86890daa372c1cf858507f61d9c44d88991162249c7d591490fda1334053499585e609ac82c8995133625bc1438295130a19743078998a64b11e46605323a63a01d46568cb1264210d432c8101197e113c07585bd198a11cc2e6915513694c8603a931f88f6331a98ec07519794c6e2c38699090120960418355104a21c48bd53198a0605dc093531782ee47fa898c021226144d60449258a263083c76d51218b9a1a2c22c820f224210f281cc459006e083c89a8f5c91db0e7c476864091e713f40a79130846f199447888f31d9a223c81c8236a62b213480c48d591aa4362989c0291ea94836138920ca62311e46a748a5914a3d7a825ca9b038a412c225530f88f2376a46ad23110aa2352986c4791b6541a622a9068a2b7456c80b530b88f6358a947c451251d4c2637c878ca5db05649765307804604f4179809ea60b035426341d785e6075a467c56d119d450613090fe919f12d40b2923102662334467884d111e450408a411384c6044a823cc27184a0cb261bc295208d2fa661b8c3506592f9e5608be70bfa2fa2981c5cd0e6e1a4c5ff5301909a23342a152ff986a097c62052fd908221a297dc6a91be9193632684769e571bb4795441d8e021bd420e52f99e2a0f1297bc0d102f94bd6453905ea46b1e2491a52f38f0248d23c3c7770f0d3a962be8ea4a5e315fc74052ef84de093a976cf0108354bae1c68a10a5d30d1c08152e7894a022c05e52e58a3a) (ReplayFast.packedGroup 6 0x2efe620847f083a30a483d8c6f055e0c6c188841f05d20b9c17282eb07ee106c152807f00b600e457f801b00ba00944b892ed02c22efc27e85290a4e01bc0bb8b01160a2b8423b84e50ae20a343148ea098df0abc18d8311083e0ba417282eb190a0fdc577807f0072487c00d8c81004a0bcc637507b84ae328c20e831d06360c4418f8be904b240462e28c2e9fbf09dc651c2e905ce453a092c2e705d604940358f5498eb04c48e54bbf85ce0bac951461f8372075e01181d68943055c30f441d985230ec03a841d181611e403a831f06220ba41758bbf008a006c01680ff005e404462b8c75094230bc7ef82e905d6006c18e85bd085e328c22384f71da240ba7efc02f063a0c442f6822b041e10bc4ad44a185d20bac5df8045003600bc37f86ef0942172263ac0e901e231d2250cc57202201d418f831105d20bac5df8045003600b407f86ff0df63d4c2338c4f1522160c07889b309421514489829525a92efe7ef8bbf08a6310a7efcfdf005a01d4188831f020e4aa425590b69fbf310c5df8037184641c441788a708f641ea5dfc0751815187e3c4920a883b30ec7ef847906360c7c29a817d00ea309460581650ae2314c20e8c43177e313a20ec53508fe1bec18d8701063e011431b8913053e0b343e08c67045e31848678c6b0efa130c20e88150c3e2a42867c79b0d3229ba7efcc3b1fbe42de23c8c52a0f711fc6218c6100a2475463385cb20e70a7c31491269fbf01d417382eb215e13f4498812d025e053c0b18fdf00ea302c808c45d189d3f7e2b88c231816310400f80e9031e216442d883d1066483c179847b185e17146304e1f85d20bac8084bbd85d20bac01290109343053c498499588fe01fa030c311063e041a02dc05b00c23d5205dc107017524c627e920891db00e49894891817a0d04061485f808a2a442238f430bb645c22ddc5bb209d08be23d822e8fdb11747ef461b88be11746e8424b808a092a165c20f00ad092e5489161247d08be02c8daf00ea32f4117824b0fda186a10ed0cf00ad085e0228e49042e087416547ed9c9231240e5879f8956055c27b90a508ee14c42d487868c3708bc30d824b0cb201d40e5802d008a12ac0ab8eed08962a6c3cf461b849608bc6248e490cb2186c0e5424b845e196442f8dc50d16072c6cf802d1892392403a84ab11da3f2c448824b09ee429423b85a90fd9092e6cf8075005a12ac4768fcb112234c46df8dc508c203c46e181650496358c1078e1f1f7d092e2558d9f005a31240228e490c7a171c2dc8ff908ee24c43a986390496098c6bc49318b7200b47f4863b011623da125c07511da367c022852b0a6224c44088637244640bc2258f430036427c0ee824b054924c66988d9f126235e413681bd015225f2498c23106aa4a0c4d0926b15f522466e28dbf0c7a372c36c8edf0b0a1d9c39b8c0117e6149c51e485f845e119c888483f81120d9492c42cba16a0b2a3f8c2c912251fb627b858b0a561dec4ca479fa05e3b8400d832124f6244a117c47b045d1c368c783c48dcb1be4885463785a2244a250c4a1152116b62e585f7238a112a24dc0dd098508be68a8075197a01646d7822f03950f662b390f281434384050422f81d20f6432c80751b8a1a2c080822f09ee11dc31b81771a6204c41ec80750cb218f40748dc50d16040411784f708ee18dc0bb8d3102c636fc022849b08962a6c2d686d503ee0a64372818f262a2162372c045089616b4698808309ee007c074855f0b0a15546e587590c761b9416a87f1216e14ac41f884e8dcb24f40ac8415259d18de022891305960a6416882cd12ca1b544ee8bbd0bee27544f0858b1dbd126e25c84bf09ee11dc6e280751b7e118408080451c9205dc2a585530126126c22386370dca1b646e5858513a91b9623b8045082a1b9231bcc491262056431b90dc8dcb1e042958817103210b48c782d50036092c1e2449b9b8a2a6c21f85ad003607dc017895b041e358a117cdc50d1631240228e4901d218f432c849b025e04f40988d9f1a6223cc27e8477045e112c2d686d50c760c5437c86e90eaa1d643af874721ba168420a881505aa0f22117cdc31b7e15b432c8f43045e41cc3c080dd205614c224dcdc31b7e37146258c47008a19643f6844b0b961b9424d8fbe8dcb058c0b289131a620a6427e85a58daa11da24dc4610d16007c074885910be216c41e88d31066436c332866300ae41c4907870d093607ac3d0879f042a002401988910b4a1b923f6cdc31b7e1a2c074863d0cb23d0c3f69073808a244c16582d112ca253c10790731ac600bc0df47ed896615b40b1907b1f7d1b562d685e487b301d465e8d150c7a016432c8c4d189236bc23380451522111c2ea83d9025e04fc09e81311b82367c69884fd08ee23cc31d86f90eaa1d7c86e8531025604a42a5808d20550f6607481cb00ea01646d7804508ce2a443f684470baa176c6248c4d0c7a443425f84b9020244846e586d50b160f62890c4f708ee011423384470baa2a4431e86590d1a4484489829505a20b3431d89ab0eaa1d644f187cb13c944862a5860b13a9443632c80591b5e01142338a910fda111c2ea84b31b863d0c83990f3831e41ee86a8856a0e7058c0b289131a620a5427e812d08ee1d7c31d422f9b8619646e585a1045e1e6c4ed47ed8fda37042bc8dbe8fdb)) (q (ReplayFast.packedGroup 6 0x419a1c7c2ab00e10e2e1c5838f07360e545ae438f87162c2c1cc8aee87170e3c1c9838b15e919f633e8ee0942b0fbc81a43978c1e40ba1c1c38306fa0e5c1ca8a2087070e0c50a839b16a10e0e1c2838314352c7e1cb8385169d0d9e1b38f94949b1ffc3df4a4b8e0e3cc448e4a498fa21f5456a453b9ae6357229bc5371632292c29e8b268a6f14ec5248537149914ee29c853b163d0e261bb839107122d425c0cbad1df62e045d551d5862a0c9c0834faf9ff23eba8e5c47d1b51472622e80f104394716022929500fd3b26010820b1d91460e0148469007e01a28a5c20b2167084c6b545bb82ca16ea5d6c79717592cd63e88b3488070cdc201405182fe0142352c6a5259915f613b914a8ac715f42b14a1784b2460a1ebc349142d0d661eb8358942707e450950a589fe4292137c63504dd41ee06e907a81b303648594c7b80b631ea64dc01d1935437623a90dca30313ec8b8c75908ed453e4148836949f115c52740af815e006a81cc0212071423625390088b7743642b8813101d24232029c0210416014a2d9c5b30b75449e84584328f63119c3d851218dfa172220ec6970839444633f888915bd44361ff8daca2171aac91050f7804200dc0788ebf80aa3afc80050ed8dfa1bac25850e188de3eb286dc4ab219f00b45af50c388de3d325b1c67316c542de06e812ca0f7152c815426f84de478a836cbb5138213bc5ef502984e640a2831cdf31b361a446fa504d89b626da812c67507de1eea603cb811df630165c08c06975b2eb477d8b8118092eb63e687d50f8e2eb2603c7e1180d2e063f387d1170130163e687c517512e063ee8c04966b1f143e78ba095ef2bdc59a8b80a0230c7c38084c29fbf15b48e44f7788ae00dc5279021200d3d9633c81ff0da920fe283883e94db11a401f90f914d93cde8299025239d3c760b28c7510964362763c0890ce13a860148089029a12ac86183a98752474a637c77d20c530262d485c8977f48748a14b4da21211da59bc58924a52cce38184a7092d2cc625591dc965b01248174ae98e261d1a572c41510312a560bb85589527003c2194a8f8c5229aa3bcc4ff0a0211d43d786b50ba619fc3bc90ec951b3ed48504a8b8efe174a539c58f22a529b680991b094d743a423b464d8b1213dc326852e94ab0dbc3b0928494a700e40384a5183f616bc2f343a982ae02241d490ae943b1c4c8684a17901a18643a14a13848a071220dc7dd1e39100e0c2840286ff106c1bf8a13142a0ddc50b4a1387120df450e47d394261f4c5cf87d517f51f4e3e987eb175d284e3f387e50f9a2e8a4f8c327062a04124f5c4f7203e3cdc7b943598e9e0d624d0c1651f7d21d62bf92aa892b125406c80928e8b1c4c3a2485590aa21d496e493188f6007248dc045088d227e1798a9290db0ba41759180905b18a4850476d905a227a16fc25917d100763b6801d18c2404417482eb0036011401888ed063a0c6c188831f00da0b7c6058c4318762fa4229802104160964415c0531062219487f476d80f2016a026c00900990e1e22f8ed285bf18bc81b401d8052302c00e802d18450076017802900b60c7418882e905ce0b946308c2f003a30dc6518fdf01ca089461d8c4118ce1a7410582f315262a343298a9506f60e1c54781a713e100760178c2f05be00a402d831d06360c4418f8be90eda319c03c82251876082c00e8c2f05ca0a0462082f314e5007602d800f00f230ec3148477005e30bc16f86fb0e020b9c172801d05164a54038903302d2067c1e387890a1100760178c2f041606e400e906d10c643fa3b6cc2f06360c4418f831d17d206e416f805b00f230ec34e820b083b3b1c14682f190da0b0216fc05b063a0c6c188831f05ce0b9412b8ca317d24bfc12c8c3b08260f0c0aa90b6840f0abc18e831105d20b9412b8267185e00bc0f385c10459039617482e72099016e02d847b18c1017e3e0881280bb3ddc038405b883a3a8485b841d055e0c6c188805b084e30a463583ff10560c7c5df8fdf063a2fa4637907b05ce0b943c489a1078e30940ab8c2300ba0a34633862900be3e8c8508c5680bf0c6c18f80e9181600e403890a102f901761ff858724ba2cb459c88810a4a3dfc59b809b0329016e415831b06220c7c5df8fdf063a2fa46048c6f06e641ec614863d083a0abc23f82df05ce0b943e1877f00b642dc28589a1184a24c45098b3116662d3457481570e1601fc1ab876d04fe308c01c891b185e0bc47aa805f00ba2a2c4c6820701ca2082498cbbf216e2684612805b10560c6c188831f1fbe0c745f48c6f185210741468c670c521a0c3cb87af18ae05f42b881650c7e27ac0ab8c2280b742dc18d8311063e2efc7ef831d17d2107435a8c67051a31bc83d8c29055e11fc4d0805b0b06313a02dc6c718b61ad437a8c6700b613dc2c58ae50c8e11da02dcc2506360c7c62b817d02ca1c0418f8a530b9a01fc02d84c32596310a415c31b06220c7c5df8fdf063a2fa46378c290c7a107415782e705ca04bc85b850b0f1224c41e38c25084e04c487b8c5702fa15c40b28f6510561ad44088c67051a2942415c7c314aa299c536882b101e0cd45354f65883a3a8635685bd18b531be637841c99033d942404bbf883a0ba45df862f05ce0954637c2af08fe01fc0369312977f10741578bbf0502487c20e82af1329) (ReplayFast.packedGroup 6 0xd243a146158692203c3a2411f8ec2047c89c442387ca2b7a094c42323220f7c09445f587da4952290c71323990da608e836886871c541a1830881bf037c5db44839de23ca432b431b84be45ea16fc29512250b561618c3a859f0b9c175850316750b0e498807d189109363cd863e84432eb46038bb083cf1bbc8ac40ff81fe093461d40ff858603fc12b82210c7a328c00e81e704b232243648c8683cf088431e801d03ce0b0c6b586c9190508860f380ff18c2099c61741e78442170412680ff04ae0c74188822d03cd088616180ff04ae009c96c822118b50b0e2f6824d01fe095c18e8311058630bc51981e6858703fc12b82c31946093407f831d06360c4418f82df18750b0e630824d01fe099c61d424d94621b5c37786d101fe095c37f82d90b92079e17482e5005e079a07fc5f50906326c2e284830bea007407f8c9b0d9e327c36583110dde1d0c18d86fb0d8a1eec64b86f505aa367c13e80750586093418e822b1906083c53f8a85150619843e88a71059e29da16ac3730bea03fc37d86ef05ce0b9416a82db00fa0dfc1528c9b0d9e1914290878e8c2716340b78f788beb11ec624848380fa03fa161cc150da2307a126c6c518cd03fe476824d0d8a0b0c6488a3101fe1b2465386cd19560c44377874306361bec3dd8c3b063a3084116821308b217d42418ca10e6e2a0c56e8acb0ca61f2456d45f58ca229e2126c6c5146203fc364824c85870c6c37d86c5146203fc36687bb0d9230ec18e831104e6109c2448077045a17d416185c5182117d6188831d146203fc364848706361b3413984270dde1d0c36286f518760b9c17286510c9e328c1e282a5055a321414685f485870c44377874318fe32a41ff8efe84e701ec51840ff81fe3182126c6f515cd03fe07f86c514621b4c37a8c3b18ce316c18e831100ee121c605822d1236084c62185cd08b22aaa07fc6c506361bec3dd8c6b01fe0a2c3628c67187628c4344848900de01ec61482c314d221ec446847d0cce314c27b8c5681ff31ac3628c670db60c6c37d87bb150e30ec51886ef06220ba418f82e700ee40dc1268c0b08ea2bac244848700f6109c61483ff14d201ac7aa8ae11886246c30986151dfe082c6178273005631043c680ff18461d9c07489ac95c3302c633831b0df61eec37f831d086a17ac570866116fe115c6274ae1985231ac5708ba294d30c7418d8311063e0b9c175812d0ab2411c62b81650f3615cc5344aeb98d60c6c61d8a310622122403d842718520ffc59c8ae18b0a313a543cc3b14621b1418e831b06220c7c1568077090e01ec6338be918520a3454386d3084e31ac1ff8ae10b820a0a543cc0b063a0c4437a822d18b6246c1098c4308b22a1a573c465123517d657385f50ca22b8a2fac5f50ca22baa573c65115cd28ce90f822c946324c462446c5946228cc3628c3a946728c4519863d0d7200746454a31946218f435b801d189128c66308a311ae61bbc37f8c1d005e172260ecd73063a0c4415788ed045a1b0462d886d11da0abc18d831100f6121c2138c0b042631ac6218c2908b20ffc54c4c11a2960c7418d8311063e30741068c10a54726e424189d69ae71acc35e8a33993628c623d8c4893ff3d4c0078467202a18cc219848d201118062e18d728bff18044ff8a330bfe28f2300c60113ee17ec4fe46018c0217f45184c098c86302289ac471086508661908219084d341e42487b2957b0f8416684269403359c6c882591af927e68b885548a27144c69a8d190262353a47fc75b1d9d1bce6cd87651b2d14ee37984b08a27144c47f8d088a2704fc09a8d068a2314ec13392a28a1f2044370450d8a1e144c288850d13f1143e55e8acd0a1e280281ed135107e40f2951c25d1ab5144e28989faa53313f427c8092a513376c69c81351aa50f5665b8d95041e3572171c3d505c54a166d48d9704b6360a93fc25d1ae9419e8338da88a272ad42898acca4d7067492ec3e302f9496e024927ea4b313f42954fcb9aae01646a44b7b9f96367a136c26d16f5495e395872d1025147692b92e50a3a17d43008ad0a4af4b9428e8bff0bf22b52929c0b301fd488e0b092a302b1419e69d81331aa924567fc852c8ed31f14567474fa13e0c120fac1f520cd0d663a7826704b21da448a8358a41f007c24e9298904f06e441390fe8c430d34310520b90ce215c7ef4f4588ea15747a2867b07de163c3dd52098c6611da8f1c8ab09e147762c78fb8a2db49ec33851338e6e2ffa87ed133215143de2b68f36a1670a5c8e0506783e2006a832c5ab00353bc63ac87b8851f3bc41474ec586923b12727c52707761e42671c62f04a10766010804e83a3076400281d099b3338c72790b319b1338e6718e67041633ea671c20d041e338a81ad27d10a621cc8b64b9b88aa2e6a79bc16508aa495c79b88cd000e4a22781c6e91e0540062d581c49f2b152c85f4f318dfa1bdc2844efb86921d1a5cdc20f21ed2e26010900093cf183c34249cf93ce271426689ce924b2e6c5c484c9172123f632d87a488833d0c00d844101be131a3d2c7a50d6223f449245af83f616bc0e24d73a1d241925a8c64b08ed2d3e3228476964f1a0c33f81ff0bcd2bd627b84ab166e42a4510c4770e2e1d54324878c934304d44d04a1b94ae4bda1cdc15320850e6687e8480872b162424543938e3a)))) (q (q (q (ReplayFast.packedGroup 6 0x13fc3de48dd9da230ac02d85b70b863fe4988434d8c5200e476882a7254a40747b58a510d021a1c35a8fb2846f171411b8d451aae265465885bd1aa611442e686ad005235041068a331a8609dc0e085e911ba089c7618317069a35340338433136a2f1479a84db177123762de8d531aae17342288aab00ca258c6a6842b23722adc46e84cf25e908de6a385bd1aa6355c6a28d4d0d5a11442e682371a864aa475793110ad2408c6a852a98d5a11442e682371a8622d445390691aa2408c9884f678a064b847b34e478ac6391a11bc25b046d179e0fd85e693d727ac296529f889e15a41cc9052a51f3ec437f8530a4ff17341068ad0914b08e41aa88a49c8b11e472252558b8e10cc2dc8fae932b11ec4ca4fef8f022ec24ccc72f258d26566aa8fef133226546a492551aa6355c83b9073105e172c94f4fef9aaa016c4ca93111fde18a4365839f97b60e7a4ccc9991a813fbe7f78994a4d742d4683526389f2128c5aa511589ee44524cac04b132948a6521806f0d012ffe5ff829f20e63b4454787551e32432419383150642141491452558cb23fbe23f8fca85e30a34105825905e11c86044802d003505160a28fee84ab18bc12a433f8e420cfc18442fd8d520bf27eac62b08ed141e2838f9e814f1c747ea40a3814e000c0514f0d877e21e2100c4a30a5907ee0fd820100351fbe3f78f0c8f7b2b7c8b887bc9d93114c764525388be3aba91ecf190a3948a60be8d069f330a9c31a82551f32294434086870d823ece2a8875b1f653ede3608ade9d571b048a9867f0ff21472754c7af08093a9e2348a909cd7452c1ea4b2d8aa22b7a221c465088a2cb42214e69a12e3faa59cc4870db9241e20b881c8e73069c734426b84d62ce219cc70506710f4e166881486730ce439c890707a539a61db81609ccf399c7538e690d2e3aaa733cea91cce1a2c7354ea98d221a8c7544e5b862e3eda70ace3f01d23852442c5670ada373217bc4791cb50b8e17b888505c5386670c8d9ea41f347c686825d1a1d482615b840091b71d4438788daa3b709a46aa51c786320c9420f51898eae0f7c1d1836a9d8306c476042f98e0e0be288ecc970cfd2f966d48be51b2d41d6395872d10292cf618b832704590cd626280dd0ab10be619a82f9167940de23a911c9c9f18bc83a423984b608e2620c1551881301613e918884330c5410c4b3784d249fa47fc72d11fd2c7e01f844487230e4458f47d58faa3012103c20705a90d1e27b8b36830320440c0419d868e0672655c8091c9d29361f28a4c8fff1c3c81b47f58ffe32aa08fc3a1023d126e249849a8bf30f943fa45ad8bf216b28e1c01f24790136000804c904b097c4124af789322bda602c6891809420609f908093d7162c4f551b98d2a4a3a8cac01f23b508be0bf822e9f4704c47d14ce78d7a339a75bc2651d6d0606190831505b606cc213410d821a0604692519187c20ab28bdc19f00e1108618a8420a2b721347668112a2b31c84185514d89c2139c5655139856e366a869c50124113f9e7f38d069e730c5c79c44f1a1a613c2887ca0325d6281a85cc4fd1da1425e27b84a90946327a83fc6ed261141d61b08277229929c63148a70a08f423c54a4f098d52366a650cf091942050409e8d18994f329c78c867ea07b1cbc395851ca06f200c31f50299dbe147280ac7370b0a2f021dec0c1077a46325dccf19177104ae095801904a93dbe23390149e13328468481431a9d1e4e3ab87929dff3c2427084ed162d3be6687813f1b21387e6a1825d1a8932866a38ca11b4500ee01d9262952b140c54a4d738c1e4552068c0d501a215722fac34707c217d419680d50ab91c8e38287db0e45344640791cc88030f3c20043b1867a0ec420f43d78e220f5a023c0470895341e84b80709957151c2114b7d96fa11da3a2c3490e8932a63ad8476994f19fc0ff8682994304fc0a08d10993f43ac8e14c9794a2006a648c6290d6619fa256c0d124d5129625284ad1f3d18e631c8c84991700dc07680548e77471c50b45118a22360c39d8d6c99130e04501439f873e3b42643cef9120b171c48247b38f121eca642cadd1fd12a1627d87550a611ece3d98a851a0d31fe0b781b498df2fcc5fa87dd173931062cb919498470e7c6374c21a362128c254803f08d200a427d8c111c3e43e43814c1f805211c421985b50b7e128c7fc87870a5d307631782770f6530567fc922898231cc43978442980f08a44ad4bfd89f213ec8044ba397f62ff43ee8ba297ff1ae48964be98682494a1dec3bd01790ea601684ab07512ede3bf82770ba52ec627b858b13d614aa525c4350b9a45545ff42a1866a292a0e0c1c1054246d2519c25914650b2e22f82ca96ff1d547b7457d86420c4c116449b8a9e126a059c0b322e5051e0a3857c9677020c9074b3984ce3622575c14f221d18e631c836320512b86109917895bb022c0158157060212940614a8789fe11da129c36104a6070c81e4a8588ea41fc85c4a838e6e2f1a53fc73715a9111e58681e11559012602485e1088d29c635b868294d31734519c28d22b526b62e68237851a08da498c4b50ad21502178c2f1142d1c5606781028e27149428f85291f611bfe25491b88da33dac9778fec8d93432425391b08d8b42943004653837e1c0a327c6b51f1d191602b84db0c0d06760ce90748c7f) (ReplayFast.packedGroup 6 0x20bc4539149096620cc45c847b003a44c421a8df118d2375452784791bce377c27b8f4f08ee08dc88482fd24e50b1623c82c48a7f180c2668bdc896f49a4555834c858b0b1425b8cc1181a18f400e8a19058a10d423f80810bda11cc65f84b71982114466485cd0d2a0e6466184f708ee18ac2f18643178510e60338aca858b12dc51980750c7a007404082c50d2a1ab46c88c3f14323662162c08108a210d403982370b06120445a88471e6618a423b82c51b22428427e8d93256a34aa162c435046e3ccc314808108a2160c2408477117a220c31e801d0bda08345e982c5087231546ec8da31556280416082c705160ffc3278de0887318a485084fb09f2316486442c58102083421a82371e6618a42288583090222d442388a7117a220c23f8535096a4ad449884390a7e058c2e5879700ba476433f828b0d6a0b0416285a104b228046a392351a513cce040863d003a17b423f84351e66364461f8d990b9a0e646c984f708ee18ac88485e30dc6366c36f8edf22653cce04084510b06120445e8829110622dc432820d17a63ccc92b91b91bbd495e106863d003a495c6348dab1bce424c8118d211b0a008c12c90fea4af08348dc4f33810211442c18481117a220c1068bd3116a211c1cc92b51bbe36ac69e92ef1c9e09646c249318ad224c47998480946701d425b925714654bd63568d8ea4af18f400e8ed118a2249c6e651cf89f24322519c08114662ec634a86ad1b3128ce25b8081086a01cc11b8dd51b1e17345198bb11b9a35ec8118dce9763020410684510ae2120445e8829237112de23c9321096d244627e8f7a896f22ec23d8ddd010212dc23d8cc70d5a114421a92571222144431a90a11bca15a424088b5108e01cc8ec823702c6473a488c081041a1ab42f6847f086a4bbc6f284f71ef60a0c8508631217a17245d88711122237ca977c4510ad24a7c2408009000222dc43281d2a4af020410686ad096e17b423f84350dba11ec00e8cc718ca37c42e680291466360c1cc8de509ee425c7d484330bc6495a1ccc4510ad20e648345291a62e09145295167854e459c5e251d980724a928b3ca510d013ece1f8838e9e23249c2984ec9a3b23592347c4791bbd088e23d8df081f31a3c34c8df2810303e421a80790101086e10d822324d5307e3cb90f481f303e43b78d94933716f46cb476f8b7a22ea1cfc76f1029051e0b4814681f303e44cd843501020e7c7d98c1f08f63b24788869d089e00dc977929f09663d3c6f14ec9886a020476480730b7a331a764c44f006e3b24977882f0966229c7a785bd25d9307e23d8c1e9f6711ec7d94453886612a42da8fae873f114c6ca84791b220e7c45d4453886a02042298d6b1ba2113c23c8ddb22ce378c7a7807309664bbc66251679ba2113c25a92ef1e2301cc6624453886a02040398b4325ea0e7c22991671e9e184c27b92910b1a3f2494a80411e6a3c44262439f8c7a00741cf4453a63e114c23d92ef096a374a97acc2f073e4c8a5a1c47b0b7a2d0a977cec9204340848a452ed9ba6414c6f2464f8c52193a826d04d178d4bae23c8d909fc73f8c92a52e5884a1b8451552e1812204b296ec4f71ec22a32966c3f704b604ca428c57110a24362965d055106d21464288eaea4af019c56842978c6a0a5c7ad4c238efa495c611485590aa22fa878c47315590bfe07b82ff21e1448e3619122a35b3d4498b850302ee46b28f1c5c51bb9307e9658df0913705041fb8ffe810308dc07c889b259a11ec02d80811bd6317450cc9271da1020602d844f073e31946b680811bca3b3c663802908e23f1c2198d1f0b7e1c4c37f8c1f143102066328a8d010244d48f1408198ca2a3427b8f7b1b0606e4869844f006e00847f88831105e003445391490966020427b8c65092e4022966c0f9113611ec02d92cca5af03a468b52cda59a3742967c5bb1a394b361cf8dd2a3c720b4663489b88f603e411b847f11364b347d98583089e4b3c6f88deb1bca016425a8ecf1b2e331c34e802908e23f1c92684331a3e22e424c80eb23c54b3e23f92cb259e113c2c1869d249a22dc45a88b9117e3b34423883310c2285c76492d70b7a378c6c092b51a723a847278d1d258e369a727c4fd1c9d4b5e2de8cc4a5ab161c2b88de89c9f053c72752cd91363ecc227805b08fe4b346f88c651bd601646cb869d249a22dc45c8ecd1066285c7648d83198e425c89ac02922694b3681192cd08fe4b2c967c0590b7a3652966c44f25961a7492688b71d9a285c2de8d80a59716f46f652738dc637d27d9cfb31ba51ace3d792731ee50e7e31486b3073d28666d4830b027a2862963c3f724650e4e2db8392a55715c408b48f99a8e366c1fd8d888ccf0a3450b88f90ccd03e623d80f916850e7631a90eb07394aa6227924c83af002c0eb5275853e26628e0c55923fa15528dac3f724e944361d582dca10f1d541ce4fb38b7a3742767c021215903e623c80f881fb0bcc05140f98b7a376a05fc0f9065a03f405f4d4787ee44325e2c2a7049d0e765ed8ecf08ed04ce099839c977309c432b4237846e35224cac6b913292ade843855c91bb09e496b423791ba01d411b499584fa1dd489648dd932a32c211bc47b046d0d761ae82a304a108de6aa88dd046d2aae2e189b584ee2edc3148ed1054e3c948e091b506c6070c52887030d0e)) (q (ReplayFast.packedGroup 6 0x37146c68d63041a10d4501834d869a0a02501cd1504ee2dd20afc0811b8a36346b1820d0c5211dc6e08c49189a34545558d9f02860bcc501822913da432c0af4a038b860c2c501807302c12aae0408d631b8a36341068435155632f483b883110ca26d66e28c49189a170c5c489b51af12aae6248c4d1a2a2aac5bacd790372008c31484771892313454781d31b86218c43390cb1a6243640398d4a889f113c12b8851810210d4161444f889e020421a885116ea095c2888dc717ca18d41538bc51ef60d7400b8a51254a1a0434385511f6d2dd612b8f7110a2365c6ee92850102371c6e98c651bd631842dc80c51a762dd45d4c07b1aa92dd60408dc700ee331c109845718ca31840788579026a015c10e8f37106a058c6f28f7f21a621d47f48df309fe21563d7858f0ab1214604084350b8a215401b8081086a214461d8c3f1b2a3574547845920ee363c8078d929263452c730820f1c992226188831d045a4b62227c257010210d422782c38586222483980790e5e2ffa470c0810b8a222603e8dc6889f113c44488e11b2e238412b8081086a371c6b68deb1a3e37745f2851100423f4431a82a71ef63e644188e9f06a621348f98d3a91c3238416a8c3f1a1e2a3c6c98f771b1d2386040843510a318a412b88510d6e2f6c8968ca70d42459c470826504b235d461a8a8f23f123866178d5b151e096c8fc8d5e9113113c040843510ab222442a8d8d00ee32da444cdc700ee331a42ac62904ae214435b8077225a329c2e185b70d4232cc605908704ca47e465c4851989a31246b1826504b2367c5558d788a7f096465a444f8a7e113c2e28ddd1b2e37ac68f8459003e3f444178835114e3dfc03d8d1f006e012c6aa80e9027e21d46f986c10202374c9768fff0af2163c15d89d4889f020422746a186423c64444453f8102113c03b85c5198d113e2e28dc688170abc16a85b901890bf60fe8d06836b055420581b4858b451c0488fa6810f021c3a740c5907e3cfc901408188f6020417e80c502fe11fc16280590d410b1617e8081058a1a8434e85c51b2d0b1617e8bc3018a05fc02d808108fe21441628dd3089e4aa445e88b511a620a445385c11b2e319421a8deb0dba1734834926120be37946c184f7212e3ea42f1853e90a3020417e86a18b8a37c217ec08105fa0b1423d85c11bd511462558ff921f611da17ec2fd00ea02041628bc3018a05fc02d847f086a0ff423d8c6487fb00bc7f142fd858a22ec5e182c508fe0ff417e8451018a05fc04086a110a211ec6d48de51b0615c49558eaf1a7622fc85588611a3e4b1c6e94851926201fa350cbc30102171c16283fd05fa1144062817f00b610d423d8c651bca215469d88510d41215627e814f08ee18c47ce8faf0122125c85f81268d43347c1c2c15709562a1464242fd858a0bf445d82c5178613dc7bd82850102171c86984510bda03140bf805b08fe1a84959836f070a2f74097847b1ba6360c69d8da9249a0d5412d8854870b05fc3c686e111f210945d48b75160e23841c28da88d430b145e180810b8e17b4062817f00b611fc350815917ba23e4972847b20cd2f7627b91150b161cc4546852c8d43434c27b8f7b02ee3dcc7b1805d0f1a2a348bb82ab0a6202441b5922285fb0b1445d80c502fe016c5e18bd30102171c35090d3058a114423d8c651be634ec642858707fe0bf468f88bf026221840ca80eb1ba52f4e27b91150b161e043988fb08d4313dc0bb814f1ec61e54048917687fb1a843568d96842308441fe82c6926301d401c8027037a47649288f71003604847ac40c588f62f0c0408435046e11fc5e9844f1262012c8eb85c5018924c621a8237126202025e9cbd30101034e31a80d297a717146e949318b8a24c25e1c0810b8a1972498c073198d03166e98cc71a3e00dc7bb90071bca031441743998c5a4392162c5c501030b1499182c5010235bc23c8d67186630bc50c40818732012c21a8931046e0b1423c8d67010217b423f90c70c46342a1ccc2c5010232cc1cc8bd31ad22f0c35680751ab92f4e1628479105a359a5e1c399058a32cc21a8931046e11e46b38c33185e02042288571090222fc4308ed100ea13f46ae8d2710a23e6c68590931abd0e661628cb3073235a40408d6f0d2a173421a8931046e11e46b384511aca160c24088bd11a601d48118d5d244a356a1ccc081058a35bc34a839892630b1404089310d5a01e46ae4931858a01cc6598037126235bc23c8d67105a35a494f8d649263020434a82c508f2359c0398cb322ba1e5c3098d6907330e646b2464f8926130229cc96500ce26da162c2c50102114483b882f114e4524259843d0b9620cc45c847b006e193c29c8479165e24c483992ed1bba44546f94931810211441629077106622e429c8b2f009610d423f85ed08f220bc4538a4f0c9e4524259843d0b9611ec1078037045201fc49892ed1e9e3772498c93114652cbe3548b2e926318a423f85ed0d6a24c433f86ad1d5114e629c864f01020b1483b8451105e229c21e85cb08f641cc6e9453988f614e46e94a339bd220b46f045398a7211e43278dcf08f60074768882d09fe315430049318d6a43c229cc08125ea193c31482c5009602042f6822908a241dc41788a7087a172c8a488331172083c240856f0a7248a435a8dd68c9f0204162907708a2) (ReplayFast.packedGroup 6 0x154e64082c681f7154c07280fb188a3b4427d84f90c7a0074864455381f618f400e8e49143103ee07d8b488a871dfc40c434d8aa6112a07dc4790a8603ec4778dda81f703ec23c834d0b0315a46e6434d896e11e4660820f08be17b407d80210a8618a41a682291b221ab492988bd117211dc4418829106601fc6e6864505160a9c50082c0869b14d4022863d003a18a435c829f20e601e448990f51a9e0fc43de8c05069a368c41388cd1afa16bc42688650372097c93e81cf1a6a0bcc3908d1881f711e42a18dd901f6208c6ed85d71b9a32442c087af1bc1208e23c8dd9096e33042a1820f11fe36448e286ad05160a9c50088231af903ee23c8dd9096e33042a18a031bb6238477580fb0bae364414582a71922082c50087af14661abc92f8aec940711e46ec84b71982150c10788ff1b224714356828b24a60a9c45e8a0120a923fe6ec85518d720a7c48990f50aa23b421a6c6b9053e0d3448948e1889a11747ed8dd08c8b01144898f130936112c55f85cb0c89224e339844a904f18a435c8bdb1f9e09c485990cd1fd9174e39b8edf0b322fca25bc89302fe209c25b8c490ba5224e413807318f6174a413c4b701ca36ba2e9c8e10c5211dc61085d2896f12dc31e801d11c2224c25b88ff02fe18f400e85d38ba6209a449c4b70c5211e40398d4f184211da25bc0e5112601cc11b863d003a01d46c58d2f0b7a12dc6bb8a031b6a20b49864a03988a18f400e92ab1b3a11e46d990931a263c746d849b58b5e006a449c6291126039485c930c932b37146df87371b9524c612f903491ff30847684893807e4c4c449847691c311a46088a8e91b7019c540489388d230448654851804a3d02415c7111029174e236803f236211a42db84450092304424680a7132a174a413c03f0c5200a48d8846908ee170c2228c11091e432c2588f431d66130c0ae831720b51fd622d8b2e8fe71c443a3461f8d5a3c222e9cf072306089c18b84c28a870394986427b84f633121dbc3b71979113e12f861e814b008c1798eb725fa02920fac1f5044d0c4609d8d3081cb113c07240bb85d60b9418f8311017514365278457116220e4029444f810210e66268c491431108e2118682877b01cc71443b788ae116473f43b181be131a1a6c16300de307c2a140e58b7a0392173c3ff0afe2e72072c63d01c90b0e7f286811f1e01c493d8c9684f739ac1068cb283a71ed43d4859c82bf2fcc2428bc681cb113c07281d302be365c6ee8077198e2ea46e98deb0426116401b84350af203c402b8837105e20d444188a71efe442c9768df30f5e163c3608a951a7604d40c7819502c60fcc2ac855b227a13fc52d896083a701f40afc0811b8d0396227843502be039403a907300fa294461b885104f6020465e8dc51af22aac6b141258586367a08bc93105ce33ba072c5c5086a074c03b8117024a039414041258b8a074c03b811704ee04946b58cc51b02374401b8e6b0042115c41541258b8a074c21a8077022e08a476886290d6e2f6c1a6807b1fca1dfc2e185b7194e1d6c3d78125076200b42198eab1e7e0c7478c43b18eb600b42158485103a1d1c551831120a20ef2092ced10eb600b431486b717b60edc1d887f5232604942158f0b0a110d362e281d300ee045c13b86290d6e2f6c21a8ca70d4201ec3de8a8f185e302c1a68c34822f08a476886290d6e2f6c21a912d0b8616dc65386a10eaa01ec21c88ff21961c0c8fc889302ba124c0728a090a1a10146ed8da71b02045c6a94439985e302c6518c3518b60d366148b9b189d074e3148081086a31346c68c491b8a358c10685d308ee0d3465e803708b2014c01086512196329c4188865136a074c1408fed036e0a9c12a434d8c5211dc01680811b8a36346b1820d1892313421a80391b7e115421c86b5069a09dc2db8ca71dae1d6c00d808b219110e66e28edf00e636fc6e08dcb0aee1cdc6a585a3087240522e9c0811b8a083431485d3197a00dc22c8053004220c44328b89104e074a2e9c62908ee02046e08c49189a10d446d86b50ef2174c6df8ca71b861d543f984b50ac243242498b1891b702042e180731b7e37046a585791b8a372c2d187410e6e2c8a413c1b7178a35e2161c8f9251638a208bd0870e06378c2828567022e34e20afc44f02be238421a907314a230dc03e8075010232f468a8dc51af2007c6b19077041e06e44188865039e0bcc161827d1b3d049609290ca85cf24c466f820d19a9057e227815f0c521adc5ed80771da217141148435194e1a8403d82e702c23284072828113da14347358cc481cb1adc3148ca71da22f6c0728f9921963fb2286d12d141a27b446d85fd141d0b9e35b84350c52329c2e282e704ee14346b58d951a3a33146c0820b00462dd401b8827010634e2286c6b7086a18a465382e704ee1d6c2e2822914062dd4289815b06e2143466c8cc11a9e04048d9450d8d6e10d43148ca70eb6171411482e70caa144c0ad8bc30f5e14242478bdd08b239ac4fb84850a192f766588cc3195e32fc2b38f3697872b7c54782e50622109c1e34b75a0fa432c6058c571eee313a501cd0d195a2aac68542e7a25a1dfc8fc8a8f20fa0b94173831102b6109c1e1415f810234546c68dc50b8a358c0af8a03197a41dc4188865155635e413b8eb71b3d2aae83b883110ca2e22501c15f0102))) (q (q (ReplayFast.packedGroup 6 0x1e6c0d981a9035e06845d58a3f13ca29bc19b80c90b3205fc04c41ad812e0bdc241819f8a32410204bc0e50ade0b5c07a879b0f860bdc7948233012e01fc0cf88f9084a10e4716419f8f861e143a087d3076a0ee45b48b210b8a35bc0e68ac9068a0864113409781ca15bc16b80f50f361e743cc872501021f0c17b8f290466025c03985b70f8646945f987d3033e06b42108ef714ce27542f28ac901920cec5f785f703da1744652830e812f1f0c3c2874106e62fcc3e983bb076a0e8c0cf81ad146e2da45bc8a6713aa025c199870705c50bde2de82f686ef02046c542f785ae15bc3e180e505ee1684072856f05ae0bdc3e1837714661d1217bc7c317ea03d420987c51dea2fca16bc23301ca1abc34c8d98846716f403c856f0f86039424f82330f36168407a4233893e01e411987c301ca148c79485a10ade0bdc31f8bf30fa60b4c16b8b21159217148d58b69039a35ac39b8e588c7f1e0c1bac7c30e810bde2b7863d003a1f0c1ba87d305a60b5c59085c5159246ac17b43758dd63cac3958f1b0e1e1ffc3818b69173a1d5c5bc837508f239ba291c0e500f2127c2b787c30b421f0c07a84130f2e18fc0f2449f81ca29a2182c5c506090dde3e18ede81eb1f0c5fb92871e520dda04cc50b0f06148c3a08be11806026427380f5093d1d160d98220809b008402644138f86104a241c0e50d1d104e3e583778e861ae2119c56f0f86039413e8a89082608cc3cd85a1144d08ce2098a890f86039413e84830ade08cc2d087448467104c54487c301ca09f4241859f0b7a15bc13e8b210f860ddc16682d7168e2b2431f81e5076a0e8c5b485c516f2338c0e682331c9518fe2e1863e86ef15bc3e187cb06ee171478b8f1b15920bde5b481cd05ed104e54487c301ca09f42b7841314961e6c2cc8a26951303942de8a698d521a646f64a4b81ca05fc20980e500f239123a2c27d0f1248543e1852b03ca1d143e54a278f86289c5fb83f31e52468c35c8f2f05b9292655e83e124c928ce7788ca90f7110e621c8e2e91f3109447c8b9c894309f425048258d3215bc3cd8668809b0bcc12f882506aa04dc7af8853009a213a513cbf7250e2e72209c7c30f1248440aa827d0826485c778906b044128665508a4915b1187e30f8a19144e39822b1ceff0ac528b65fb8a670a7a2f8a3e9c7d306ee28b43f487d7180528b61bb87d317561f3c5d34a278d363a4a4f8c9f111c506ae29581ab0a6109d631782750cad287e5e38bcb0f8a2f2250cc6930d56398a30fc6af0c3e1a64736422b845643ba3a1c7bf0f720c4c3748742921b1f844864a119c924ab23b4d2830ed1108e23a842293eb1a5c93047b38bda48f2250c4a10f6526b612e89ac8fa309644fa43678df20d9a053c731014d0ce63e8833893df115c4f74a0f89fe428a14ec6c30539282631a8bc48f1f13fc3c74a038cb2292a3d9c1570f6526b634889ac93eb1a5c534435984ca0d621b3c6f106cd27ce2c191c893df007c645478f811e429a375c6eb0dee1e3a116c319065208b2464c2371c611a860df88c88b0f1a843de8ca68a5f069c0d9852e8ac725e496f8b1285630ac42b1858725e238da486c2bb1b35224e0bb8f6683cb2fcc4498bf483bf0bec0ef81e520350ac6158890d1c79161e2b985651c69158e2c385630ade390a3e5cbf717ea1f2c5ce48e186fe367a46fc0112491224e3e28bf68287050c6cf48639cb64ba23f3c49500351f564998fcd14591da6847919f1e011ae663786b917f21f9c5d046b98fc21f7c3ec8b9e8d6b2b6c3b48aca8c8b0fc43de45d3964a2bc41c08af88aa705d41c7455197462cd45fc87cb173d12de398921288730fe45ce4391891a112a1c4c38924850c461888d9e87130fc41f68682828737040a18d1486230c446e040e58b8a03921c1d201024d0df61c18a11191228121bbc7d31dfa2fcc3e88b9c857f287c5058377144d0a9615f82a507222d741be8b7684432eb41108b810faa1f645d7435795621e9c7c242bf87e60e2415242b19d4a391a11ac42b155908ae3b0836a81f70fdc2b88552809b21ac7d5804c81cb03ec0728d6282770fc489540e581f603946d785bd01f610e407d822b096e045c114813b008a36346e0807f046a095c12c8a8b1af2372c15392a5238a3c4c0cf8dc30aca0ac454f423580fe3b440228dc1046a1ad46e58edf1b7e26542bb8acb1e2616642a28892846b01fc2a88ed11b1a313465e8c490d7235e45478dc51b7e11840dc8d31188e312c6e08dc30ac22e24431886b0162219476c883710fe237c0298033006a08d46e586ab0ba508d6230805701e605fc1b987c3082e19141458235057e0d5c7c6464588c20114789864515120adc54f46b9854e2edc8e289f28aa33124470413b81f636346cf82651b8201145018d310276154407d8d9f1b1a12dc03f819f033227d435c83f90d6a372a2a8cd311b3e0e3c95285511af11ae64fe89ed05020a9c95289ef033e1ae2501c0fb189a312431490cc93e7244c87a816d0f7923fe022904500fd23863148e492199209e8198f1313f51ae615b89f48aa308c41aa82811e0229d2115c55101f612dc65e8dc5041e03ec6e086290d722f6c15782d5096e0114839829f1da201e403885e121ea352c1f887bd180a367c413901d028235e48668d3102fa05741aa8317045627ca411c3f90ade) (ReplayFast.packedGroup 6 0x92c0a880451c9218bc13b8f4b03820d7479880f7017b17942258f43085602f212acf4b203a126c84c825483fb112c7a181fc921f3d0c2618505024d242623e8cc6909716f402285c51095241e60285c320b9241613e877f0d9e0f348c7881491f31b3c2d148e18c5e2ee246dc02d11220c1406147cb8ebe1f2a3d8c7b11aa909ee70a80f104f5232e69d8d551a3e16ec6f247b58b861ed2091c1231e9522ce1cc86c51faa3cfa452c4a7098521460169001060a4754060484b862e0c5482547ed894e42923dad05d21990456078818f10b2216c42688330fda04523d8c0f11ba50b0e3d8846718220b0a3d8c6bf08ce3dbc2eb8c11097227fc33f87b520110b0e35f84670f620b0a3f6c0070fd91f9e24e89ae8637097c18d901706f6402a1a6c6bf0bae0d3434247cb8ec211da3cec03902ee4a4442847998a062efa3c2cb21141a2c1c6558b2a8ed704dc452475781ca19723a5c4ab25611d1623e8db88e2b0204383c47b1b711bae7c18d9c8dc32cdc9424699a4b63d0c7ee463f8dc2039436f463981024c3226cd1a71ba50e2679a842b13610db61c484d906d9174622291610fcd0a46190902e83db18d41488902836711a48d885c3036612c202fc1ed00bd13be03184ef1b2d166642591748a771e5c9404523827a3f7a290c45d08be399228cc0f109d514360ab916c89df018c8af44eb9c5633840748e0488931cbc224449f80523a84255814d011242c20e5c47b0395120e8a58aac88c715b496344538ada3e6a223c6a3058d07b640e83e51025018e0f6844700c602046dc42f7999e33dc0758cd084f703b46fe41ed888e326c23181ed0466118c0f68447193606bc8d884a308d21c746108c111f3d07b603f844700c607b413d869d11de37c213dc46303da245c2e08447198e37cc6b68d1f0b2e0bdc1058da905122f9413d41ed80c6111c2318c9b03da331c6f58df318ca1ab4109845f0b2e374c2b48eaf159222e41148833190e114a231c65d00c5114e6638deb1ba62b8468f444788f6018a209c6e70a750ede6de85971b650cce2b485711a990c3e7638f6c858727fc969427b95020bcc1874235a29609ea0d9c48d163d018e6e3806308a608d420982c300c6072c19981b31b3e09a46e28daf197a0edc1098473088d0cce0e5823508260b0c03181b31b3e09a46248dc51b96313465e8dbf0426165c6438d1501da120c14280ed0b2e084c1998463008a45ec489819b02da3b8c4b24483950227c44be41b39892372c62681b288c70a2c19dc213259645e211ac06308a6018c209811704520b0c19d8a810512072c6e28cbd1b9636fc8b584610469114e3518dc48873165c3c08906882701cc16143c3896a272c5f584e717a90e0e376912085f303a417c436d89ae2782161c07f00c60b0c0e591b109461c7461088ed1c923e7c0d742c380fe018c0f682c3235e37146d78dbf0d46115425a842b17750b0e0e5806303da372c6e286a31a963134476802908660e0c68a82c304d20cec1b686391b3d0b0e6df8daf096a352c6e28039005210cc16185c70786104c58d81dd00ca1c849228d3116f643da161cdbf1b5e12d46a58dc5007200a4219844d1ac63a8421c820d1a6211d427c842102ca13046e48a6300de0b0a1c1cdbf0ada36bc25a8dc50d46313407588d51a62491c98284c1217e131c7a189c10dda1bf41c180df0b92053c0de8b37082510e62268d63041a10846e48f7b0506236a210d12520d1104e98284c7062e037c3a381dd1652139c4be43c3962a2f540ee923e869f0f0c47041218242006a10ccbfd04310b8e09e892e80c71704031834f08ce31246e58c4d1b7e11f46e08bfd05c61a447ed8dc880c7018c03f434f869e018c0f68cbd1b5e36fc7bb926f1a290d3e03181ed197a36bc01b8d630a1a36fa15ac0eb1c1233aa031c5c1069e1a44031846d1b91018e0398daf03da0cec6df84b5069e1a446e48c4d1892352c2b6802908e2114c2cd8413260a018c58c8abf05060ad41538b44882711c4014803900d2166c89a91af1b7e3c144d843a381ba47621c4cbbb139613bc5f5434f80e617041a7436d84ba35e21a7c4710052072c21981ed11da08cc8d7847100523f1c2198039067e0cec4768dbf094616fc2da850b009617b41a7838907460db448488cb08260a241b98daf1b96313425a87810e062d9c5f6874b0ed5104e58684d716350db61b6891d09ae2d821d1cbc717d612d4231434f88e200a47e3843300720cfc19d88ed1b7e128c2df85b50e563c143818069069e148408187150ee20c9c0e28d4b1b5e15b425a8be316361494688828904820f1a1c4c8b3121e0db425a8dae86db2fac48e8b66867f069419f80688677099c6b14333808a18d47e283331ef60e2456f43339ee249447e282a7254a3d643d4904506d906be23480291d4e06bc48d430fa04e2bca17bc4071882105c9628bfc85c7165c62090df05122c8458682e309ba2c52171c59718820a2486f8b0d164213ac268897d1e0e2c6a16bc109014d075e0eb930683db07b46f2423388e200a421984a30b7e16d42e08c211c92217c10ccfa708ed07b623d8dc28367241462041afa2c211020d6c86b106e015a0d4c0cb1ef502662de809701321e6c0d4856b1b7d06a607280f50d26371204cc0e51b91025e2de80970f86168404b80e50f860bdc79482d7035a)) (q (ReplayFast.packedGroup 6 0x119c6088218859311fc07288ba84db05548ef4121a5d600ce0198121010232ea090c033024211fc072931e82430b5423c80331982303423d8cc70b7a331465f845b024232b46648079196203ac2c181010d2a1714659842d196a120445f886104da330c1c98f1d104a32bc66591e90efa1b3c3d08cb9025e0c22136c5bd1496058c0bb8c75195d048623d81210956303466385c50d8a15c2090c47b1662054c2558c0d198e0f4c2e185b711b63fe47a19078822b0534187404da1a61fb47f44033809a11fc072812100661c5201ac2f312dd00ce14f891302c601e472488ef008a11fc07282d50c360b2423d85751ba637946f580350202232c27e855302e611dc3188033005e171c10192e31f3e3ebc0488b55003612cc0ee81150fea12046f9868923ed045686a88b4806711fc072807905aa0b2446584fd1a3e23bc6f58d551ba615d43d8861b053e244c0b18e491ada00cc10786a9043a37cc097813d1b521e04947403592263924022802d09560c6c199847f01ca0c6c69d84ab005a23bc6f58d551ba615d43d881631c9201146b6802105960454419812f20ce22e44d88eed0a1a1fd4344916508a23ecc1f18df3217a20aa019c0790606120445c8833070e00cc01a88bf10c20a7c48981630cb211fc07882d300ae064c6188c2d042a42144c5826d13190cce2e385b908a23d0c77680dd0036427c89b8a5715610c6e25584fd029a0ea47eb8f7b21210c0e199924a85930a7c489816300f23924477847f01ca05dc869847b1ba635546f58d3b0b060b2468f801f02620452164c47f01ca35543f6879f1fd2419c6b6820f13e5044e4338ed9022509b636185a0824311fc3ab404d809a1c5403c85c5046e02046b08dbb1b6211742c180f10b7a36dc07cc69513c9025e52784b509e1013623c826d08f60b543c180f9024201e42e280f91c921e0c04b842d0ae204040268d571baa379c6b78d851bda348410782d31e3a28344188d3d1bea21943d0814f089e36aa04bc55f0ade1df41c98b82809b186c0268d4d1ba2345c6b2869501d22792026ce4908fe013427e847722120b242d0809724b22d3c8d289d517b2139c5f942c9809a392427e8477221247a4316861b085a1df436787a1025e0b2434a8669090222dc45c88bf107a20cc4308387000e0b4c6a08d0b1abe03c47c59195071a278a169c20f059645e40788d08859304bc30d8d6b1aa634746c08da701e20bcc12f830905920c4c20c822b0f8220548c7899d13260dec4c842c9860625bc4ce82d30592264c489898506f644bc88f865f16a50c2624089e3116e22fc76688610635013630d842d1c9211fc4e5804d04fa1e2449384770c5a442429585a10d9e10542e1830906261f041b8870d10290c263a38309102a40c41e2404d8d2a19a42168e4902b21e8402688250fe91e863be83931e211db654291ce8cd335446b480f113c915c62168e49008a00b425590930b8616dc827808b0036212c428442d9c9210064938f4a809b35c46c38d231a7e01346d643d38f1205547884291808a128c04984c3003610b454841219be237ac34a8de508be0b5403c8d550ae212044128df3117e218445c88ab106622f44698c6318be01146e983d30f6200bc0908057089608542d68a9b0cd2006c3d086650516244c0b182911f7e064c68f813d08021db4838478381f21e0a4ffc5ad13a51e0e27b847700f2392430d89ff073218ac88485c50d8a1b8c5138a4b02c605ec0bb87bb0f06440c2af8a6714c635bc6f68d21141e37d2533cd651ba2345c699820f01d204c410e4a6381e2298c34a8481117222fc41988610596063c69381311a15298e69c8d1d1bde31d47d0931a8f0713dc3c14a4b89ee11dc724804512263d942258a3f89721802513cd411a9a354c6848d59141f083c50647838972152c82787830a5528368bc91050fe927fe30d8e49008a37c46aa8deb0f62374c34a8583090222f445c88bf11a620cc455886100ae16b4332828b1226058c0bb818f1a76419c098879f1a3d0f4e6f88d6d1aaa37ac3d88dd30d2a0b2c2c18afc81f303e4233891b0baa39245fe8477152216f403c89171bca232c6aa83d30c761be43af88f39e8642dc26143d3922e16f468f80e90ae2119c54884b305be23cc0b18da9027a43ca07cc4670b7a01e448b827b02022a446e98d5508ba160c4d9858b0a9603e431b89b685230a4493d4121805e04842e38e49008a3d0c0df8ff908ee18ec37c87550eb2130c18b80dd0e8e18dc1e9891293cb2bf4165426d88f6377403c8d4f1b9a160c22e80f10b7a27946ed8481117e20e416585c51acd0486022829505be01e40de812104d927c62338c1113e1065e2c684f7212e43ac64f91df0a5612e40aa878d0aae440c0b881970fde1c9a4f8c467212e43ac2198011141e4022224c731089103e607c8df0812f1a2404b869525f5025e23f8de3012e37ba4f2cddf0d2a376a4e5cd531a724b3c6f144b78a6212dc7fc474b8b2e1df43a545198a3212024d8c45f0b0315d4240456fa5aa35442b78d588aeb374c2b48de48a3316042ba4387870e3b2468544eb9b3220946c941ff8a3213ac0768df883fb499c0228e49055a0c540ff81fc935f43a47a5492f8afa41ba3bac0450b8a18bc13b8f4b03823cc42f2844b0926130c28483170dd21dd43b083090cae3af41e2491d805a) (ReplayFast.packedGroup 6 0x7473c447b803a39ca23cc01d1c0d11b600e8e5088bf007473a445d803a36ba22dc01d191d113e00e8cec88930074729442d803a393220cc01d1cad0f4e00e8e248797007470043bd803a358a1dbc01d19050e9600e8d8c874700746e2439b803a313207ac79b01e90e1e49089f486f728cc5fd42d7a1da0b5a1bbc737069b083c02a914f0c110c2600e83bc8597204431f42919c923112040ca2f00ca24da02dc3ff1b7900ce3758d8a803b11e423d847f006601cc02d801d01ca020414882231bb90a4623d847f003a03946dc403f9eae00a401f8469088a1104236838309860e8c2d74223807e11a4224846d00524954536421982ee2adc7dd401d803a0c2410c401d803a088a10cc0811b76007604082cb04320c2414885c50b7a0c2c2e185b70c7a0074622903e861735846c58db702d635da184c0330b7a0a440148469007e43140fe421985961c1c0198291005211a401f90c5043217040fec1fd04950866019829100e6016c53691b1094612a4862803f08d200a4753891b0466086425f85af23c2176c00d9183092a040c8be831305590bfe0a7836507950a4631c8033005211a4148865d0b7a092a0b5c20d02d50a4632e803308d200fc22284b90522016c2248600859701d4019429180e600ca12ad0eb014d02d601680b508650806261849b040108de00f8fbd00ad07f648d85d11dc245f20cbc2af0452120a019c47b0065048635d84ee81f70ee41424033810200ca065c65115a100ce01980cb197500ce0198081019636e2019c47f01ca02040658dbb0102032c2de803308be36da019c033019616f423f81970b8a09540728081003a0abc0fe85c30b6e03ec60e8e4f0dbe31146da8d2f21263fe46898c410b7608da07dc0cb032e16f40fe8033055e1714114914b0d3a142c0408d611b3a36d413280fb104608dc1db847f08e604846d841fd8066171434e8081204607f212ac0810d3a07f66bb82f11ac1065e065863882d706e412c841c8197032c00e8cc70b8a11fc01982af00fe0b2c01993251c9216f40cb82ff008a11fc0fe891b052205aa0fec47f01ca11340fe828b2066410a0fec1fd04a90bfe29f8cb2859739247a58927264909560198cc5196632fc661820d0ad2320416041fd80661a743568d0083331ebc7c7868508ea10fc80f40cb80660abc23f807f033200cc1658309008a392400e82af03fa3d4c12a80cb005e495434c844d1bd6084c185857d05fe374c2ba8d1f236e1202185c0451ea6392400e8deb04260abc23f830b0c7e165c64381bf1226066c6e985751a3e03b44b041bf805e171c0228e490ce619bc22584771e8606fc7fc430b84260c24157847f09de1f0c76f84d915a90bfe255815305fd032e12a804503fa3d4c0cc803305960c2406582af08fe1444141914b04520c3c31f85970aea29f20fec19900660b2c184804501960abc23f830b0dba13bc3e18a33061e00bc76f8333125e07f2199cf1322f61f4a0fec47f055e1b742778309003a07f41f08deb04262862187c2af0a220a0c8a5822915010c2e0cc8e490196007401982af08ce246c2ea82551e9a17045fe8477050618ec3af86e90ea614bc1d28da906160a92165c033055e11fc03f82cb08fe00cc15791c504aa184c33d90a0859711fc01982af0332032c03f825509ee184c23b87590b5218ea12ac65d033317140cc80cb003a16f423c8033055e11fc03f847f01ca392412a82cb1bbd0956724803304aa0b2e1c9830e85233924884847709fa12a47fc82d30b5e0b2c2ef829112260c5c7a4430f808a05ac48d844b061e244c8198f13093614b2187cf43085e439c00d416b9c920b4c23f804500660abc2d782cb20661db40b542cb81ca3b8212ac2af140209546be81b91acd06662e2819884ab35f46ed82130839066623f80e5019600740cb868f032e00cc34e84791afa0bc46b3419788fe00cc15785bd0331032e01982cb04aa37ac109845f0d5a319400e830f0196374c5538d55032e0ccc2c0419780660abc23f91c5212e13dc875858d0c26065c151852b0ef61eea199cde5055e11fc36e834d1be10c3e12a865c819700cc157847f01950956165801d0c5e392423b89271c9200cc23f82af04aa26bc1874255806617148a583770666095423c8da304ca359a199c45f261d0956019847f01ca011419982550582220c23c88bd0a310dde31784771c9243a2199c69d0d5a37b212ac28b04aa244a187c07f01ca051c48e8774859723bc233801d066616f40198e4912362a446f8869d061e0ddc6f284791bba2ff448b82cb0022451c4658dd30aea310422e8481104a37ca1bbc1bd005e11021a6c82500c50cce4778033061e16f4184833308ba374a199c2af08fe17042338be5051235b448d8b0d04164a6c53c430f968600744f84309855e11fc34486af00c50c0e3bd8c9e85931df436788e0824315a455440f9853e01141a68912806700cc65b80f900660b22065c0450c6a0a9c7bd92a500fe032c31f92bc81f300cc07c85c5117503e6090803301f20dda169c39b1e9903e6169876f08f636642908d5d1b2e36546c78d93176215a407c848101da03c42758d0f1a8a1d2c6cd42d38ede11ec23f82d51b2e066602291c509ee11dc7b2844b09723924300416b91fe244c03f816b03420664148852c8597119c48d85d50866217c2df84a30433))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dc23080bd08ba11cc2f49162817b09dc0e085bd005a01147a589af1e6202f4125405591ae171402a40a1907a3b3405040058426032c002841c81970a3434b82130582107443f80091e75015645c8861077a015445d80730fea0e9422e82650416115c2de845d074a0e8c11484730d2e173453c9155019501561de86df00e61fd402a85bd074a05ac1d14055804222ec0a283a50cba099410580ed093a0bcc07e8843108221ac41a81cf001201542de84610745051672488bb00e628c41d287a11e9616f40a283a304520c4434b8461038643a435441c3841609940228561038621fc160828b104d070e13280b18416008441980b12376014a0a2c04500e605a447f8145048a1c82009cf7b0026070c1274363894e10ca127c635049d070e0e19012849f093c7b5828906c60d847fe40139ef618d421980131e060e0c1278f6b254e1422223c269088d2e060728a0c96f718a45ed90cc828703940a14adf8bae339c648442da29633d41068cd687ab2b7c2774235846a0f52135c8bb04d609a42164b7988fa36ca507ca0f1bb52dde59b8cc696eb11f47084b6988fa374a5b3c161194210945154adf96ba2b7a452c5bd219e129c8648399088700b423290cf0886458445245878d6e18a42de858696c34c148244a01893a020c2308a0096bb1a2435384ee82431f0c09042379eee11b209cc0ed027208da5aac01105ae036211bc49d046d2d4e37692c89693171c9318702968f083c1308ebe968b3ed482b4a838d3e2a0a5a1cac91dde2fca26cc4d90d56182259bc47d19812cd679f90ce965f121c5e641d388de3eb4373863303a64222595c6c10d012c3e66980ed1bfd2b8e5878aff161a2b8c3f09138902703943be85931ce1183e31486b70cfe2064409860f06921fca02dc05b1b15230615786e111812c9635e8ce520112c8e2308ff2964309a465c489189824c14973471b84ba1e8222fc45f041a11b21d4c7070d461252061c02d095604540a6808907523f5c8eb80c311221c6a4f5c4f70b1627aa356c56d0af21ab258fcc5718b23fa258dcc43188a3fa24a8c5850d71252e4a88949099a252a279c4b509e52c661308b8895fb03ac0788cac95f33b7c2c2873713ad0dde230869f06ed2bce5318c008dcf00b423786e695db008400f8d0a95c3083c10e434789560d1a373d08d0865104e00884128a0f1b9c23290cf0a0e30448454a27889a3d3451344f3887622b446284f295bf1a7c2864adb80ca00d255ec127025a3d9c8864ab78a1615e40b0818f07564792558c3a921552aae555848509122ed2555cbd9090e2eca553c9bf09122702545c1350f61104e23784330b6a16fc20984b109224b02544c9d70912278216bc2d716bd29c61958319020d29be281929723fd292652489b7090a2752524c689090e4ae2482cd370b1e34fa46bc1cb116d018e3448f2d00c5211624e8b3b108a14523a9c47d0ea50d36010834c837f03fc0df4415882a2412210c4550841088e476822287170e2c88742f784f60bda0ffc04b03fd0db6226836c8df70b3452446c78b2e1b1a283c6f90a0d0bfe3bb82fe80c70abc03146e1855e1b8204cc53501311bbe23a911086cf1bec1b346e78dde1b9a08ac8d7022914162828b5494d329c407246f180fa039235bc6b701c91a867aa86a083bf0b940ef435789523eba174c2e906ad1b1e3638c228a0f1bc42834a67805e4952531c7550f151b9e37386ed0dd23fa2525c47d1aa9229606f88a4945f11f46cb437b8f360dea50ac81b142a2072513ca2708c2115c73d4a2799f611546744a1988fa37ca507c47d1bd51b1623e8d6c8287072c36240fd828603f445d4a0d88fa22da501c0910f0d236e2518fa68cbf24f42438934856b236c15a865e85c703ac1714237810608da500c213046d27ce4be848712e526b622a89ac806b03ac01a49f188ca00bc2218b5f0b72123426189ef864e17945eb49e59b7a42b46f449cb84420a946d649b18b264bca4cec73714051b5e36b846f072926564ca8cbb08c236da4cac45708aa33121bbc02106ed180e34986029323264465b4993869e293a4c8cd8b1a1e3ddc6c9434f916220e44f7401d803a0d3a15ac01d05690c4600e8310828700740a14117803a045a092c01d0249261600e89949243007470c491d803a2dea3d2c01d0f4923f600e88fc91b7007470448cb803a3a5a45fc01d1d2522f600e8c76917700746cf48b9803a372245bc01d1b8d22d600e8c9290c300746df4851803a3232425c01d1c7520ae00e8c70904b007463c4823803a31f23fac01d19791fb600e8d4a8f63007469847a1803a35e23c1c01d1b951dd600e8e0c8edf007464e476d803a3252358c01d0d611d5e00e8e908ea70074678474b803a395238ac01d1ced1c3600e8e8a8e0f007474c46eb803a397236fc01d1b811b1600e8e828d5f007474346ad803a3a02354c01d1b851a7600e8e8e8d33007471b4695803a39f2347c01d1c0519ce00e8e0a8cd30074707465f803a333232ec01d1a2918e600e8c728c3700746fd45df803a3a322e8c01d1d0916ee00e8e9a8b07007472f4581803a388a2bac01d1c7915c600e8e348adf00747194569803a37da29fc01d1c35148600e8e208a33007470e450d803a3982278c01d1cfd13ae00e8e88897f007471c4495803a3a52241c01d1931120600e8e2688ff) (ReplayFast.packedGroup 6 0x7e412382ad038a03945e9866f05f6077476f8add10c201d43c183a30e6e0acc5948209241d0ace355869f1b2d08264f08b6d01362f7a0f4c7ed0f6204c432e40bf89ee11dc88d855d0b1619ec1e487ba801700a42198471236223b401c84c70016218405f819180ca1c9a064c7d3035d02fe3958edf0e2245a43c0852b253241947fc400ba362131c430800380e61fb48d88029086611c403a80730b421e048e981470192019403387c30abe23b405f81810306000c0d784ef00ba143c405866f0a861f52001c5c503d205940c8885910ae2134423909b256a002c001800708f211b422f8fd883d31db48498672830703ac7d186a8830301d403985a10f8622f429085190b0212d40c0856901d6269c4af8811041a13bc2e2853e830301d403985a10f8623b40ab9093144a204427740bf80e616843c091d30f6201d403985a1025e46c40148433028e03243e188ed02620e6c22e86a90cba410c25a8165017e13bc0c08a58828f01d41d240c9805210cc032806700ea01cc2d087810f860dcc238844d23620204405918f0e2213bc2e288790e8e03941658315055a12040a380eb019214e4159898c81930adc15e89548103019c285807500e602040c180c914ca139c52e40c9866e0f440c284030192209441188c9097e228441081e90412173c78c8ac08307019c03282b9139e252c4af89bd0e120f4415982bd13121d4c923408180ce019415c844d0a1601d4039877f0f5a136c4a5895d03060acc15e8081130e270428d86511f262ce226dc4db030a297a3d6c8c9096a1a623bfc2b9099e13344e7894b12ce1c241e882b3057a263c4f087538ca22ce433a8659139a271a15cc7530efe133c2668967057225fa3bfc77f09b62c5c15c8aba8eff257415c89748ea71d4c3bf84e715660ae4588477f958a0ae458e475392be0ae44bb448180ea01cc1848481119212fc1e987d110951d0e1d283ff0f051c8690590d88ba311542e846c980021a3e07288d6852f22e435482970f05181e68f847901ca016433445e98d3208bc2ef444f8002113c07287528bc70394000456193c61f144f0436d86da41345dd44e5a0da13945e384e7136d139627184e513c1150e28d847688f7083421040f58cb214d42b980f488ab330432c807700010f2e1e5847687671a341d9441d8d364b6a20ac68b22b90f2e4fc9036866b1be428083c9066a15521e4c50122e10e5e37e863b150d0e4670980e919e90bc634d82f086f721d46f94367913236e21b1c48915b10d4e1148235159e1d0c794928715962b343ee8a9e86231a6c91642cb8c5e09dc8c342719962352444c8d5284a7140c48c8a6e849f00b41b190c8849b43243d6839e848b1ea459341c38ca2122a0e0ca411552061c54c41b38ae609320d7c6dd09dd054637483668297442490841238cb21a5c00084871591000600086de81fb232c02c871480ab1fb445b822f117100060008861141a01e405e805500f20abc16a8075008a392407e87ed0cba2bf42bc849d027e052c0a8917d1d960a6c0914151917201d4080859b0d5226fc0848151223e276c3cd87830d9e1dfc57241518d5218dc489809905360b343c187c10a85052e03a8101008a058449d89370b3604240bb917d0f32032c80641238246168c2de89071eca0e445ab4123873239247dd8a950972241c3dd40fd80aa01e43f688b90af2048c2cd86a901fa052c41f8151223e16f420a8783130a3b7c1bd41518c6e246404c8475180a1e0a091ce49055e0b5428188b281fb22ec0a080750fea03c402286a90b7a1c8454d844b096603f40b183d881fb032c02287211226171414c90008197483409182de80ab01e402a80bd9172016422e405580f20154289815b00ea04043f6865d0fea2bf43d885791676211449d883b0ec623e443388e120323d7c3d0816306a60d543f8891311760b341e4405580f20abc16a805511720e6c02c845d11660abc16a90e880ab01e403a87ed0fea1ec43548579151603c40b285bd074611842e28ae10779014634c85df00a211ea023ce4904e2483416f81c107d205f418b80dd15220e5c023402584be0ef2000c6df10c2015450683a5019600943f6857900fe23b40d985bd0cba22e422e9155074603ac2e6869708aa02f43d0828d13ea3c3c4788001000e20f484040bd87460e6c2e28277038226bc1de859b041a274c7618ac6804b032c3f6807f0b7a22e41d185c5077a00940b587a0804b16f41d1839b0b86009401c8f550c5e09dc05e8253135e11743d88a8b21ee1aa2065ca0d074a1fb406580fd00fd051e33483cb08f21dd43e8868e81fb22ec1fb81410af222e40b0865d093a03ac0a390ed0b7a06cc2f183a308ba1a5c2e680fc828f24dc4318a22828b40ec50b40fd947628a41658a34819722ec3f681410af201fc45c85bd0746032c3d0816b01ef17141de40cb917216f41d1869707ee02f42e2845d077a11542e68265041a0b1c43d887f1102229c4618f7f20be181c26d8194817b2ef472485bd1e961b2428081ae80ab1b7c506805510c217141d280730fea22e41de820b017a197407b87a1142e21c441980ca81ef19740a387b11676210441a80cb8b7a45e41d140bd80e61fd41d283bd117202f43d0820b04b2008439d40bd82a201cc3fa83a5077a082c1cd8a31117218bc0a382770b7a07041ae83a30452)) (q (ReplayFast.packedGroup 6 0x8ac07287c300ea00ec033866f0cf613bc0bc8f7480cf01d4005831700e60c8c20f80e5065623b423b905709f613e47f4828920b2056400e403b80ea0c5c0398323083e039401c807102e6035c14281590e9e0072001c7c300160cac1938323005210cc23888ed00ea01cc43080670b1606bc2e2877d0b6e170c7fc8531016602040e280db01be00ec001815881670c5c0ab83050f4d02063e18029086611c403a80670b1606bc039800b0b8a0c5c3be832b11da16dc2e18ff90a621d1c430832323623c5405988bb083e05640b9803b246e0904032811b074a02041fb812504ca0ef2092cb091602139c4b8411b917601d40398d8b119211b423c826515b502ce3e18029086611c403a80670b1606bc039800b0efa0cac47685b70b863fe4298812f10c246c48f48102810312fc1e1869880cf1f0c005832b064e0c8c18b8029086611c44768075023a06bc27b926b0f1e14ac1819266801700a42198471236223b403a80730072002c1928081098e019c05987c3023606bc08ec77d1705046e8d88029086611c41908f19064a23b401c855305563ecc34384750b52445c29587810ef611440ac40b3805210cc2388edf00ce46c401c800b0102131c0c8886080cf00e401491b10016020403980670b410206190923b09ee47c40bd807108ee157415185a901b2131400d86f92002171431d406780ce46c4014843308e2002c1908f19062623b403a80730f861e04206858b23a602041f683f107d2047405981af0d0e2124097886102071fb422e83a30d5243dc3d840b386260c942e290930ca24be2040d1b10b16131c033878123a6002c20687c306e60c4c1908325005210cc23888ed00ea01cc01c838f10c206bc0a385c50b86424c113874703d2040c04084290902117c3d684b50302060c339406780160c4c1908029086611c48d8807500e600e4033811b0b16131c092838f035e17142e182270e8e02cc43083f30376194403282b908060c220ddc77d064a23b42db85c31ff214c41898029086611c43a3824d24c641240ac40b3862600a421984710236162c0338075007204941c781af0b861d1c47685b706421714113877d23623c6443081f901660f8403840b38b1602cc0dd842883f300a4219847100ce046c2c5812510c201d401c838f07a206ba0ddc45f1b15049608d858b00ce22ec8d88029086611c41908f1906260c94476807500e605d41f183ed07e20fa408e8805024a06bc34389030b5221241428159054a1c7c2284125900a0c1419b411d89de1df42e187471029046e3c18067805210cc238807500e61f0c21281250c7e3b7c1048b8b174e019443084e71355002e014843308e201d4039800b02361f0c21281250c7e3b7c1048b8b174e04740dd85a109ee294c033806508ee3d9455089ab174a139c2fb84f0837701d403987c3084a04940dd8ba6823b01d403987c3084a04945d38b8b023a06ee5ce84df10c1047603a80730f8610942d0854d09ee2884110411b801622ec8d888ed00ea01cc01c878303f206ec263817d09fa127c28282e9023617143be85b70b864164298811d16a20a948e3904e866f194440882a4823700e424f84fd00ea01cc0dd88bb005210cc23881af09de3dec287880504560a1429882a50236427c82c42e9807213f401488ed24b214b43b8877b023641941cd8702837700a42198471236223b40bb84f70b161b8c19a84770a5614b47b085a90ef6172438181bb011605620ddc0390036427c0dd82e902b107e63c18029086611c48d8803903f213dc5298f730b161b8c19a84770a5602fc2d4877b01b2172447b863a83f307e48d8845c83f346c42638783001622ec014843308e201d403981f906920cdc2018309097e1a641e181af09de4764405828500ce019415c4403917601d41fb83a4869301d403986eb07ee15ba19bc8bb005210cc03a833707ee160c2b684b514c2061403289c8866f22ec014843308e201d40398039061212fc34c83c3035e13bc8ed91d9069201c20fcc8bb005210cc23891b100ea01cc0fc8309097e15bc34c87ad078606bc20191db23b20cdc1428b02878703942e2884b07a60e0634b847a83f300a42198471236223b403a807303f2218420180e50b8a1df42db85c31ae60f440598f87101e107c1a283a3070212d42c185df08921a5c93f438197ce17341c083c30bbd0e062f785f3158902ce45d90751ff214c426684b517262e4405987f91e0a2e6454e865b0be622fa059cb97102a40c45b98481070202cc5ac44cd8b0613ac2ef86970b9a2e921e8c5c30b8a00a421984711022202c60483d089032e544d384e717090f46014843300ca01cc82b83d108ed100e238807500e600e40d784ef00e2143c405866f20ae11dc03283d1923a146c3ea41f983f221821a4c2850cea14da0fcc8bb00ea01cc19b81f90ada13ac0c8918f0e221d1c18a8f19124a17342ef80e523b213bc115828510020a9219bcf87083e0d2439341f9970e2e3c26684cf173e46644d4400b801607e4039878305fb1e048e9881f02f907e6014843308e246c43e18edf03f1082630f80e505661d5c353850c83f301d43e1863f00e626143f683a5074621842c287430d562fcc5d38bdf1f2a3b045f584cf13c1002e014843308e246c447680750072002c27b8a5300ca3d8c23b85a9017e0364262801b05fa) (ReplayFast.packedGroup 6 0xb43a3851302b617fc662424d88ca2a4424984fb202243220f3c0430d6e18a45ed8ed100f632c40f384fb09f216f42c38813219204bc6078c13182e306c87b8c1883cf010c03d8cb10b7a32bc65f8cc1198a32ec661813521ed010e31486b703ce0114021806d0b7a3c6434041e78de21adc5bd85c50b7a093418e81e72022306c1148a910f65093635b8b7b085e3d52123c79b154909060bb8ecb0c5e094a119c8931cb5088e0a7822a83fb140c0bb885483f31f0c3b2869f0e6e1d0457941d980ee119454881d9005e07140efca6705ad076611a8c06838b1194022802f03f906ee57c8d9a834335141d28077196e18f44d88ab11b3607fc0808d8f0b0a067414185c11dbe365434f873708c24a8c4f0419d9b1e0e9403b89790b121224242899112fa0114346869f1b323aec6ca41919c922d320c1c3ef0f79051e8d0837107d201c20a1c61d0451050656c8ad50f8a2b5a095c45519f904262be8ff6804f0bcc003802682070e542c4861d12c1001612e800481ef298c59740f5890e12245e040b9977612145f140afa34a46fc85440a3805a10ca050c021113621747f8403b8eca15fc35382e7146e0eec5fa402784be462a011c7f5000610ac3fa80030172000425484a3005228c445c8075074a0e6c4308023116e16f488485c503060e8c85083bd08ba1a5c10684210d51008e3fa8029146201d41d280b9000200ec001863d00460ef42e080af01461172011c63d14621fd403a83a50172000400181c7004602bc536845c80471fd401c8029000600ec0e3833f0c7a02e400084a9094628c41cd8075004e22ec0bf900909f6008c09781e905fe0d9414192271f4e01bc0954023946202e400087f50736000c2519009007200a401d81c7067e19740118075074a099c43080eb1172009c45d80a10172000401388bb0eee1fd4430803b0cba03ac51880030d5208cc2b6845d235e12d446a87b1029e0d949158939033a0f1a050c777074a1a4431e8a310736126485090970ebe0a0c3d083c5051a02841f98f7c81731fd407288ed0076000c32e8861073622dc05c86a90ada072c11184a3095211747ce84b520ae23543d840b981ca22dc3fa839b11da000c54681ca80771fd400184ab0d91009e3fa803b000601d436483bd243e009c0a380f70b8e170425580a3094612ac0bf865d0736218409e845d015e2a347ce9057020502be45b83a30d4621841cd817f0dba22e44d687a1212e06bc35487c30b4203d2051c039044611a40fe40699c92116a01fc3a504b61e8201dc0a3089e01a403a81c702860004072807506e60a24001803f235e05fc2cd803a80d300040bf81a10b461ebc0728029007201d400181c706e6050414481bb00d21c644028ee70f263f140848633262e19fc0ae85af015e0dfa034c0e5038e01d41b98289028600e491d817f0052000c0c884af038a05741c580b920c201a20e2c0391e824c5c3ce917d06d61bdc50941bb8f5e00e491d807506e6396c20f8f871022202419e83451f8a460c79a822b06fa05848d6815c8343000401c923b02fe00a403a800306e6068420f8f87068a01a62158068834305fc00080e500ea000c0e3837303761e4438c8ee70f521e4c0848a951242050c144815d057e281c0d0837e837705fc072807500060dcc0c881c506e605fc49081c702860a240ae81ba838b4c5c3ce904683770e2c5038a0b034302e40c5892a832301d400181c706e645640b0814305120e2a051c7f5000612ac051418380723d5472491572142413c2ea824a814701d41d28191038e01d41b981830512408c43080030932197409e82f301d6028c7d5885b08c61aa20c1c373038e000c8ac80750305064603a8373038e000c8ac82810307050c1b9817f0cba0e9443082f3006a0fdc4318aee830300b464b414182821b7a0a1c2650749001e074886910d6210441b9307000e0762092c56721b205942cc41218c7a2d7208dc003122601fc0d0929c81bf18d436840db8cba05343d840d78b0a48ca064cfab10b62e32059c69b0ccd023e2e38f9e80cb0e9438d88b68007000c0008b8100c9021e3d7812080cb000c02581430ba100ee43081cb1aaa1c5438686ad2181002e3b091a0800723b4014807500e646c4219847100160c5c191832b000618fc76f84270076171c2e285b91ff2021c23b8f9d0f1e0192043c31700ea01cc19184270c7e02043df85a101910206195832706460c5c935878f193e499a01dc31700ea01cc191842700523b7c31f83271e320cac476803b010213dc935847724ce091c0bc80df017d020603a88610c7e01cc3df85a10fa636f424a8d9b0d3a10641c085ba80770c5c03a80730646109c19388ed005200e4072803b23b201c480080df017e019627785a10f7a1f4a01dc32b064e0c5c06d90b520021bbc7bd4003a36200a4219847100160c9c78c832b06460c5c476800300760a9c7bd863500ca49ac32786870d021fec3fb80678e4e218201dc00301ca1f0c005832b064e0c8c18b8029086611c48d888ed00ea00e401d878123a62f4c27792b700ce020478183832002144414183710982019406d83c5102220343fe85630a6e1a52040c32b064e0c8c18b85c70b723fe423b866f0c663e74038808f23fa1a82033c71f1e2a16e40ef8ff91f2601c201dc00b062e00e401d80870f4d00ee00583230006))) (q (q (ReplayFast.packedGroup 6 0xc9c5be91c084db007465891dd0045060600e91151ee607f47f786b301b201ac0c0815884a3010c484415f8f960dc207ac0f502bd07960bb8a95211e1e620aeccc5197e32ec1c390688087010c2e28cb2808716f43fa815d0d9a079465c82cb196a010c6648cc500fa05ac65b415d84ee1fd40f281c71972332c660827f003a32c41cc826d0afe01f465b8229046a0ffc0ae8303091229f44fd8a9f04b20e841dd8cb50c5e094481283d70d690c0e6658cc500863324349830284ff1fd403e8ccb04ee330466185650fea010c664879b1466331434981c7045208d41b1835284ef1fd40218cc904be32dc3fa81e504ee1b346628cb902d6307465a427784fe097c65b81e51972332c18882770c8e32d485080b319850c460f28cb904be09fc65b87f50086091c3218cb119960ffc0e382350452428482b84771466330c65780b30f3615cc0d98165196a0d4c5528cad148a0d7428b8427095a0cf443c427f84be32dc3fa804304fe071c11482350607332c6628edf14fe32fa12fc07d0fe9091e03d87f48483498c3da41e58fea0794021c6f10085079603e8cc9198a302c606807b19620dcc0e38cb7045208d413283f70d2e079466182410d9a26bc1408a80848310940ae8a7683cb33146648cb70d2e08d4114807b0a6a097c65d85cd03ca1b346658a33084a091a0f2d15515a105763288cb70b7a010c13f81e5003a32c4181824102b909fe13f8d030d2e3412181c3ff1a8e340c1818d04848304bc326826d025505760f2815d0c9642820aec1e5003a0c4465880430b7a32dc09583451a0634141a0830314562d9c120815c868b0b9c2bf9185146d0c460f2801d1962010c2de8cb70b1204ac65f8cc519961aac39b83ff04da3b7c188426d803a32c409f826d19590c465d39185147909fe34d86ab1a01079666580430b7a32dc03d8cb107fe0c4467c8d010d561cdc51981e504fd0c4665b807b19620ffc02185bd0d3628cc0f2831119e633fc39b827f9dbe2e9a0f2cef5084a3ce413f83b90452050475a842d0b0a079424284e520560db21a0ccb702fe1094181c27704fe33740b58cda826b1d5476a404380861adc3148bdb181611dc09a858f14e61ebc3bc86550c1d04d6021801d196241f4657882d198204d42de8cc5197e18a435b8cb71dbe332c1ff86ab0e6e2e9c51e84250776461432b427386da46bc272426d825e04d47b48cae847f01ec65841a78d6e3f141538bb704ee3c945968a09002e4a92091c485024506962f6858f090a122481441a39d963d948be417190663f020b7c7af0d823e442d886850c6203642f3414989ee3d847f5848d21b9007603d801c807f12cc810401d807e00741a28073071e13dc2c68f4f08ee1d643dd832323e2003c02284c51e6a10cc295826d08e616f483f403f868a184c000401d84e60e040b7859125260d1403d837d0002218427b817100f208fc01f9023051209ac0d1801d231a052463f856302a645620a4c0d506823f9a00ec1a3070201ec0b78345000201e411f803f204609ac14488bb09ee05c42c88f79252600747f6915102920244181838a803b000400e8860834701ec0b78345000213dc2c88f790bf214ba01fc07b068a00042c8816f1ef200fc0d385f91e7900fe1a2807b000213dc0b8807902de08fc45d803f0b223de484783810502218400e81a3034a45640a98c7e834701e411f8381231a0d1403d8001117600fc14088610b22158c5989172803b007415281a30fde14a42b1423f82de0d1403d800106fa0e040aa8781082e45ac8e89197034a47bc1e683c7047e244a135c26b17c90ea66dc8cc71ada40e46f8438180f60df41c0848d02de1644949802f071e3de42e387ab075221b47f443a9891a036479a831f0082194a1c7c34500010e061be816f0b220d14039802f0b8a4a4c00084f71ef2171c23b87ab0b720da431d84b910da327a1bfc07d00010df60b78591068a446c03d800086d3170499443658c7e045c114832b15020ea46cd434580f60d1434743498e0213121a2cf4f0b1a20b427b8345008201140b784c51e6a1bb41368f230a550d160b79295068a13dc7e488f4868b01ec347433f854a0f1445d43378e1e1e2a195c7c3041218fc540411f87be0e8408f8f7b04550c96192848512c10c96195832512d50cae195833712d20cfc4b387e50fd225944ac86bd0bf10cfe19b89690c4a46a44b287eb12b10cde3ed87df12ce18944b2432b8f860cac4b487db0fc6259c77a895886570cac243896486571f943f589670ffe2562192c7c90f9e1f5c4b4896723522562190c04b063a03a40788e16863b2c3c72042e985d232fa184c477150e1404804430588ea3d141e4855c83db1b04153925103d90bfe657813119590ba687b8cba857f059439042b98c86079a151d0db08ca2a4472485c515ce011403e848b0b26404451985c30b6e16f477081e7205e3b7c1c989ef122618bc324864b062a0c8425b817d23a6109c78a83691395097e2de846500862a4412f84770c8601f43158ae700f61b544f7831523aa40ac2e18747196e0a8c2728cbe8547332434b8cc484bf010c2328ae700f611d40f3ce490b6e16f477089ef0bca1bd44898321219a05f2021c07b0d6e1bc43148ed117b6010c0f3804508ca2b9c23585c50bc22a441148493049a1424374875b1f8a40042618441062e) (ReplayFast.packedGroup 6 0x4b491b84c50022119c2e0843322b216d409a82a482bb1b5c28181771ec60b3c00e8015001e01140209319025a053c036815d02ca408c02a41658f9642840a7850302ee423c2ae84c50dfa16f431d415d9ef61afc5a2908f13ce10ca0acd17d053e0dfa08cc6f9072d03ee10781ac81eb118435192b881d7128c8018382815f4aec2c3409d81e22e3204dc5850e6e1aac07a40438e1e1d1a01ad1d3029e1e1c9318091217e1e52015c0350fea097c0218cc7196e32d412e815d195a026c0158ccb04a233042c989b1015e0d72015c043198e2cdc04d815d195a010c663825f196e00d465a825d01d600ac097824719620bfc1ff91d3197e040457e80fb12e225d41da809d12dd03ee07d83bf121500ae3fa809b0086331c12f8cb7006a32d412e802b1986302c60680eb023216540aa8a850a5a13e465f856b14163fa4141411981360574656803504be32dc0158cc319620ffc08c8caf21b205944338857247104666588043198e097c65b8cb504ba03ac8e9814f197e040457e892b01f624ca04dc15d195a010c663825f196e00d465a825d0056330c3fa82851972026c665876707f2056403d8cb1084a15cc09e88c11616149c582409b82b204646578cb9006a097c021828502ba32b46638cb5196e09740158cc30fea03ac2c9807b24b232c43bd83f7013615b465f409b81d6097c5898b051fc23c844bc809b15e105660218b76823332e401a825f00860a140ae8cad198e32dc65a825d0fea042c0418355026e04644298873047233243608769140a01ec0ac415d81d61fd486787f504a233040218cc704be32dc01a8cb504ba302c60680eb014605745588cc5199232bc351823f0b8e0e141038285197229543aa878d06aa1b0457d423f8056330c65f8cbb096a010c663825f196e32d412e8283045208d41c184c114f5081e1288cc10fea00d45588caf197e03ac0518a27197600ac6618c0b181a171c1c285b91ff232e429888cf02a632c20aec25f196e00ac66187f501d6433c0ae80a388de028a01ac043198e2cdc0218cc7006a1fd4075802b04be30346058cc3196e32b4867802d1e9a430c65d8cbf198a12d43518207070a055c11a82291122121c5614207806a32b47a6844d0fea32fc07590cf1976081c657802b198632e4467823e840f00d43fa80eb005613f47d48c0d181632b486780891eda3f5c09a90bf092d00d60218035059613f47d48cc7040e03ac12f8c0d196e0d0c59042cb806a1fd4015825f0596330c65b8b2104ce32cc2e09251198a27c465f8cc905d232ec427888f20d100d60218035198d0d0e8e98a03228d00d61b1891104be32dc66486910056330c3fa807b19620254075825f008632fc0808afd0ada2a9c524844d09c610cc5448011005e0d0c8a38cb319720a2401a43638fea01ec657802b1986025465882ff057e32fa1aeccaf04be32dc0158cc30fea03ac0218cc90d220ba4429884d11d6234c466835d16be1194573802f152201ec2e58f810c8212cc65886650cc61d8c91881b305161e5c2af8ccb1226205c06e925c86bb00ac6618cbb048e32c495a8cbe85d332bc0158cc30fea436411f40eb997e1fd4075823e8257147c23b40eb8056330c2b6817f01d604ac3fa8c0b04be12ac2518cad15fa04041748cbb08ca2a4425984c311aa0c5c1938caf142213f482b9267049223ca174c12b0fea03ac664802b198610d425a91af1392164c6658a330f362742095c0eb00862424095422586320ca41128626848b3cc41228ffc83031a9c91040eb8086331c0758b3682d73dec153848f11b22c92075c7f50056330c6058c0d0dfe1c4c5a284ab21c232fc66280af199646fc2b5873714720bfc11f40af8fea43846628caf0056330c8a9807b08ca32c417f82e880570074658802318160944660858900564b74015801d1962008c1288cc10b1242a48708cbf198a06046658af5234a161439b810115fa275a015c01d1962008c1288cc11816303402180eb005602bc8548755072e3fa2057c251198212ac0158cb501d6332412f8cb70596007465880230b82071465f8cc5135a32ea015cc0b04a23304606909701d6170487580eb181630340158fe904a2330400e8cb100461624021825f0db602bc27b83cb199633141658cb719921a4425c8cbf133a32ea015c01d1962008c1288cc121521d8c7f590eb01d60b2c12f8cb719921a4485084f71816303402187810ef62c847d3808102d6090c65f826d02b200ac8529049197626541a088a911d21902136c17725c105ae12f8cb7003a32c40118251198242a43c08cb907ee0b2c590858902d62c1c5808801090e2bdc65f416b84be32dc00e8cb10046094466090a90f0232e41fb82cb16421d8c7f5812f0086201c4018785162a2ca426f8cbe81d7097c65b8cc904a2330427b801d1962008c0218cb301d633140b58cb51f5209b485e90a884db09446608c0b181a425a075c25f196e0b2c6598267003a32c40118251198216246058c0d008609b466583ff218632b40808cbf01d616144d48979230a39a4141435b9dc22b9a1a9c6c124810d160ad810115fa24ea1a0c4b3098a036421d8397006223da188c1010607162485483c10ac5060600e8cb10046162436092bb1ee601bc0cc818113d50b2e0218cc684ff121c1ad891b1522451433589130a9e11da13bc3170646)) (q (ReplayFast.packedGroup 6 0x24d422b8db31a5e362c0648dbc828b01dc015811f020201f40ad85131a4a34246a78d451676210441a8b231aa611bc7ed82331269047e07880ed1a11013e027801d00ee0404015807d0076056c2898535010e11bc8ee85c1126a115c0688579068a122449e811f1a56343c6cd8d8b108a1f1c02284450a92250a08fc0770056047c6908df51a7a03260648b3a823f1a6c69189051ae2361c0a28b3a81a3355c6a28d431ab20bc46a04087803a01dc080802b00fa017449d85791a4a34246a28a011aa5017603b802b00fa163c2428489126a24f42308d951bda1a6c6f7404f803a01dc080802b00fa00ec0ad85131a9e36446ef8d7d040e0a34496804f23ba376c49782131251013e6ef8d7d051a24b46a78de10df60ffc499403b803a05dc1678503024e00c403b804f005604042598b55263204b40b087cb06c20eac06882070076346400f805d010e36cc22b90211fe101760188ddf024e3644226846f00ba029e34b8dda807701dc015801d059e049c018804f0202140c23b8b55263205840bb812d0f960d841d580d1040e15e401d8499093a343c69081770a063d8c16785a90c7616f43da85c51a3a2d5c57692af061500ee1678031009e2d5498c801d02c205dc281812d07560e841d787cb024e01dc0808477023e16a405389c5134a00ec553858f121903466848d4f1a8a12746a1815901a209640cac5c51a810566076811f92ea43b4053408782ee244c28184770062049c01e80870a060b3c0bb84130259021e1248177123600f448985db07cd0176018804f02ee29242af8a95079201742438465129e03640c38893135501764a389b7030e268c3fe8f1e809f140c23b81771f761574182858f21ae486201ec0450346246a01dc949137e061c4d24031803a049c83e803d00ee0174018804f007605dc28182ab054e11dc18280d9025a08ac48c9319010e04041d383ab06e6047c0d68fc9152a19e4337863121a60aa432c82cf0a6a12140ac85ed030a25f44a2898112f625bc4b8898307ba1c2c3a687e10f460cc419c88fd124625fc15e888712a60bd40e38620810f021c01541598a0600c47e48a95007a121403b801d02ee0aac153804f08ee0c1406c812d045624640809319074e0eac08f81ad0cf219bc31890d3007600ac0fe907d0cb2049c1678159030a065411481a5039203c41c841c992fa25144c089711306254c1ee874d0fc2452c3d24195838e3b7c110832112fa26044bd896f12e225fc2f8841a830b144401780a7086505660ac8edf04420c844d189b7121a26ea0acca4715fe06144b9404f8a06013c48d84851f922a52027c04508d6068a01dc03d00ee00ac00e823300620aac153803d00ee07f483e81270a0605dc00e84771f9219bc1828a9501b24c64096822b12320eac0688485020200ac4b98b0d03fe0bdc353831c8063438c0bb8071002a4c6401e8041001e244c02e801d006205840f291ad090a3cd42194031a43605dc03880152632047c097803d0062005c007805d00ee00ac0fe907d024e140c7b182cf003a24641af83ab075e0404683803b1f76157c10c851101a2087c76f92a1040a483c103801f009e20c441a88c71efe05640e4819504ba0ffc6c34219807a140c23b81770aba19dc7dd8489090a01dc00e921b00e2005498c811f122600ac0fe812715c60864119cd4d08ae352210cc101122600ac103897712fa25ec4b68971086e0adc6c5420781e24b5a043c0f101d22dd417b403b82ee00f40388041001e244c79a803b152a1214219403b82ee01c40208913098a1bb479a82cf0a063d8c90d835f1a0e005498c83a70756246401e811f025e00c402e807703fa41f4093801d0a9219b4245844d08de0404015874106a2081404380d1007609ec02b88351efe07266ee837b1b2d00ee90790711062231c0ac825d1afa00ec6c341599b22366c6c786f30afe127428a40d19c3e3552043c1010056158c0438d4d020200ac06880e903fe0c841c88e110d460b9a068c979128a061c4b840879c7e09ec75181c91d39017628182cf02ee16248bf90a112223eec3db8fc90c62486c1118148807b049c28181771ec60b3c00e803d168a021a01ed07d024e05dc00e805d074a00f43f68861116e0a2c153871b0746008c351821308c24b2c7e1403da0fa049c00e817700ba0a9c28182191ec60b3c0ac803d0b46094c50e8087800601fa01ec2ab003a021c35d873f0e7a42ec06884bb00fe3e7401484710cfe185c01e4159803a049c0bb805d054e140c10c88ef01b24c6409681ad05520aac7b182cf02b22a542d186bb102a17d47b3841f067a08cc0b08f35005a03020d6c3af2275056600e8503024e05dc7e4805c824f140c0bb801d00ea049c0ac8015008a0104096807d00020a7c10c84c50df2081c23986bf13ce0fac87181ac840f049c0ac8041008a007403e85030002086479a8a92835b05dc281812d1ec60b3c10d8abd06d505966de8def1ae240e46fa412780fa049c03a850302ee3d8c167816500e2244c00a800f08e604b485087cb086616a45469113212e18ea0b2c50302ee3d8c16782950536059488991e9045609b43da4165803a0a7c02a415d8c36347c1178668824f140c0bb8f63059e0574093914301221f2c804415d8dae05748be9207052a0a6c166814f11764acc28181771ec60b3c11580bf04da) (ReplayFast.packedGroup 6 0x246a07dc00700fa049c2d0925881cf1be4376878d075a2baa048c007053e1afc04880450bae244c9388edd0d090246157807d05aa0a7c35f899903ca010407284fd000e01d409380e701f61a142ec8091020e42bc90c8ffb098e168407e810108222dfc033410781221afc14f8007008213f409380e701f63f1403e918901fb16843e9878281231afc14f8007008213f409380e701f61a0c3198685133201f407282af05aa1c3c30b8f9d0f1a02440a78aeb1d8a0eb416e40fb911604ec90c40e78d7e0a7c0038127008201f44cc85a101cd03ce50f80f317a21f345e640f38f8e1f645e740e789fa0abc16a8fb08083049c03e8001008201f400382b10b3e0abc16a80e5053e1afc4cc81e50846039c3428fc50bb203ec20889c301e503ee00382af05aa3fec196840907be487409440f3800e01f41898411067a1e4445d822b0ba61e8413188b681cf001c1f287bc81c301646de404180fa010443040c7845e1c1a020c07d000e0ac42cf85ed055e0b5403a80010cb2039414f86bf13320794070906b018e039c89f804081cf001c03e800101ca0a7c35f80e1018e01d42cf82b1055e0b544cc81e520d603cc32c802b01e2039c41288230ae215d46aa876516962e8484281eb03de2b3430b8bf0808327544c589a9132e01044ec40c7866e1d440634041879e0e343f0804081e700ac19780f3020e26a4198899681c30abc03e82d500021afc14f899903ca039400382b10b3e01d407086b90fa62d4c89587510986295c3c587190e4d038603e800101ca001c357847d0e0d036e3d480c78c661a0a020c6b111f6240443b88a305260c34904400780fa001c01ac1a30001009623088b70f421fb41de8b1901e203ea003c07d006a218402084fd00f2049c15782d500ea00ac0618101018e009431e86cf0b8a001c0bb85250322052c8ac80510c0e22ec1718236804b01f403c803500a9001e03e82c923d2171445d8007004a1e82003c07d23d222ec2e282c9018e01d4061802b0cba1e841de8aed05e606e42de83a3041e001c0e740c780fa01e43f6403580f201f43f6807d00ea030c15a84fd08ee18c43198f7b00f2040415782d50d860a7c4cc8b4503ca0394020855f024e00ac43086a9116e19743d08035008a23bc48985530746058c17e8461117604f42918263043a216c10788ab077a16b45338fe9005e2d2421f8091003607744bd403589fa3dec3d080e5116e1aa443084770c622d1426383fd08ba00d41de84b5050e09844bb4041855e01f416a80410d860a7c4cc81e509fa01e4093810b00ea00ac0618b451f6211dc080852d0ef63e740979263098e0114477891302c61fb415a886101b61aa41d1856d1fbe11844d9885b043a10fc45589fe808301f403c84fd008247b402a405f8bd21c32020c07d09fa01e4093804100be40ac880805480bf01f40938079029a01040708a91089a1fb403e812700f213f40a6804101c2218415782d500be15b42f4870d0efa064492c405f80fa218403a802b01e2031c0b18079025e063c42d88ab00aa01f443084fd024e1b3c3be847724b218b424c92bf00bd038603a810110c200ac2638fcb00a203c42b689c9096a1172063c04100fa053c03a8079029a040443084fd024e0abc16a802b01c204b400a8f4302b23f2c02880c701e215b439689c9096a11fc117824101f9056615782d50c6e244c225829b05320b340ac85a481c340c4063863712260b7c14d889c818f218403a802b098e3f2c02880f10ada25344ed853d1391010603e814f117601d403c814d0202218427e812700560abc063831706460c9c0208173011a03840e4903104323f2c02884c101e215b437686f9097a25344ed89d3060e0dac0b38725132e0a547a582e11316057433081ef05de3bca10cc2af05aa18dc50882df11390816259850483cb0c5c19181731a0d07260b99236834701f4347417780d2016493a876e82c301a402c876e82b328549628fd2828b11644f440c9806e13ca053c0a713c225942fb89dc814f029c4b185ef12cd029e2f985fd13bd021e2e285bd04510176264895e80b7259c26f8960809f35141098d528077007401d815b0a2601dc03e802b0202047c064804f126e016c49d84dd0cbe24d423780871b22029c6ef405b926e01dc015858f090a122402e8935127a16f422b84cb09c616fc49c893f14c61524306894112862b9c3e38dbc809f032400e803b0a26056c03b81010056047c02790eb00fa05142c78485091224d449e845700b624fc26b893902b215147a541598e5225043ec906280b724d450e8615152224cc02d8232828b007401d851302b601dc080802b023e013c49d81451e960564344865f09d2134449f8a1d12710566064801d0076144c0ad8077020200ac08f807d127a122c23780871ccd051627f871d0961032600e803b0a26056c03b81010056047c0278f7b028a0d4c064893b0af216146f040c98912151c7e2404f803a01dc015811f020200ec0ad8513009e05140648d190af20d14242893508fa118422b8d1f1a3a2b7c68940c9803a00ec03b802b023e013c0a2810100fa056c28980c902b2376c230865f1b22376c015821312521a8c8f1822882b3007403b802b023e040401d815b0a2615e424e8345126e163c2428489237e24d449e893f08c234e46f787d91089032623791dd1fb6)))) (q (q (q (ReplayFast.packedGroup 6 0xac00b86bf0746083c361868900f21fb41d18861130a11840788609229e015a003c017002a001c3d888b7001a00d43618d2d0f061e84012845d0c6e01e40b180270fd9009600a8035116e01d41cd82af05aa10d40124035802a006603c8054801b01e41cd82af05aa00d400683850cb9003600b801500aa00d4006863702c61b0c3c187ed000e1ec403a802b026203a480c886710ae063c2c28860801b01d40158015002e015435f83a308ba116401b87ed04f2001c3d8839b055e0b5401783850cba07a400f80e9010600648388831107a003404f81b705d9006616c8017802e006403c80bd002a22dc1cd82af05aa01d4012c3fd0395005e00b87a1003201e405e886100ea00ac22e8015116e001c3d882af05aa0ef413081b900421fb407880371d9e3fc43548831106a3b340068f7f04760d54088810f1176063c2bc85850dbe2f4c3c14017803201e405e829f10c201d401587ed01e2117402c839b055e0b540038d2d1f9e00941de80df00423b3c00b8ff10d520a5c91d8071106a161410d81631efe064c0c783f325a22472013c91d11760fec3b382630266044c44a4025853e001c4378fcf14a2037a00cc01500f2015414f89130fda22dc00380750056218407880190f0616140128a1b0b42275434f83a30bae1914342402590c201e43f680190f06161403a802b01e2005402a829f122622dc1cd82af05aa03e41d189850d3e009c2a68fcf004a3b7c026810113c1009e5f98ee913a9006603c87ed00ea00ac43080f1002a015414f891302c622dc1178045000e1ec41cd82af05aa1f0c06d80190d520a5c3d780f902f2448c7ad87a1028e0e8c2f0847508c20094207821711ba247445d835522b621640c7855f203e066440d91f5133d006600a807900aa21841cd82af05aa001c29a80430b36009c00c8517094900660038079002a015414f89130a6a014443080270086166c06d839b055e0b5403a802b008e0064045875d1fd20b0c01283a280a30c5c84e404780ea005402a829f1226001c50d8046804f1fb401387b0808f0114016867102ae1d3c060404380ea01e400a8055053e244c00385351436218445b839b055e0b5402180470395010e14f8913000e05f492e831307e20a7440c881b0bae010a023c045062e0374756927106ae1fcc393401580f20052020d1810f81005615780e505aa02f400a87830082178c27b81910dc5010600a878301ca000416487a110c21aa436787ed000e1ec41cd85c5077a24c445d84a1004f19740f482be802b039415780bd0fda001c3d8839b11720b5400a86a90ae61e6c0d992810cba2334023884d0f4249f445d827d264e000200ac5bd002a05ec07287c3017a00041cc87bb214218ac003902302be1fb4430858500ea00ac07884f7008a0e8c4c2802705b62d3c323833f1e361544936844b0daa07dc2e291d512ce083c1de402781ca22e41d186930f8626143f688610b0a01d401580f10002428400a80bd004e1b5418a91d50e922782013c9850746011403a802b089617142a583bd041e2d0a00ac7c301ca0abc05e839b05aa244c31b829b059a005400090a1017e0e6431584b90f7616cc76f80e6802b1f0c048400780f20abc03e82d500ea02340658007002a030c013804107360ff2020c07d00a9009e03e87ed00fa1974020807d00ea00ac00f80e9074622dc22e83bd0f4200dc22c8b46802b001c03e80e50179001e065808d00fa00540208075022a001c3f685c50056197400f88bb07460ef43d0820f004d001e0228051053e45f4157807d05aa39240f2808d168a045427e80150082001c03a85a102023ec483f91a50986019a028c08d022a0104003807d00ea00ac36c80c702ba014409388610b42040402f856b01da2752065c08d09fa01f47bd80e101960152070c08d09fa3dec03e80bc811b01f401a401580fa01041d1801501ca22dc03a802b011a117422c803704de1e8403c87ed01c20ef40108b47039603a418d865c81c301f407081270d51038603e839b0816197403c87ed011a117403a802b003e42b4430408d802a09bc03e8079008201d401583a301c209e404640e181ca0094430408d802a01f407288b7000e1e0c03c87ed053e01148be86a90ae6244c0b182af05aa39240f2855300ea00ac205802f04064b8c32e8a1108220bec46f91fb0e2e4194900808d10ae211c0e58541026a2d14102408d8fda1e0c35485731c9245d475c86df025e0232048c6a90b420262046c5a1168a14b200ac07d002a05a402a807d002a05a41bf8127000e168491a401586fe053c3ca808d002a001c09384fd244e222c020807d00e201e416888610b42243c91a80c700be01442b58a2c80a31a9446586930ead010603c807d0122010436580548083024402080e100fa001c09385a100a2026402a40e1800e01f407085ba81cf04d411040c7800e01f42ba80c70b750106020846715210106020800700fa049c2d080e70d9618dc0b984c320561bb437c80fb0f1a053c10040e7824e3d0c003807d0b4201040738295053603f407d810709861bb437c91190082001c0a785bd0f19041e27e8173039206b43ca40fd9e8613f481581730392088c3ca40e7824e3d0c003807d0b4202440b08041055e0b540f28913098640ac0ba8eb101fa176c50885bd24b21be437680070f1a039c5a040fd88ce) (ReplayFast.packedGroup 6 0x3b3c22b87e71a3500fe8ee800b00ee00ac078800f041611bc0bf860d0c2200fc03d810112b6259c03384e3235e257203dc0070c22183423785c100ee1b4c11291dd001600ac07880110a1616d40bf802d014646bc03391d5016a02ac2f580bb03a605ac03689b480cf257c4ad84d712cd00fe00386110c1a11bc2e080770da608948ee8fb90f86002c01580f1001e082c008850b0b7e16d45489011004e00b405184a70dce110442f907b1e0e04d47d387cb1226259c4b4847712ae08f4382875b12a60d644b540279522002c03b802b01e205fc08082d712b6259c21884e312b9005e00885bd0b821b12008c00f0b7a16fc2da85c108de002c0bf8077005600446b28c331ada30bc6b380f11ff23d347d28477020235c435385851492115c6b0891b0c1a182c27283950862006442f4011801e11bc00580770056082c00b82670022028c8618dcd01e2019c0c08de10da647746ec8ecf1b6623bc48d8a911bbe1844783807c8023003c03b802b0416005c133846f001605fc103810100ce06040088dcd1bc2314c68c803b0da637647bb8db311de246c54882d71bbe1834218869109c90046005800f00ee00ac1058267040e019c0c0817f020200842378fa51bae004435e8fdb072a2792008c46f1f4a003c13385bd00221a9c013401188de3e9403b802b001e082c03380210b7e16d400582c707fe31b46358df51ff21cec23b8d8700323e9c219809f002236f424b8ff108ae00fa033c02110fa21fc02ec8652379005e00785bd08de002c0bf8077005637746e98f4d1f4a03c40808d1f1be616140818de51eee36e4477891b1be228cc308860b0839003e003846f001e366c00b8fa508fa3642007c0070b7a365c007804f88fa014a007c007001e3664003801708de3d3461d85bd0b7e16d42e0800b02fe01dc01586bd21c208942af81ff02023fe47bd82830a22067200bc0071335003e00385bd1b2e001c23785c10b7a013c0298f4d187616fc2da800b187e35746878ff9076611dc6c480170a22017400c883b0866219c008800f228e34ac80c81b302c6364c8bf807121fa0e5200bc007001617046ae846f009e014c7a68d0f076636242da85bf187630fc7fc84770cb21f0c0bf80171b2606cc69582c50341005e00385b50b7e30ec61f8ff908ee11bc7a6800b02fe01dc1ca8589002e363c08086190c16052413b830312363cd202ec007001617046ae846f0b7a013c0298f4d1a1e0ecc6c485b50b7e30ec61f8ff908ee01dc01580e902fe144400c84330022451c695813103663e5c6c981cd072a16246c781010c3218740484053800e3642027c0070b7a28ba005c07b0015010e89288988017001c03b802b1a8a002c226846f08ca10bc2158485090e354c0278d4d1a92010c6aa86a300a609c45278d571aa200d46ac8edf0e6e2d0c56a8bdf167a3d1c27089e080a701dc01588af116220a441c860900ae139c2768aaa8087001c6a48d4d0056013c6a98c29185617140438d41009244c46ab8a8f0c9e3b42005c007008601dc0158d451852353400585c10b6a16fc2de86bd1fb635046aa8d49046600841058267006e014c418882f10ca229c87f8a4f1a860e746a8400b800e01dc0158d4d008635146148c2b1aa6013c230806700ba011448d8a910bba172c7a1800b1aaa1a8c30288e5107245e4684802d166a006c78181db037a077470f8a788017001c02e8a91008a019c03b802b1a9a354c230804f0086351461585c5010e3b446a0824d0936002c95282591a85017600380770056019c6a88d4d1aa611846a28d49006e293c458805d10721a8c76981951aa9019e0038077005635346a98461009e010c6148c2b151e29cc6aa8edf1ab22a0c39b848917822abc2bb814314ce353a02ec077005635346a98461009e010c45788b1105220e430480570e661cdc0718d590d8229cc1394043800e01dc0158d451aae35340218d53009e1a5c230806700ba3522033c00700ee00ac6ab804300ce00b42198d4d1aa611846a28c2918560114548824b114a43e412a8d55000a350a021c0431a9e16f45254043800e01dc0158d571a8a30a46158f4d1a12040402180670b8216d42df8fa51a823fe46ac80d1041611dc00c8fa70866004424b84b301861a6c04f40c39a9a3524119834f2291027e48d91290c222592033c00700ee00ac684801f008604046a68c291856354c0278edb08c207646a4405da24a09c2024cee50e222a8c02e8067013e2ad2005c5c30b8a1194548891b1c92011453c86510c96070c23b85450936124c0f38f431d6640442ce891314821ed486484c300924a944ad867d00160c5c8008a970e8e006c086839f005a1ce44fb40bf805e39242328a9110da077a05ec7370c05013e003804e813f133c55f405ba29a016a048c96712b613a44b0408d9f8620bc453808b1b6a36ec2b686971491022e52788991bcd01f6348896480eb12a42518075182901e619a8f3f007501d600c812a80bb01744b0406789c21354559405d80ba257202fc37914e901664b084d312bd0156734803a80a3001c6cc8d8b1b2e10546ca4047800e08d2021c11f040e353201ac6c10f5e05bc036806f0ab2156c23a80d92239009e0039062804b1f1c2b040198952236a00bc58909ee0f2a00ac02f06d1001e03e8006801b1a2c0a24007802a006400383bd00ea)) (q (ReplayFast.packedGroup 6 0x34c6d992051bbd00ce0058077005603c40408b23105e229c41b882908c2084c2e285b9005e00240198c6118ca13646f98d830b2601d40a18b5f06ce37c2019c00b00ee00ac0788081164620bc4538837105220c44748461042600bc00486a30c0a18242e5873715ce04bc0198a4f013a034c6c380351afd027603b802b08c2002c0788b23105e229c01b8f5d042620dc41486a30c121cdc41888e9011636146fa8c6918ce425c85487630f024a3432040338b8a16e42e382911b7a35dc62180751ff214ac3b1878100661902002c00b00ee00ac0788081164620dc441883111d2118410985c50b72171c04e8d351a76309461386a304ba00147fc8641221634f43b18d3f0b263ec204ec00b00ee00ac0788081164620bc45388371052220c23082130b8a00bc004809d1bba1a8c12e80050c0a0b048858ddf0b960a2c6f08ae702de36cc5278dd8813b0274118800b00ee00ac0788081164620bc4538837105220c4426846104261714017800902fe02fc0ae80d702b22d7c09e415d8462097437084d90f0237ca0acc02f16be1d540058077005603c40408b23106e220c10985c50b7200240bf910b02b242847f5863b006a3b7c57a83111b5905666d287811bd104f652790d90522367462183851a2504be03b802b0b2616246f48a4f1b7902fe04e800b00ee00ac0788081164620bc42388371052220c41888e908c2084c004817f017e1a8c12e80050c820b1c302860922160fd42e58735139a2b9c06b90a9025e157c2c992811bd104be295853309f613e40978b1f21ee2c6a06bc42b095604044b980fb12b502fe0058077005603c40408b23106e20a4418883d08c2084c2e285b90b8e00246d48c6118ca13641c28ff91be6347c2c9801f123e420a04ec00b00ee00ac0788081164620d47bf8837110620c444b82130b8a0fdc223845304b646d496682c70abe1d8c344848b085637748548de4810302042e28009141d02062dc800b00ee00ac0048dd1010202bc05f8c5b1a3a31746db8da7003e3ddc7f88de3106a162419a8f7f220e42a47f58781025e02746f740bf801602041fb80af001601dc01580091ba203c42e285b90b8e00bc62d8d1d18ba36dc4ca801f027a3fe47bb8ff11bc620bc41a8589114e3dfc19a818d01ae3fa488381631bde1e3c2ab8035068102060048dd10b8a16e42e3802f001601dc0158f4d21b612ac62d8deb18ba11346db83851ff2369c1fb826902b2378c2c48af5215202fc19a8035026a239c0409049114e0d020acc0f1149e15b446788ad1a723dfc93b8f6c817f12ac86d8009017d053600490db1b6e12ac6e8800b00ee00ac7f890ad1062378c47480bf95ea42a401a87631bda1a4432040358b1e00d2057c009017e0712003c5c30b6e002c0bf8ff9072611dc8208ed10c8642a429582a3000d021e2e280870299001e03b8007001212142c484890b26256c05789651dbe4554569415780123924489835b1da220b4126414f801201dc015814f01220e0c4b384c109860114232891b064e0374038895b0b4e17941538b630bf60c3a0a7c009005e2d7c21983b103b6294424380a6829b12ac2db85c31ff241248274087a1b6053423b85a9010e12ac0048383217a42a4260414d89ee193a043c4ab1e9a4104242852a80bb008442c805d10b5001e00380868297001c0c24109800e0422090c0070241046e003811a8293001c1354147800e06ea0a2c00703b1050e00381ec827f001c195413b800e0d92099c0070565019600380648103001c0404131800e06ba096c00707a9004e00380128257001c4c84033800e00ca094c0072321049e00381f4823f001c2774117800e0822089c007045904460038888821f001c08b410d800e2cf2085c0071df1041e00386f28207001c6cd40fd800e499a07dc00703c103e6003840481e7001c471407f800e01fa071c007187903860038c3881bf001c6cb40db800e18fa068c007187d032e00386dc818f001c15640c3800e34aa05dc007084902d600382808157001c14440a3800e0a0a04fc007044d0246003822880fb001c6ae407b800e364a03cc0071b31019e0038d0e807f001c6c54017800e0e92008c0071b1d003e0038d94801300442de8b69000e003c03b802b002e082c008850b0b7a16d42e0846f001605fc0788009007e011448d8a910c22182c245859d007600b4051886d04aa0a0c28885af016e254a01fc009002216f450c80070022142c03b803f0076028c25385bf0b7a0024531800b005603c40078017041617042378067044a11f46308db906121b9c22b8fa70eb203cc1418511239a25ca033c4890c3a186407f80110a1600ec051800b0af216d403c872d0d6900fe2df80110a1616f40048a63001615e400780770056005c105802108de05fc2ce89e50916438430c861d14661ad2004c011001601dc0158017001e16f423785ed0f86477401f891b00ce126403d80950012115c3a240098af203c410580211f8205c4418882f106a216c43288a7118a226c27a82a103a2075413380091bca414c6dc407b80ce11bc00b803f123647747dc87c30022002c03b802b01e2003c105850b0b7a16fc0bf81010e8a12c47678457091e12446f28d1b027205c4133813f120a216c4b98ab71269019e2378017007e246c8ee800b00ee00ac07880110b7a05fc05181010e8a) (ReplayFast.packedGroup 6 0x34cc2448b7a80d71c74809839321a101562328a911e86246c0228009005a433c221844103f6493c952900080771194548800b02fe01dc01d8100807b11945488033001201dc015800522960244005807512b600ee78390ce8067009c0048077005600148a58091001605fc019803b1c92119454884b90c02313c03080f108c2256a01dc0330732009c0048077005600148a58091001605fc026803d01e200ec4ad807514e20184127403d9aca313c6288db122622a3c6ea403b890e1214215842f0066009c0048077005600148a58091001605fc024873101b200f48748601151e4104295878f1ae600ec02a8eb523ea254440e816480ab03048c780a6807b0c7c1a44033804e002403b802b000a452c048800b02fe00f40268055085e1214243806b00ae20bc453805b02020c944b286a30066374a02dc0770056002c00280090122452c0138485090e01ac215842f07060254018804901b2296c060895d231e016a018c0770012013401580052296002c0488027090a121c0358057106e220c41888e91aca36c46e9803704ce1a8c1a68641042200c2035c0f11aca36c46e9907704ce1a8c41b8ac9110649e202ac077001200f40268027005600148a58091001601540d28075005a3d3421990130b5601ac4ad80f1233901ae0678eb5016e01ac0e0407582fe00ac080820712b5015603b8009009a00ac002914b0122002c0bf85a71e32404c8ea843312b600b4103403d801201dc015800522960244005817f08ca246c01e85a7217a404c85490cf0a26056c08082071251009e0048077005600148a580910016374462d8c5d00aa36dc232891b1522169c03a80890972180409a8f031f02404c8548b35004d0226548891b008a37440788d6b0042316c8a5817f1bc63d0c04480811b0216bc39d801b1bda00b435b8b7b1a3a470c69c40898b4e0e0c7c090131d66259c4ae84e312b50206548891b008a18bc7a581e709364a9203ac4651236002462e8c5b000a35ac005817f04ca099c12c8da71bd636043178f4b14d6069c0f340558012317462d8dd1000a35ac005807700563b3c6f1805504ce09646f589af1b01015600480751b4e002c03b802b000a35ac0108dd11fe220c44328ecf1bc6115c0788c5d18b6452c048817f03a243fc6c08081020200ec02a895301ae0f048544081801201d46d3800b00ee00ac0028d6b004237447f888351efe3b3c6f180f1229602440bf80951ea20d1c6ed92890af221d46f782a10b1e2b2c8cc896080eb002c03b802b000a00246b580211ba23fc44188865107a03c462e8c5b04ca02840eb8ddb1a3a021c016814d1bd5013601589951ba211646d84005800a01dc0158081042617140e3800b001205fc6e986a3009a078c08680fb1e8e3c1403a8da102120fdc1348b0915de48bc4b8876705f101d62e280051ba631446278075070a466a03ac00b02fe01dc004804d021a3d1c07d80810b8a00146e986a3005602bc68b82071b62431c22c8dd524a235ec12e89f2809b17140028dd30102002c03b802b009a09741348d7b1b423fd492880af1a2e37548638db0809b02042e280051ba61a8c03b802b0426002c0bf804d07e60ffc1fb8dd71b4201d4242848715922a040c58187031207744b28a4313fa040403580a880eb3144627802f00ee00ac21980751b6211640218aad0d82375203ac5b9005e01140578b3506021f2c3aa83c5078e0774056404d8b8a00146e9807508ca0134057407580ee00ac0408213001617140028dd30d460b1c43f88c3106648bc6d8803708b241c402b86091a2e03bc018804d9e9a466a018c42b090a121c55c8ac9167e3c9c3914005810201dc01584610426002c0788b23106e20a401886050b962b9c00286090e6e20bc45385c5005e11f4019c077005611840048db91be600dc7ae8a4f1be200d46f240318062002c03b802b01e2020459188351efe001423082130b8a00bc00486970d461aac69d8df118c231946f981391342347c6f2804d006900c60058077005603c40408b23106a3dfc002889b0af220bc45384610b8a16e40178009011200cc524811100ea1a8c3558031022637cc6d4858f018a37940578a4f1b7102260058077005602040788b23106a3dfc002889b0b8a16e40bf810114e2018406291ca800b002c03b802b01e20204591882f114e16e42e3800902fe001404e91d501e60404030808908ca246c28385e481130184538920108ee04040628089005e00ac05f8b330f9618cc8579317011636ca05fc47714ae040452d930501aa09b47b48be90456090c7c4409d801201dc002803300ea044c0178111001600ac040846101e217142dc809d0abe1214524843301ea1a5c6ee83571be1027601980751e0a01dc004810d001600ac0788081164620dc4148461042600bc01886050c1229242e584df15ce0e242198487138100c6019807503b63c1404085c5005e1a2434b86a3091637c4232842b00620ec43934075810201dc0158461001603c410985c70012254c4ad8487090a10ac4b2895d0576016c77d89588067002c03b802b0102084c0788b23106e220c23085c5005e002412b80fb03ba442c4ad8487090a1194215896500921a5c35183b11be207f46f94005800a002c03b802b01e20204591882f114e20dc4148461042617140198ddd1afa1a8c30285cb15ce))) (q (q (ReplayFast.packedGroup 6 0x2200ac7630049000e0018014807f05b40da401380263b6a01ec063001100ee0908008806f1f0c08b4035808a4592019c0010ee900c6000865c805b000430d4027800220aa00bc0010c71004e1098009800a005a003c00500250006003845d001223bc000891700110086344812d0eae1a24099811e8013008400488d68043178c004c0170012004e0bf800e8013009c0098009000e01a401680730042043a016c013001212fc10990c50055009e00990c5002600242e2810e8027001c46480730c450026003806900261fb400e8073001212ac1698021029202448b580db1dbe047c08b898515a9004e016886d0026001c03487ed05a60084985874a804312ac0a98a85005a21b402285c7070a321c2dc8597200a12da009d0c5005600b498081c7009621b4058887f0122001c03484ab022a004c09f807f003a0b4c0a9811f1e0604ec09889ed0d1206a48b582c706de017c45d4013800e01a40098401212602d2009c4ab000e01a405580a30f3e004c14582a700c60b02009c913023601fc0cd8f0c800f001c008c7ed001f008c006c04b00fd002e07282571ee20192003c6c9086a0e6c0048f4d005a054c039801d08e62244003400985d60b948b740078b7e16d425581531ff214c48248134800b004c003800505aa002400580770056003c068803f00f600dc22c801101f203c42b69053012e22b424c88d1256a030c0108079207201f401785c50866037c345800d0516079424384c7017100860028011002601ec003803f001601dc01580370012003c22c9053115a234495a80c3116220e42b680f1012e126406480d105aa41dc02b812b00fa17f484a8a4916c2023a009c07700560014003803f0012003c0098079113222bc41488b108b200dc07180d101c20b54005801101e202f481c810300fa163c2e2833501be01447f4868b001a1e5c1ed811909fe010c0f58559152a08c42aa821502c6030c259828f010a0332009c00505aa03445478009001e001c005817f00ee00ac00880f1002610bc01a80210b122bd408081468043001400580770056004407880df0012003c003803f006e040c1bb807d0b8e1cdc76f845900a607e408380f68027002c03b802b000a004407882d501a22a3c06f8007007e00dc004800f08b2434c0bf8a7302063b7c39b8377137201f4080802f224d001e00282d5001201dc0158e4908ca003c0038013151e09fc53980111dbe037c08184611505004e2328a91004e0374815800505aa1194548891b0b4e001c013806f0062058c005807b0042014c2b3800900ee00ac5af90cf005e019c03e80471e06004c074917502960172018c49b1da1009e23280050042014c03d800712360b5400580770056244c5b1802701be17145bd80c3024a01540334027800a013c010c00700120014232800f1236169c72482d500ee4aec53381030122011c010891302ae2d8c0c180df1f0242f434f81408043119400392bb00122a4403780dd0c8a29a4018400788ca2a44259891b0b4e0014004800b00ee00ac4f78ee11226058c010802700f6110c03380e9000e00c607584c2804f119448d80091dc2244c005817f00ee169c2f291d5000a003c5488e4905aa00ac2a5801101e211840a289b321b615e4029402188ca2a44724800505aa28fc232891b00123b844898163000a2a44259800b02fe01dc015807b08860ae403382a301d2001e029810b07b100160048077005600148a5800b004e001c026803100ae20c441b882f10ca220c453803b007a016c0198d651ba6008413391410d46442c1608d7b087a01246eb403380ee00ac02d8037007a00ec0048007009a00148a5803100ae20bc45388371052220c41888650066009c5278de51ad21a8c010826722820ddc30282c11afe01246f4405b807a00ec03b8009000e013401580052296002c0188057106e20a4441883110ca009c6b08db90042099c8a086a322160b046bb86051b7a012614586350b962caa01ec03b00ee0024003804d005600148a5800b0062015c41788a70066009c0bf83a900920234045810100b63d345bc403b800e009c0028077005600ec01e80499aca36c48988dd4807b00ec2e180770012001c026802b000a452c005803100ae20bc4538033004e02440bf808d011604045388061154636d46dd8087013615b434b816502461b34556403b8b6e01dc0048007009a00ac002914b001600c402b882f108e00cc35b8629164e1e5c01d803d18ae30bc7678c42807b002c019800700ee0024026802b000a452c0188057105e211c31486b70b6e2c9c3cb803b0b0e1ea4768864f19ca170c0488b7b1ff209140248485049e01d201dced10d6e33942e185b7189e373c5bd8ff91a6622149404031800e00cc0138005001601dc015800901e2081c6b28c4f18a236c46e79077226220bc6ea8847006216dc04386b716f618a459388850a7634ca018c0770056009c003800b01e236c40028d6520ee20dc44191311baa03a4004804d2296374c01882670d4606040cb86c11bad001e0198005001601dc0158055040e00240028e4908ca2a4448d85a70066404402a806b0076009c03b802b2296001c7c0814e800f009c03b802b007a1184002803300aa345c6b280211b9e00ec2328a9120223924004914b0122002c0bf8081000e35ec6e6888504b21cec09289611baa) (ReplayFast.packedGroup 5 0x171c00e80070b8206fc010811f0f863b7c00f8f43003607744c28b28803f39242bd80350cf240b200bc0090b8e00bc00b80451c9221b4819801f1e26008c01a83571229008e00b891302da00242e080450b8e001400e8007019604c402083750665005e002801d009e00c4002800f0d523ddc22e400d803a003400b4013800a004c0074015804e22d47bb8850802717040258a668013013c0028031000a004c0078009002a082c9854015802a001400e80130076003c00483bd00b6099c022891b1522172c00f828b004a0b041d1887b1fb622348f388b8803f00740388f132066010a00ac013000a003c00483bd003a082c02d8467074601240228267089a03b401d8057004a20dc1458829206601c478986090336010c02c4013800e001445b400f808e014a006c0691eee1db2003c005000e011c01140078b7a003c002800701b61df472480ff001a165c49381910a55003e007801f000a00c2007c0070d6e001445c83a300261172003c0050022003c0728007183a00742e280090f061aa445c87a101660ef2007c0e5000e1e240078011003a10e40aa916b1882101c2cb86c7258613ec40c803f0f81003e00384170fda001c20b800e800f001c00280150fda00743544015800a16f41d1800100ba00ac2e285b70b8616f482c88bb01ca017c29a802d005201842cb8edf0a3a005437a839280531714000805d0b7a00b42db80e5001201248f080390052246c7aa84330946442488388611e0a195c05a8033069609cc0238697109500ce04f8127064e07cc0f88151012500b618c8329013e40f2015c05f00c600042de88bb01ca14d402e85c50856170c2db90590056165c00a878310c21cbc241876f260601a2015c009097e00b442583d300c20bcc34b804923c200ac5b585cd1191005607280090b2e21843c1803707f201ac00a82f3004e019c019401596ca2d6c5b68b6f00ca06c4273801480d700dc1db8d6b00cf3fe439b81ab174d01965ad8a4d16e10186030800880c716f445d80e50012463c2e28f051dbe165c030c4bf005a212c1e98697041a227a02fc5bd000a017c02e800901ca22ec04c878314620e6c45c80310fda47ac3d8876b010604dc3d08275077a029424c811c80bf00141d1405d833e1df4002805d017600743c180990d5101763be800501ca1dcc0cf85bd10c222ec8d2878300120fe401b87d3173a2e9c3dc85850e6e007425f405b80621aa44c9845c80ab3d942bd4053800a008e01187ec80a30c5418980c6809f0014430404b809611ca026c04b020901260258090805711a40154029805200aa023c073005500e601c802a8087037410040258676)) (q (ReplayFast.packedGroup 2 0x3400b801d000e000c2e085b91dc2032c098857b0f863d0c8d18edf00363f740de81290dca039a00ac009005e004c7aa800f000a218400685c70b7240b2009c06d002d002e0028009003a003c0058045009e0054009400b801200bc002800f1eaa002c0278013801a004a005c009005e3d54002800b002e) (q (ReplayFast.packedGroup 1 0x3d5400a80030946006402880fd0986013400d85c110c2001c01e800f0096032c57482728037170402a4003802a002401780131eaa003c002800b10c2) (ReplayFast.packedGroup 0 0x286c9000a0044004801d001e00140178001002e002c430800d0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29753 : (runProg 6 (evenMask 217) (s29753,get4 s29753 0) p29753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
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
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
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
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h38 h70 h71 h72 h98 h103 h108 h114
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s29753 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3301,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z982 91),Z5086,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1628,Z5869,Z1628,Z1628⟩,⟨Z2667,Z7207,Z2667,Z2667⟩⟩,⟨⟨Z406,Z3548,Z406,Z406⟩,⟨(R Z1142 u70 70),Z5323,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R (R Z2036 u8 8) u39 39),Z6350,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R Z2855 u103 103),Z7803,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R Z613 u108 108),Z3832,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1350,Z5455,Z1350,Z1350⟩,⟨(R u101 Z2316 101),Z6879,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z2944 121)⟩,⟨⟨Z778,Z4964,Z778,Z778⟩,⟨Z1507,Z5714,Z1507,Z1507⟩,⟨Z2452,(R (R Z6967 u6 6) u70 70),Z2452,Z2452⟩,Z3200⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1031,Z5136,Z1031,Z1031⟩,⟨Z1654,Z6022,Z1654,Z1654⟩,⟨(R u114 Z2688 114),Z7372,(R u114 Z2688 114),(R u114 Z2688 114)⟩⟩,⟨⟨Z481,Z3616,Z481,Z481⟩,⟨(R u71 Z1186 71),Z5369,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨(R Z2143 u34 34),(R Z6646 u108 108),(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨Z2871,(R Z7825 u108 108),Z2871,Z2871⟩⟩,⟨⟨Z656,Z3881,Z656,Z656⟩,⟨(R u91 Z1387 91),Z5490,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2365,(R (R Z6915 u6 6) u70 70),Z2365,Z2365⟩,(R u121 Z2982 121)⟩,⟨⟨(R u72 Z812 72),Z4998,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1529,Z5736,Z1529,Z1529⟩,⟨(R Z2486 u108 108),(R (R (R Z6985 u6 6) u70 70) u108 108),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3231⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3417,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1073,Z5198,Z1073,Z1073⟩,⟨Z1811,(R (R Z6058 u6 6) u70 70),Z1811,Z1811⟩,⟨(R (R Z2775 u50 50) u53 53),(R Z7473 u108 108),(R (R Z2775 u50 50) u53 53),(R (R Z2775 u50 50) u53 53)⟩⟩,⟨⟨Z509,Z3708,Z509,Z509⟩,⟨(R Z1224 u8 8),Z5392,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2217 u108 108),(R (R Z6725 u6 6) u70 70),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z2893⟩,⟨⟨Z687,Z4919,Z687,Z687⟩,⟨(R u91 Z1423 91),Z5549,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z6932 u6 6) u70 70),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u65 Z868 65),Z5025,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1546,Z5771,Z1546,Z1546⟩,⟨(R u114 (R u98 Z2583 98) 114),(R (R Z7010 u6 6) u70 70),(R u114 (R u98 Z2583 98) 114),(R u114 (R u98 Z2583 98) 114)⟩,Z3263⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3475,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1102,Z5285,Z1102,Z1102⟩,⟨Z1838,(R (R Z6090 u6 6) u70 70),Z1838,Z1838⟩,⟨Z2824,Z7663,Z2824,Z2824⟩⟩,⟨⟨Z560,Z3795,Z560,Z560⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5420,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2236,(R Z6822 u108 108),Z2236,Z2236⟩,Z2911⟩,⟨⟨(R Z723 u70 70),Z4945,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1481,Z5613,Z1481,Z1481⟩,⟨Z2436,(R (R Z6950 u6 6) u70 70),Z2436,Z2436⟩,(R u121 Z3150 121)⟩,⟨⟨(R u114 Z922 114),Z5051,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u91 Z1584 91),Z5813,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2639,(R (R Z7026 u6 6) u70 70),Z2639,Z2639⟩,Z3279⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3306,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z996,Z5094,Z996,Z996⟩,⟨Z1634,(R (R Z5879 u6 6) u70 70),Z1634,Z1634⟩,⟨(R Z2673 u50 50),(R Z7265 u108 108),(R Z2673 u50 50),(R Z2673 u50 50)⟩⟩,⟨⟨(R u65 Z437 65),Z3570,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1147 u70 70),Z5333,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u72 Z2057 72),Z6434,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2859,Z7808,Z2859,Z2859⟩⟩,⟨⟨(R Z617 u108 108),Z3859,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1357,Z5461,Z1357,Z1357⟩,⟨Z2325,(R (R Z6902 u6 6) u70 70),Z2325,Z2325⟩,(R u57 Z2952 57)⟩,⟨⟨Z793,Z4971,Z793,Z793⟩,⟨Z1511,Z5720,Z1511,Z1511⟩,⟨Z2463,(R (R Z6971 u6 6) u70 70),Z2463,Z2463⟩,Z3204⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3326,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1038,Z5143,Z1038,Z1038⟩,⟨Z1658,(R (R Z6042 u6 6) u70 70),Z1658,Z1658⟩,⟨(R u101 Z2729 101),Z7426,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z486,Z3644,Z486,Z486⟩,⟨(R u71 Z1193 71),Z5375,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u98 Z2160 98),Z6698,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2876,Z7838,Z2876,Z2876⟩⟩,⟨⟨(R Z668 u69 69),Z4905,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1391 91),Z5503,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2374,(R (R Z6919 u6 6) u70 70),Z2374,Z2374⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u72 Z818 72),Z5005,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1533,Z5748,Z1533,Z1533⟩,⟨(R u121 (R u114 Z2519 114) 121),(R (R Z6989 u6 6) u70 70),(R u121 (R u114 Z2519 114) 121),(R u121 (R u114 Z2519 114) 121)⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3433,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1083,Z5214,Z1083,Z1083⟩,⟨(R Z1815 u97 97),(R (R Z6070 u6 6) u70 70),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u114 Z2784 114),Z7482,(R u114 Z2784 114),(R u114 Z2784 114)⟩⟩,⟨⟨(R u27 Z518 27),Z3749,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u72 Z1230 72),Z5399,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2224,(R (R Z6729 u6 6) u70 70),Z2224,Z2224⟩,Z2897⟩,⟨⟨Z701,Z4928,Z701,Z701⟩,⟨(R u91 Z1427 91),Z5569,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2414,(R (R Z6937 u6 6) u70 70),Z2414,Z2414⟩,(R Z3103 u108 108)⟩,⟨⟨Z884,Z5029,Z884,Z884⟩,⟨Z1550,Z5784,Z1550,Z1550⟩,⟨(R u114 Z2589 114),(R (R Z7014 u6 6) u70 70),(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3267⟩⟩,⟨⟨⟨Z191,Z3493,Z191,Z191⟩,⟨Z1110,Z5297,Z1110,Z1110⟩,⟨(R u98 Z1848 98),(R (R Z6096 u6 6) u70 70),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2831 u39 39),Z7675,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z576,Z3811,Z576,Z576⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5427,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2240,Z6850,Z2240,Z2240⟩,(R u121 Z2931 121)⟩,⟨⟨(R u71 Z752 71),Z4950,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1494,Z5634,Z1494,Z1494⟩,⟨Z2440,(R (R Z6954 u6 6) u70 70),Z2440,Z2440⟩,Z3180⟩,⟨⟨Z936,Z5055,Z936,Z936⟩,⟨(R u91 Z1591 91),Z5829,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2645,(R (R Z7030 u6 6) u70 70),Z2645,Z2645⟩,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3310,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1007,Z5100,Z1007,Z1007⟩,⟨Z1643,Z5974,Z1643,Z1643⟩,⟨(R u114 Z2677 114),(R Z7272 u108 108),(R u114 Z2677 114),(R u114 Z2677 114)⟩⟩,⟨⟨(R u65 Z450 65),Z3579,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1171 u7 7),Z5342,(R Z1171 u7 7),(R Z1171 u7 7)⟩,⟨(R u121 Z2100 121),Z6594,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2863,Z7812,Z2863,Z2863⟩⟩,⟨⟨Z630,Z3866,Z630,Z630⟩,⟨(R u91 Z1378 91),Z5473,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2345,(R (R Z6906 u6 6) u70 70),Z2345,Z2345⟩,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R Z801 u8 8),Z4979,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1515,Z5727,Z1515,Z1515⟩,⟨Z2471,(R (R Z6976 u6 6) u70 70),Z2471,Z2471⟩,Z3208⟩⟩,⟨⟨⟨Z88,Z3352,Z88,Z88⟩,⟨Z1042,Z5153,Z1042,Z1042⟩,⟨(R u114 (R u98 Z1758 98) 114),(R (R Z6047 u6 6) u70 70),(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨(R u101 Z2738 101),Z7453,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z496,Z3651,Z496,Z496⟩,⟨Z1203,Z5380,Z1203,Z1203⟩,⟨(R Z2166 u108 108),(R (R Z6716 u6 6) u70 70),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z2884⟩,⟨⟨Z672,Z4909,Z672,Z672⟩,⟨(R u27 Z1395 27),Z5517,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2380 u102 102),(R (R Z6924 u6 6) u70 70),(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z822,Z5013,Z822,Z822⟩,⟨Z1537,Z5752,Z1537,Z1537⟩,⟨(R u121 Z2532 121),(R (R (R Z7002 u6 6) u70 70) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3246⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3446,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1092 u69 69),Z5228,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨Z1824,(R (R (R Z6076 u6 6) u70 70) u108 108),Z1824,Z1824⟩,⟨(R u114 Z2792 114),Z7531,(R u114 Z2792 114),(R u114 Z2792 114)⟩⟩,⟨⟨(R u91 Z544 91),Z3754,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u72 Z1237 72),Z5408,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2228,Z6790,Z2228,Z2228⟩,Z2901⟩,⟨⟨Z709,Z4934,Z709,Z709⟩,⟨Z1446,Z5596,Z1446,Z1446⟩,⟨Z2424,(R (R Z6941 u6 6) u70 70),Z2424,Z2424⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z905 u50 50),Z5035,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u27 Z1559 27),Z5788,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2619,(R (R (R Z7018 u6 6) u70 70) u108 108),Z2619,Z2619⟩,Z3271⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3521,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1125,Z5313,Z1125,Z1125⟩,⟨(R u98 Z1860 98),Z6202,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2837,(R Z7769 u108 108),Z2837,Z2837⟩⟩,⟨⟨Z583,Z3820,Z583,Z583⟩,⟨Z1321,Z5436,Z1321,Z1321⟩,⟨Z2245,Z6860,Z2245,Z2245⟩,(R u121 Z2935 121)⟩,⟨⟨Z760,Z4955,Z760,Z760⟩,⟨Z1499,Z5649,Z1499,Z1499⟩,⟨Z2444,(R (R Z6958 u6 6) u70 70),Z2444,Z2444⟩,Z3187⟩,⟨⟨(R u91 Z964 91),Z5075,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1598 91),Z5845,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2653,(R (R Z7034 u6 6) u70 70),Z2653,Z2653⟩,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3314,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1021,Z5117,Z1021,Z1021⟩,⟨Z1650,Z6010,Z1650,Z1650⟩,⟨(R u114 Z2684 114),Z7299,(R u114 Z2684 114),(R u114 Z2684 114)⟩⟩,⟨⟨Z472,Z3601,Z472,Z472⟩,⟨(R u71 Z1180 71),Z5363,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2117,Z6616,Z2117,Z2117⟩,⟨Z2867,Z7816,Z2867,Z2867⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3875,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1382 91),Z5481,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2358,(R (R Z6911 u6 6) u70 70),Z2358,Z2358⟩,(R u121 Z2978 121)⟩,⟨⟨(R u72 Z805 72),Z4986,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1519,Z5731,Z1519,Z1519⟩,⟨(R Z2482 u108 108),(R (R Z6980 u6 6) u70 70),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3214⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3359,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5175,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z6053 u6 6) u70 70),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u101 Z2746 101),Z7464,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z501,Z3691,Z501,Z501⟩,⟨Z1212,Z5386,Z1212,Z1212⟩,⟨Z2207,(R (R Z6720 u6 6) u70 70),Z2207,Z2207⟩,Z2889⟩,⟨⟨Z678,Z4913,Z678,Z678⟩,⟨(R u27 Z1401 27),Z5535,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,(R (R Z6928 u6 6) u70 70),Z2389,Z2389⟩,Z3074⟩,⟨⟨(R u1 Z836 1),Z5018,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1541,Z5763,Z1541,Z1541⟩,⟨(R u114 (R u98 Z2577 98) 114),(R (R Z7006 u6 6) u70 70),(R u114 (R u98 Z2577 98) 114),(R u114 (R u98 Z2577 98) 114)⟩,Z3258⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3470,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1096,Z5260,Z1096,Z1096⟩,⟨Z1828,(R (R Z6084 u6 6) u70 70),Z1828,Z1828⟩,⟨Z2806,(R Z7550 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z554 91),Z3767,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u72 Z1246 72),Z5414,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2232,Z6800,Z2232,Z2232⟩,Z2906⟩,⟨⟨(R Z718 u70 70),Z4941,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1469,Z5600,Z1469,Z1469⟩,⟨(R Z2432 u103 103),(R (R Z6945 u6 6) u70 70),(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z909 u50 50),Z5040,(R Z909 u50 50),(R Z909 u50 50)⟩,⟨(R u27 Z1570 27),Z5798,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2627,(R (R Z7022 u6 6) u70 70),Z2627,Z2627⟩,Z3275⟩⟩,⟨⟨⟨(R u72 (R u71 Z387 71) 72),Z3539,(R u72 (R u71 Z387 71) 72),(R u72 (R u71 Z387 71) 72)⟩,⟨Z1132,Z5317,Z1132,Z1132⟩,⟨(R u38 (R u37 Z1907 37) 38),Z6317,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2845,Z7774,Z2845,Z2845⟩⟩,⟨⟨Z593,Z3825,Z593,Z593⟩,⟨Z1331,Z5447,Z1331,Z1331⟩,⟨(R u101 Z2307 101),(R Z6867 u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z768 71),Z4959,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1503,Z5689,Z1503,Z1503⟩,⟨Z2448,(R (R Z6963 u6 6) u70 70),Z2448,Z2448⟩,Z3195⟩,⟨⟨(R u91 Z973 91),Z5079,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1621,Z5850,Z1621,Z1621⟩,⟨Z2657,Z7190,Z2657,Z2657⟩,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3303,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z985,Z5089,Z985,Z985⟩,⟨Z1629,Z5870,Z1629,Z1629⟩,⟨(R Z2668 u50 50),Z7219,(R Z2668 u50 50),(R Z2668 u50 50)⟩⟩,⟨⟨(R u1 Z411 1),Z3550,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1144 u70 70),Z5324,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2054,Z6370,Z2054,Z2054⟩,⟨(R Z2856 u103 103),Z7805,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R Z614 u108 108),Z3841,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1354,Z5456,Z1354,Z1354⟩,⟨(R u101 Z2317 101),Z6880,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z2945 121)⟩,⟨⟨Z780,Z4965,Z780,Z780⟩,⟨Z1508,Z5715,Z1508,Z1508⟩,⟨Z2453,(R (R Z6968 u6 6) u70 70),Z2453,Z2453⟩,Z3201⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3320,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1033,Z5139,Z1033,Z1033⟩,⟨Z1655,(R (R Z6034 u6 6) u70 70),Z1655,Z1655⟩,⟨(R u114 Z2689 114),Z7373,(R u114 Z2689 114),(R u114 Z2689 114)⟩⟩,⟨⟨Z482,Z3619,Z482,Z482⟩,⟨(R u71 Z1188 71),Z5370,(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨(R u98 Z2148 98),Z6658,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2872,(R Z7831 u108 108),Z2872,Z2872⟩⟩,⟨⟨Z660,Z3882,Z660,Z660⟩,⟨(R u91 Z1388 91),Z5491,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2367,(R (R Z6916 u6 6) u70 70),Z2367,Z2367⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u72 Z814 72),Z5002,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1530,Z5737,Z1530,Z1530⟩,⟨(R Z2487 u108 108),(R (R Z6986 u6 6) u70 70),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3232⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3418,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,Z5204,Z1077,Z1077⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z6066 u6 6) u70 70),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u114 Z2780 114),Z7474,(R u114 Z2780 114),(R u114 Z2780 114)⟩⟩,⟨⟨Z510,Z3727,Z510,Z510⟩,⟨(R Z1225 u8 8),Z5393,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2219 u108 108),(R (R Z6726 u6 6) u70 70),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z2894⟩,⟨⟨Z690,Z4920,Z690,Z690⟩,⟨(R u91 Z1424 91),Z5552,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z6933 u6 6) u70 70),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3100⟩,⟨⟨(R u65 Z875 65),Z5026,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1547,Z5779,Z1547,Z1547⟩,⟨(R u114 (R u98 Z2584 98) 114),(R (R Z7011 u6 6) u70 70),(R u114 (R u98 Z2584 98) 114),(R u114 (R u98 Z2584 98) 114)⟩,Z3264⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3488,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1104,Z5288,Z1104,Z1104⟩,⟨(R Z1841 u34 34),(R (R Z6091 u6 6) u70 70),(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨(R (R Z2827 u39 39) u53 53),Z7665,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z565,Z3799,Z565,Z565⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5421,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2237,Z6823,Z2237,Z2237⟩,(R u57 Z2917 57)⟩,⟨⟨Z724,Z4947,Z724,Z724⟩,⟨Z1482,Z5615,Z1482,Z1482⟩,⟨Z2437,(R (R Z6951 u6 6) u70 70),Z2437,Z2437⟩,Z3158⟩,⟨⟨(R u114 Z924 114),Z5052,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u91 Z1585 91),Z5819,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2641,(R (R Z7027 u6 6) u70 70),Z2641,Z2641⟩,Z3280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3307,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1001,Z5095,Z1001,Z1001⟩,⟨Z1635,(R (R Z5954 u6 6) u70 70),Z1635,Z1635⟩,⟨(R u114 Z2674 114),Z7267,(R u114 Z2674 114),(R u114 Z2674 114)⟩⟩,⟨⟨(R u65 Z441 65),Z3572,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1148,Z5336,Z1148,Z1148⟩,⟨(R (R Z2058 u102 102) u103 103),Z6462,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨Z2860,Z7809,Z2860,Z2860⟩⟩,⟨⟨Z618,Z3860,Z618,Z618⟩,⟨Z1358,Z5462,Z1358,Z1358⟩,⟨Z2329,(R (R Z6903 u6 6) u70 70),Z2329,Z2329⟩,(R u57 Z2953 57)⟩,⟨⟨Z796,Z4972,Z796,Z796⟩,⟨Z1512,Z5721,Z1512,Z1512⟩,⟨Z2464,(R (R Z6973 u6 6) u70 70),Z2464,Z2464⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3339,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1039,Z5144,Z1039,Z1039⟩,⟨(R u114 (R u98 Z1752 98) 114),(R (R Z6044 u6 6) u70 70),(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨(R u101 Z2732 101),(R Z7427 u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z489,Z3645,Z489,Z489⟩,⟨(R u71 Z1194 71),Z5377,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u98 Z2161 98),Z6710,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2877,Z7840,Z2877,Z2877⟩⟩,⟨⟨(R Z669 u69 69),Z4906,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1392 91),Z5504,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2376 u102 102),(R (R Z6920 u6 6) u70 70),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z819,Z5008,Z819,Z819⟩,⟨Z1534,Z5749,Z1534,Z1534⟩,⟨(R u121 (R u114 Z2523 114) 121),(R (R Z6990 u6 6) u70 70),(R u121 (R u114 Z2523 114) 121),(R u121 (R u114 Z2523 114) 121)⟩,Z3240⟩⟩,⟨⟨⟨Z141,Z3441,Z141,Z141⟩,⟨Z1086,Z5215,Z1086,Z1086⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6071 u6 6) u70 70),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u114 Z2786 114),Z7499,(R u114 Z2786 114),(R u114 Z2786 114)⟩⟩,⟨⟨(R u27 Z531 27),Z3750,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u72 Z1233 72),Z5400,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2225,(R (R Z6730 u6 6) u70 70),Z2225,Z2225⟩,Z2898⟩,⟨⟨Z703,Z4929,Z703,Z703⟩,⟨(R u91 Z1428 91),Z5570,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2415,(R (R Z6938 u6 6) u70 70),Z2415,Z2415⟩,Z3105⟩,⟨⟨Z888,Z5032,Z888,Z888⟩,⟨Z1551,Z5785,Z1551,Z1551⟩,⟨Z2594,(R (R Z7015 u6 6) u70 70),Z2594,Z2594⟩,Z3268⟩⟩,⟨⟨⟨(R u72 (R u71 Z331 71) 72),Z3495,(R u72 (R u71 Z331 71) 72),(R u72 (R u71 Z331 71) 72)⟩,⟨Z1113,Z5307,Z1113,Z1113⟩,⟨Z1850,(R (R Z6098 u6 6) u70 70),Z1850,Z1850⟩,⟨Z2833,Z7676,Z2833,Z2833⟩⟩,⟨⟨Z578,Z3816,Z578,Z578⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5428,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2241,(R Z6856 u108 108),Z2241,Z2241⟩,(R u121 Z2932 121)⟩,⟨⟨(R u71 Z755 71),Z4951,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1495,Z5643,Z1495,Z1495⟩,⟨Z2441,(R (R Z6955 u6 6) u70 70),Z2441,Z2441⟩,Z3181⟩,⟨⟨(R u27 Z941 27),Z5069,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1592 91),Z5832,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2646,(R (R Z7031 u6 6) u70 70),Z2646,Z2646⟩,Z3284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3311,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1008,Z5111,Z1008,Z1008⟩,⟨Z1646,Z5994,Z1646,Z1646⟩,⟨Z2678,(R Z7274 u108 108),Z2678,Z2678⟩⟩,⟨⟨Z455,Z3589,Z455,Z455⟩,⟨(R Z1173 u7 7),Z5348,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u121 Z2102 121),Z6610,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2864,Z7813,Z2864,Z2864⟩⟩,⟨⟨(R Z639 u5 5),Z3868,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1379 91),Z5474,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2348,(R (R Z6908 u6 6) u70 70),Z2348,Z2348⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z802 u8 8),Z4980,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1516,Z5728,Z1516,Z1516⟩,⟨Z2475,(R (R Z6977 u6 6) u70 70),Z2475,Z2475⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3353,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1044,Z5154,Z1044,Z1044⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R Z6048 u6 6) u70 70),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u101 Z2740 101),(R Z7461 u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z497,Z3658,Z497,Z497⟩,⟨Z1206,Z5382,Z1206,Z1206⟩,⟨Z2170,(R (R Z6717 u6 6) u70 70),Z2170,Z2170⟩,Z2886⟩,⟨⟨Z674,Z4910,Z674,Z674⟩,⟨(R u27 Z1397 27),Z5528,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2381 u102 102),(R (R (R Z6925 u6 6) u70 70) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3052⟩,⟨⟨(R u72 Z823 72),Z5014,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1538,Z5754,Z1538,Z1538⟩,⟨(R u114 Z2568 114),(R (R Z7003 u6 6) u70 70),(R u114 Z2568 114),(R u114 Z2568 114)⟩,Z3247⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3447,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1093 u69 69),Z5230,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨Z1825,(R (R Z6078 u6 6) u70 70),Z1825,Z1825⟩,⟨Z2794,Z7541,Z2794,Z2794⟩⟩,⟨⟨(R u91 Z546 91),Z3756,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u72 Z1241 72),Z5409,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2229,Z6792,Z2229,Z2229⟩,Z2902⟩,⟨⟨Z710,Z4937,Z710,Z710⟩,⟨Z1447,Z5597,Z1447,Z1447⟩,⟨Z2427,(R (R Z6942 u6 6) u70 70),Z2427,Z2427⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z906 u50 50),Z5037,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u27 Z1560 27),Z5789,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2621,(R (R (R Z7019 u6 6) u70 70) u108 108),Z2621,Z2621⟩,Z3272⟩⟩,⟨⟨⟨(R u72 (R u71 Z384 71) 72),Z3524,(R u72 (R u71 Z384 71) 72),(R u72 (R u71 Z384 71) 72)⟩,⟨Z1126,Z5314,Z1126,Z1126⟩,⟨(R Z1869 u108 108),Z6204,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2839,Z7771,Z2839,Z2839⟩⟩,⟨⟨Z585,Z3821,Z585,Z585⟩,⟨Z1324,Z5439,Z1324,Z1324⟩,⟨Z2248,(R Z6864 u108 108),Z2248,Z2248⟩,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z761 71),Z4956,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1500,Z5655,Z1500,Z1500⟩,⟨Z2445,(R (R Z6959 u6 6) u70 70),Z2445,Z2445⟩,Z3192⟩,⟨⟨(R u91 Z967 91),Z5076,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1606,Z5847,Z1606,Z1606⟩,⟨Z2654,(R (R Z7035 u6 6) u70 70),Z2654,Z2654⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3315,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1022,Z5125,Z1022,Z1022⟩,⟨Z1651,Z6014,Z1651,Z1651⟩,⟨(R u114 Z2685 114),Z7312,(R u114 Z2685 114),(R u114 Z2685 114)⟩⟩,⟨⟨Z475,Z3604,Z475,Z475⟩,⟨(R u71 Z1182 71),Z5364,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2121,Z6618,Z2121,Z2121⟩,⟨Z2868,Z7817,Z2868,Z2868⟩⟩,⟨⟨Z645,Z3876,Z645,Z645⟩,⟨(R u91 Z1383 91),Z5484,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2359,(R (R Z6912 u6 6) u70 70),Z2359,Z2359⟩,(R u121 Z2979 121)⟩,⟨⟨(R u72 Z808 72),Z4987,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1520,Z5733,Z1520,Z1520⟩,⟨(R Z2483 u108 108),(R (R Z6981 u6 6) u70 70),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3219⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3412,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1067 u5 5) u53 53),Z5183,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z6054 u6 6) u70 70),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2748,Z7466,Z2748,Z2748⟩⟩,⟨⟨Z506,Z3692,Z506,Z506⟩,⟨Z1216,Z5387,Z1216,Z1216⟩,⟨Z2209,(R (R Z6722 u6 6) u70 70),Z2209,Z2209⟩,Z2890⟩,⟨⟨Z681,Z4914,Z681,Z681⟩,⟨(R u27 Z1404 27),Z5543,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2392,(R (R Z6929 u6 6) u70 70),Z2392,Z2392⟩,Z3075⟩,⟨⟨(R u65 Z859 65),Z5019,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1542,Z5764,Z1542,Z1542⟩,⟨(R u114 Z2578 114),(R (R Z7007 u6 6) u70 70),(R u114 Z2578 114),(R u114 Z2578 114)⟩,Z3259⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3471,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1097,Z5275,Z1097,Z1097⟩,⟨Z1835,(R (R Z6086 u6 6) u70 70),Z1835,Z1835⟩,⟨Z2811,Z7555,Z2811,Z2811⟩⟩,⟨⟨(R u91 Z555 91),Z3789,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u72 Z1247 72),Z5415,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2233,Z6805,Z2233,Z2233⟩,Z2907⟩,⟨⟨(R Z719 u70 70),Z4942,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1470,Z5604,Z1470,Z1470⟩,⟨(R Z2433 u103 103),(R (R Z6946 u6 6) u70 70),(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u114 Z913 114),Z5041,(R u114 Z913 114),(R u114 Z913 114)⟩,⟨(R u27 Z1571 27),Z5799,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2630,(R (R Z7023 u6 6) u70 70),Z2630,Z2630⟩,Z3276⟩⟩,⟨⟨⟨(R u72 (R u71 Z388 71) 72),Z3545,(R u72 (R u71 Z388 71) 72),(R u72 (R u71 Z388 71) 72)⟩,⟨Z1134,Z5319,Z1134,Z1134⟩,⟨(R u38 (R u37 Z1908 37) 38),Z6318,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2847,Z7783,Z2847,Z2847⟩⟩,⟨⟨Z603,Z3826,Z603,Z603⟩,⟨Z1344,Z5450,Z1344,Z1344⟩,⟨(R u101 Z2310 101),Z6870,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z770 71),Z4961,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1504,Z5709,Z1504,Z1504⟩,⟨Z2449,(R (R (R Z6964 u6 6) u70 70) u108 108),Z2449,Z2449⟩,Z3196⟩,⟨⟨(R u91 Z977 91),Z5081,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1622,Z5851,Z1622,Z1622⟩,⟨Z2664,Z7194,Z2664,Z2664⟩,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3304,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z989,Z5090,Z989,Z989⟩,⟨Z1631,Z5871,Z1631,Z1631⟩,⟨(R Z2670 u50 50),(R Z7231 u108 108),(R Z2670 u50 50),(R Z2670 u50 50)⟩⟩,⟨⟨(R u1 Z417 1),Z3563,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1145 u70 70),Z5326,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u72 Z2055 72),Z6406,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R Z2857 u103 103),Z7806,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z615 u108 108),Z3854,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1355,Z5457,Z1355,Z1355⟩,⟨(R u101 Z2320 101),Z6883,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z783,Z4966,Z783,Z783⟩,⟨Z1509,Z5717,Z1509,Z1509⟩,⟨Z2454,(R (R Z6969 u6 6) u70 70),Z2454,Z2454⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3321,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1036,Z5140,Z1036,Z1036⟩,⟨Z1656,(R (R Z6038 u6 6) u70 70),Z1656,Z1656⟩,⟨Z2690,Z7403,Z2690,Z2690⟩⟩,⟨⟨Z484,Z3620,Z484,Z484⟩,⟨Z1189,Z5372,Z1189,Z1189⟩,⟨Z2150,Z6693,Z2150,Z2150⟩,⟨Z2873,Z7836,Z2873,Z2873⟩⟩,⟨⟨(R Z665 u69 69),Z3884,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1389 91),Z5492,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2368,(R (R Z6917 u6 6) u70 70),Z2368,Z2368⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z815,Z5003,Z815,Z815⟩,⟨Z1531,Z5743,Z1531,Z1531⟩,⟨(R (R (R Z2511 u33 33) u50 50) u53 53),(R (R Z6987 u6 6) u70 70),(R (R (R Z2511 u33 33) u50 50) u53 53),(R (R (R Z2511 u33 33) u50 50) u53 53)⟩,Z3233⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3420,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z5207,Z1079,Z1079⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6068 u6 6) u70 70),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2781,Z7477,Z2781,Z2781⟩⟩,⟨⟨Z511,Z3729,Z511,Z511⟩,⟨(R Z1226 u8 8),Z5394,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2220 u108 108),(R (R Z6727 u6 6) u70 70),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z2895⟩,⟨⟨Z698,Z4922,Z698,Z698⟩,⟨(R u91 Z1425 91),Z5559,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2409,(R (R Z6934 u6 6) u70 70),Z2409,Z2409⟩,(R Z3101 u108 108)⟩,⟨⟨Z878,Z5027,Z878,Z878⟩,⟨Z1548,Z5780,Z1548,Z1548⟩,⟨(R u114 (R u98 Z2586 98) 114),(R (R Z7012 u6 6) u70 70),(R u114 (R u98 Z2586 98) 114),(R u114 (R u98 Z2586 98) 114)⟩,Z3265⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3489,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1106,Z5289,Z1106,Z1106⟩,⟨(R u98 Z1845 98),(R (R Z6092 u6 6) u70 70),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z7669 u108 108),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z566,Z3800,Z566,Z566⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5424,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2238,Z6848,Z2238,Z2238⟩,(R u57 Z2929 57)⟩,⟨⟨Z728,Z4948,Z728,Z728⟩,⟨Z1483,Z5621,Z1483,Z1483⟩,⟨Z2438,(R (R (R Z6952 u6 6) u70 70) u108 108),Z2438,Z2438⟩,Z3172⟩,⟨⟨(R u114 Z929 114),Z5053,(R u114 Z929 114),(R u114 Z929 114)⟩,⟨(R u91 Z1586 91),Z5820,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2642,(R (R Z7028 u6 6) u70 70),Z2642,Z2642⟩,Z3281⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3308,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1002,Z5098,Z1002,Z1002⟩,⟨Z1636,(R (R Z5956 u6 6) u70 70),Z1636,Z1636⟩,⟨(R u114 Z2675 114),Z7268,(R u114 Z2675 114),(R u114 Z2675 114)⟩⟩,⟨⟨(R u65 Z443 65),Z3575,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1152,Z5340,Z1152,Z1152⟩,⟨(R u121 Z2093 121),Z6570,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2861,Z7810,Z2861,Z2861⟩⟩,⟨⟨Z621,Z3861,Z621,Z621⟩,⟨(R u27 Z1364 27),Z5469,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2341,(R (R Z6904 u6 6) u70 70),Z2341,Z2341⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z798 u8 8),Z4975,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1513,Z5722,Z1513,Z1513⟩,⟨Z2465,(R (R Z6974 u6 6) u70 70),Z2465,Z2465⟩,Z3206⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3341,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1040,Z5145,Z1040,Z1040⟩,⟨(R u98 Z1753 98),(R (R Z6045 u6 6) u70 70),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u101 Z2734 101),Z7432,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z492,Z3647,Z492,Z492⟩,⟨Z1196,Z5378,Z1196,Z1196⟩,⟨Z2162,(R (R Z6714 u6 6) u70 70),Z2162,Z2162⟩,Z2878⟩,⟨⟨(R Z670 u69 69),Z4907,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1393 91),Z5510,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2377 u102 102),(R (R Z6921 u6 6) u70 70),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u72 Z820 72),Z5010,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1535,Z5750,Z1535,Z1535⟩,⟨(R u121 Z2525 121),(R (R Z6991 u6 6) u70 70),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3241⟩⟩,⟨⟨⟨Z149,Z3443,Z149,Z149⟩,⟨(R Z1089 u69 69),Z5221,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨Z1818,(R (R Z6072 u6 6) u70 70),Z1818,Z1818⟩,⟨Z2788,Z7504,Z2788,Z2788⟩⟩,⟨⟨Z534,Z3752,Z534,Z534⟩,⟨(R u72 Z1235 72),Z5401,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2226,Z6756,Z2226,Z2226⟩,Z2899⟩,⟨⟨Z704,Z4930,Z704,Z704⟩,⟨(R u91 Z1429 91),Z5582,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2418,(R (R (R Z6939 u6 6) u70 70) u108 108),Z2418,Z2418⟩,(R u57 Z3106 57)⟩,⟨⟨Z894,Z5033,Z894,Z894⟩,⟨Z1552,Z5786,Z1552,Z1552⟩,⟨Z2600,(R (R (R Z7016 u6 6) u70 70) u108 108),Z2600,Z2600⟩,Z3269⟩⟩,⟨⟨⟨(R u72 (R u71 Z332 71) 72),Z3517,(R u72 (R u71 Z332 71) 72),(R u72 (R u71 Z332 71) 72)⟩,⟨Z1122,Z5308,Z1122,Z1122⟩,⟨Z1854,(R (R Z6100 u6 6) u70 70),Z1854,Z1854⟩,⟨Z2834,Z7683,Z2834,Z2834⟩⟩,⟨⟨Z580,Z3817,Z580,Z580⟩,⟨Z1307,Z5431,Z1307,Z1307⟩,⟨Z2242,Z6857,Z2242,Z2242⟩,(R u121 Z2933 121)⟩,⟨⟨(R u71 Z758 71),Z4952,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1496,Z5647,Z1496,Z1496⟩,⟨Z2442,(R (R Z6956 u6 6) u70 70),Z2442,Z2442⟩,Z3184⟩,⟨⟨(R u27 Z945 27),Z5073,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1596 91),Z5833,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2647,(R (R Z7032 u6 6) u70 70),Z2647,Z2647⟩,Z3290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3312,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1009,Z5115,Z1009,Z1009⟩,⟨Z1647,Z5998,Z1647,Z1647⟩,⟨Z2680,(R Z7275 u108 108),Z2680,Z2680⟩⟩,⟨⟨Z459,Z3598,Z459,Z459⟩,⟨(R u71 Z1177 71),Z5350,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨(R u121 Z2106 121),Z6612,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2865,Z7814,Z2865,Z2865⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3873,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1380 91),Z5477,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2352 u45 45),(R (R Z6909 u6 6) u70 70),(R Z2352 u45 45),(R Z2352 u45 45)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z803 u8 8),Z4981,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1517,Z5729,Z1517,Z1517⟩,⟨Z2476,(R (R Z6978 u6 6) u70 70),Z2476,Z2476⟩,Z3210⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3355,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1063 u5 5),Z5173,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1765,(R (R Z6050 u6 6) u70 70),Z1765,Z1765⟩,⟨(R u101 Z2742 101),Z7462,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z498,Z3689,Z498,Z498⟩,⟨Z1208,Z5383,Z1208,Z1208⟩,⟨Z2175,(R (R Z6718 u6 6) u70 70),Z2175,Z2175⟩,Z2887⟩,⟨⟨Z675,Z4911,Z675,Z675⟩,⟨(R u27 Z1398 27),Z5532,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,(R (R Z6926 u6 6) u70 70),Z2382,Z2382⟩,Z3066⟩,⟨⟨Z826,Z5016,Z826,Z826⟩,⟨Z1539,Z5757,Z1539,Z1539⟩,⟨(R u114 (R u98 Z2570 98) 114),(R (R Z7004 u6 6) u70 70),(R u114 (R u98 Z2570 98) 114),(R u114 (R u98 Z2570 98) 114)⟩,Z3251⟩⟩,⟨⟨⟨Z165,Z3449,Z165,Z165⟩,⟨(R Z1094 u69 69),Z5243,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z1826,(R (R Z6080 u6 6) u70 70),Z1826,Z1826⟩,⟨(R u114 Z2797 114),Z7543,(R u114 Z2797 114),(R u114 Z2797 114)⟩⟩,⟨⟨(R u91 Z548 91),Z3757,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u72 Z1243 72),Z5412,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2230,Z6798,Z2230,Z2230⟩,Z2903⟩,⟨⟨Z713,Z4938,Z713,Z713⟩,⟨Z1455,Z5598,Z1455,Z1455⟩,⟨(R Z2429 u103 103),(R (R Z6943 u6 6) u70 70),(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z907 u50 50),Z5038,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u27 Z1565 27),Z5792,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2623,(R (R (R Z7020 u6 6) u70 70) u108 108),Z2623,Z2623⟩,Z3273⟩⟩,⟨⟨⟨(R u72 (R u71 Z385 71) 72),Z3525,(R u72 (R u71 Z385 71) 72),(R u72 (R u71 Z385 71) 72)⟩,⟨Z1128,Z5315,Z1128,Z1128⟩,⟨(R u101 Z1901 101),(R Z6206 u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2841,Z7772,Z2841,Z2841⟩⟩,⟨⟨Z588,Z3823,Z588,Z588⟩,⟨Z1329,Z5441,Z1329,Z1329⟩,⟨Z2249,(R Z6865 u108 108),Z2249,Z2249⟩,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z764 71),Z4957,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1501,Z5659,Z1501,Z1501⟩,⟨Z2446,(R (R Z6960 u6 6) u70 70),Z2446,Z2446⟩,Z3193⟩,⟨⟨(R u91 Z970 91),Z5077,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1614,Z5848,Z1614,Z1614⟩,⟨Z2655,(R (R Z7036 u6 6) u70 70),Z2655,Z2655⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨Z35,Z3316,Z35,Z35⟩,⟨Z1026,Z5127,Z1026,Z1026⟩,⟨Z1652,Z6016,Z1652,Z1652⟩,⟨(R u114 Z2686 114),Z7362,(R u114 Z2686 114),(R u114 Z2686 114)⟩⟩,⟨⟨Z478,Z3613,Z478,Z478⟩,⟨Z1183,Z5365,Z1183,Z1183⟩,⟨Z2130,Z6624,Z2130,Z2130⟩,⟨Z2869,(R Z7820 u108 108),Z2869,Z2869⟩⟩,⟨⟨Z647,Z3879,Z647,Z647⟩,⟨(R u91 Z1384 91),Z5485,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2361,(R (R Z6913 u6 6) u70 70),Z2361,Z2361⟩,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z809,Z4989,Z809,Z809⟩,⟨Z1524,Z5734,Z1524,Z1524⟩,⟨(R Z2484 u108 108),(R (R Z6983 u6 6) u70 70),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3221⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3413,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1069,Z5187,Z1069,Z1069⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z6055 u6 6) u70 70),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2753,Z7467,Z2753,Z2753⟩⟩,⟨⟨Z507,Z3694,Z507,Z507⟩,⟨Z1219,Z5388,Z1219,Z1219⟩,⟨Z2211,(R (R Z6723 u6 6) u70 70),Z2211,Z2211⟩,Z2891⟩,⟨⟨Z683,Z4917,Z683,Z683⟩,⟨(R u91 Z1421 91),Z5544,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,(R (R Z6930 u6 6) u70 70),Z2401,Z2401⟩,Z3089⟩,⟨⟨(R u65 Z862 65),Z5021,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1543,Z5765,Z1543,Z1543⟩,⟨(R u114 (R u98 Z2579 98) 114),(R (R Z7008 u6 6) u70 70),(R u114 (R u98 Z2579 98) 114),(R u114 (R u98 Z2579 98) 114)⟩,Z3260⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3472,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1099,Z5277,Z1099,Z1099⟩,⟨Z1836,(R (R Z6088 u6 6) u70 70),Z1836,Z1836⟩,⟨Z2813,(R Z7660 u108 108),Z2813,Z2813⟩⟩,⟨⟨(R u91 Z557 91),Z3793,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1249,Z5416,Z1249,Z1249⟩,⟨Z2234,Z6817,Z2234,Z2234⟩,Z2908⟩,⟨⟨(R Z721 u70 70),Z4943,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1475,Z5606,Z1475,Z1475⟩,⟨(R Z2434 u103 103),(R (R Z6947 u6 6) u70 70),(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u114 Z916 114),Z5047,(R u114 Z916 114),(R u114 Z916 114)⟩,⟨(R u27 Z1572 27),Z5807,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2632,(R (R Z7024 u6 6) u70 70),Z2632,Z2632⟩,Z3277⟩⟩,⟨⟨⟨(R u72 (R u71 Z389 71) 72),Z3546,(R u72 (R u71 Z389 71) 72),(R u72 (R u71 Z389 71) 72)⟩,⟨Z1136,Z5320,Z1136,Z1136⟩,⟨(R u38 (R u37 Z1913 37) 38),Z6319,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2850,(R Z7798 u108 108),Z2850,Z2850⟩⟩,⟨⟨Z605,Z3829,Z605,Z605⟩,⟨Z1345,Z5452,Z1345,Z1345⟩,⟨(R u101 Z2311 101),Z6872,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z773,Z4962,Z773,Z773⟩,⟨Z1505,Z5710,Z1505,Z1505⟩,⟨Z2450,(R (R Z6965 u6 6) u70 70),Z2450,Z2450⟩,Z3198⟩,⟨⟨(R u91 Z979 91),Z5084,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1623,Z5852,Z1623,Z1623⟩,⟨Z2665,Z7199,Z2665,Z2665⟩,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3305,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z990,Z5091,Z990,Z990⟩,⟨Z1632,Z5872,Z1632,Z1632⟩,⟨Z2672,Z7257,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z434 65),Z3564,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1146 u70 70),Z5330,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u72 Z2056 72),Z6418,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R Z2858 u103 103),Z7807,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z616 u108 108),Z3858,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1356,Z5460,Z1356,Z1356⟩,⟨(R u101 Z2322 101),(R (R Z6901 u6 6) u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z787,Z4970,Z787,Z787⟩,⟨Z1510,Z5718,Z1510,Z1510⟩,⟨Z2455,(R (R Z6970 u6 6) u70 70),Z2455,Z2455⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3325,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1037,Z5141,Z1037,Z1037⟩,⟨Z1657,(R (R Z6040 u6 6) u70 70),Z1657,Z1657⟩,⟨Z2698,Z7415,Z2698,Z2698⟩⟩,⟨⟨Z485,Z3642,Z485,Z485⟩,⟨(R u71 Z1190 71),Z5374,(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨(R u98 Z2152 98),Z6694,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2874,Z7837,Z2874,Z2874⟩⟩,⟨⟨(R Z666 u69 69),Z3892,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1390 91),Z5493,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2371,(R (R Z6918 u6 6) u70 70),Z2371,Z2371⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u72 Z817 72),Z5004,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1532,Z5747,Z1532,Z1532⟩,⟨(R u121 (R u114 Z2516 114) 121),(R (R Z6988 u6 6) u70 70),(R u121 (R u114 Z2516 114) 121),(R u121 (R u114 Z2516 114) 121)⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3430,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1081,Z5212,Z1081,Z1081⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6069 u6 6) u70 70),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2783,Z7478,Z2783,Z2783⟩⟩,⟨⟨Z512,Z3743,Z512,Z512⟩,⟨(R Z1227 u8 8),Z5398,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2221 u108 108),(R (R Z6728 u6 6) u70 70),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z2896⟩,⟨⟨Z700,Z4927,Z700,Z700⟩,⟨(R u91 Z1426 91),Z5568,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2411,(R (R Z6935 u6 6) u70 70),Z2411,Z2411⟩,(R Z3102 u108 108)⟩,⟨⟨Z883,Z5028,Z883,Z883⟩,⟨Z1549,Z5783,Z1549,Z1549⟩,⟨(R u114 (R u98 Z2587 98) 114),(R (R Z7013 u6 6) u70 70),(R u114 (R u98 Z2587 98) 114),(R u114 (R u98 Z2587 98) 114)⟩,Z3266⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3491,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1108,Z5294,Z1108,Z1108⟩,⟨(R u98 Z1847 98),(R (R Z6094 u6 6) u70 70),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2830 u39 39) u53 53),Z7674,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z574,Z3810,Z574,Z574⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5426,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2239,(R Z6849 u108 108),Z2239,Z2239⟩,(R u121 Z2930 121)⟩,⟨⟨Z734,Z4949,Z734,Z734⟩,⟨Z1493,Z5628,Z1493,Z1493⟩,⟨Z2439,(R (R Z6953 u6 6) u70 70),Z2439,Z2439⟩,Z3173⟩,⟨⟨Z930,Z5054,Z930,Z930⟩,⟨(R u91 Z1590 91),Z5828,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2644,(R (R Z7029 u6 6) u70 70),Z2644,Z2644⟩,Z3282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3309,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,Z5099,Z1005,Z1005⟩,⟨Z1641,Z5966,Z1641,Z1641⟩,⟨(R u114 Z2676 114),Z7270,(R u114 Z2676 114),(R u114 Z2676 114)⟩⟩,⟨⟨(R u65 Z447 65),Z3577,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1169 u7 7),Z5341,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨(R u121 Z2096 121),Z6572,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2862,Z7811,Z2862,Z2862⟩⟩,⟨⟨Z624,Z3863,Z624,Z624⟩,⟨(R u27 Z1377 27),Z5471,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2342,(R (R Z6905 u6 6) u70 70),Z2342,Z2342⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z799 u8 8),Z4976,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1514,Z5725,Z1514,Z1514⟩,⟨Z2469,(R (R (R Z6975 u6 6) u70 70) u108 108),Z2469,Z2469⟩,Z3207⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3351,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1041,Z5148,Z1041,Z1041⟩,⟨(R u114 (R u98 Z1754 98) 114),(R (R Z6046 u6 6) u70 70),(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨(R u101 Z2736 101),Z7442,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z495,Z3649,Z495,Z495⟩,⟨Z1201,Z5379,Z1201,Z1201⟩,⟨(R u98 Z2163 98),(R (R Z6715 u6 6) u70 70),(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z2879⟩,⟨⟨Z671,Z4908,Z671,Z671⟩,⟨Z1394,Z5511,Z1394,Z1394⟩,⟨(R Z2379 u102 102),(R (R Z6923 u6 6) u70 70),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u72 Z821 72),Z5012,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1536,Z5751,Z1536,Z1536⟩,⟨(R u121 Z2529 121),(R (R Z7001 u6 6) u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3245⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3445,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1091 u69 69),Z5225,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨Z1823,(R (R (R Z6074 u6 6) u70 70) u108 108),Z1823,Z1823⟩,⟨(R u114 Z2790 114),Z7506,(R u114 Z2790 114),(R u114 Z2790 114)⟩⟩,⟨⟨(R u91 Z541 91),Z3753,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1236,Z5402,Z1236,Z1236⟩,⟨Z2227,Z6761,Z2227,Z2227⟩,Z2900⟩,⟨⟨Z707,Z4933,Z707,Z707⟩,⟨(R u91 Z1430 91),Z5587,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2421,(R (R Z6940 u6 6) u70 70),Z2421,Z2421⟩,(R u57 Z3118 57)⟩,⟨⟨Z904,Z5034,Z904,Z904⟩,⟨(R u27 Z1558 27),Z5787,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2604,(R (R (R Z7017 u6 6) u70 70) u108 108),Z2604,Z2604⟩,Z3270⟩⟩,⟨⟨⟨(R u72 (R u71 Z334 71) 72),Z3519,(R u72 (R u71 Z334 71) 72),(R u72 (R u71 Z334 71) 72)⟩,⟨Z1123,Z5309,Z1123,Z1123⟩,⟨(R u98 Z1856 98),Z6182,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2836,Z7721,Z2836,Z2836⟩⟩,⟨⟨Z582,Z3818,Z582,Z582⟩,⟨Z1319,Z5432,Z1319,Z1319⟩,⟨Z2243,Z6859,Z2243,Z2243⟩,(R u121 Z2934 121)⟩,⟨⟨(R u71 Z759 71),Z4953,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1498,Z5648,Z1498,Z1498⟩,⟨Z2443,(R (R Z6957 u6 6) u70 70),Z2443,Z2443⟩,Z3186⟩,⟨⟨(R u27 Z954 27),Z5074,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1597 91),Z5843,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2652,(R (R Z7033 u6 6) u70 70),Z2652,Z2652⟩,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3313,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1016,Z5116,Z1016,Z1016⟩,⟨Z1648,(R Z6002 u108 108),Z1648,Z1648⟩,⟨Z2682,(R Z7277 u108 108),Z2682,Z2682⟩⟩,⟨⟨Z471,Z3599,Z471,Z471⟩,⟨Z1178,Z5353,Z1178,Z1178⟩,⟨(R Z2112 u97 97),Z6614,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2866,Z7815,Z2866,Z2866⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3874,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1381 91),Z5478,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2356,(R (R (R Z6910 u6 6) u70 70) u108 108),Z2356,Z2356⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z804,Z4984,Z804,Z804⟩,⟨Z1518,Z5730,Z1518,Z1518⟩,⟨Z2477,(R (R Z6979 u6 6) u70 70),Z2477,Z2477⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3357,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5174,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1773,(R (R Z6052 u6 6) u70 70),Z1773,Z1773⟩,⟨(R u101 Z2745 101),Z7463,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z500,Z3690,Z500,Z500⟩,⟨Z1210,Z5385,Z1210,Z1210⟩,⟨Z2177,(R (R Z6719 u6 6) u70 70),Z2177,Z2177⟩,Z2888⟩,⟨⟨Z677,Z4912,Z677,Z677⟩,⟨(R u27 Z1400 27),Z5533,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,(R (R Z6927 u6 6) u70 70),Z2388,Z2388⟩,Z3069⟩,⟨⟨Z830,Z5017,Z830,Z830⟩,⟨Z1540,Z5761,Z1540,Z1540⟩,⟨(R u114 (R u98 Z2573 98) 114),(R (R Z7005 u6 6) u70 70),(R u114 (R u98 Z2573 98) 114),(R u114 (R u98 Z2573 98) 114)⟩,Z3257⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3469,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1095,Z5258,Z1095,Z1095⟩,⟨Z1827,(R (R Z6082 u6 6) u70 70),Z1827,Z1827⟩,⟨(R Z2803 u102 102),Z7545,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u91 Z550 91),Z3763,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u72 Z1244 72),Z5413,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2231,(R Z6799 u108 108),Z2231,Z2231⟩,Z2904⟩,⟨⟨Z716,Z4940,Z716,Z716⟩,⟨Z1461,Z5599,Z1461,Z1461⟩,⟨(R Z2430 u103 103),(R (R Z6944 u6 6) u70 70),(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z908 u50 50),Z5039,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u27 Z1566 27),Z5793,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2626,(R (R (R Z7021 u6 6) u70 70) u108 108),Z2626,Z2626⟩,Z3274⟩⟩,⟨⟨⟨(R u72 (R u71 Z386 71) 72),Z3536,(R u72 (R u71 Z386 71) 72),(R u72 (R u71 Z386 71) 72)⟩,⟨Z1130,Z5316,Z1130,Z1130⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6264,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2843,Z7773,Z2843,Z2843⟩⟩,⟨⟨Z592,Z3824,Z592,Z592⟩,⟨Z1330,Z5443,Z1330,Z1330⟩,⟨(R u101 Z2304 101),(R Z6866 u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z765 71),Z4958,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1502,Z5661,Z1502,Z1502⟩,⟨Z2447,(R (R Z6962 u6 6) u70 70),Z2447,Z2447⟩,Z3194⟩,⟨⟨(R u91 Z971 91),Z5078,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1620,Z5849,Z1620,Z1620⟩,⟨Z2656,Z7180,Z2656,Z2656⟩,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3317,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1030,Z5131,Z1030,Z1030⟩,⟨Z1653,Z6018,Z1653,Z1653⟩,⟨(R u114 Z2687 114),Z7371,(R u114 Z2687 114),(R u114 Z2687 114)⟩⟩,⟨⟨Z480,Z3614,Z480,Z480⟩,⟨(R u71 Z1184 71),Z5366,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R Z2139 u34 34),Z6626,(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨Z2870,(R Z7823 u108 108),Z2870,Z2870⟩⟩,⟨⟨Z654,Z3880,Z654,Z654⟩,⟨(R u91 Z1385 91),Z5487,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2362,(R (R Z6914 u6 6) u70 70),Z2362,Z2362⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u72 Z811 72),Z4992,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1526,Z5735,Z1526,Z1526⟩,⟨Z2485,(R (R Z6984 u6 6) u70 70),Z2485,Z2485⟩,Z3225⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3415,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1070,Z5189,Z1070,Z1070⟩,⟨Z1799,(R (R Z6056 u6 6) u70 70),Z1799,Z1799⟩,⟨(R u38 Z2767 38),(R Z7471 u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z508,Z3696,Z508,Z508⟩,⟨(R Z1222 u8 8),Z5390,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2214,(R (R (R Z6724 u6 6) u70 70) u108 108),Z2214,Z2214⟩,Z2892⟩,⟨⟨Z684,Z4918,Z684,Z684⟩,⟨(R u91 Z1422 91),Z5548,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2403 u39 39) u45 45),(R (R Z6931 u6 6) u70 70),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,Z3096⟩,⟨⟨(R u65 Z866 65),Z5022,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1544,Z5766,Z1544,Z1544⟩,⟨(R u114 (R u98 Z2581 98) 114),(R (R (R Z7009 u6 6) u70 70) u108 108),(R u114 (R u98 Z2581 98) 114),(R u114 (R u98 Z2581 98) 114)⟩,Z3262⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3473,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1100,Z5282,Z1100,Z1100⟩,⟨Z1837,(R (R Z6089 u6 6) u70 70),Z1837,Z1837⟩,⟨Z2815,Z7662,Z2815,Z2815⟩⟩,⟨⟨(R u91 Z558 91),Z3794,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1254,Z5417,Z1254,Z1254⟩,⟨Z2235,Z6821,Z2235,Z2235⟩,Z2910⟩,⟨⟨(R Z722 u70 70),Z4944,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1476,Z5610,Z1476,Z1476⟩,⟨Z2435,(R (R Z6948 u6 6) u70 70),Z2435,Z2435⟩,(R u121 Z3149 121)⟩,⟨⟨(R u114 Z918 114),Z5048,(R u114 Z918 114),(R u114 Z918 114)⟩,⟨(R u91 Z1580 91),Z5811,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2636,(R (R Z7025 u6 6) u70 70),Z2636,Z2636⟩,Z3278⟩⟩,⟨⟨⟨(R u72 (R Z405 u70 70) 72),Z3547,(R u72 (R Z405 u70 70) 72),(R u72 (R Z405 u70 70) 72)⟩,⟨Z1139,Z5322,Z1139,Z1139⟩,⟨Z2011,Z6334,Z2011,Z2011⟩,⟨(R Z2853 u103 103),(R Z7799 u108 108),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z612,Z3830,Z612,Z612⟩,⟨Z1347,Z5454,Z1347,Z1347⟩,⟨(R u101 Z2313 101),Z6874,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2943 121)⟩,⟨⟨Z777,Z4963,Z777,Z777⟩,⟨Z1506,Z5712,Z1506,Z1506⟩,⟨Z2451,(R (R Z6966 u6 6) u70 70),Z2451,Z2451⟩,Z3199⟩,⟨⟨(R u91 Z980 91),Z5085,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1626,Z5863,Z1626,Z1626⟩,⟨Z2666,Z7201,Z2666,Z2666⟩,Z3300⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29753 ok29753)
