import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s18145 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150359763266782461976) (lf 57349) (lf 57349)) (node (lf 35737416622125) (lf 122055723565076) (lf 35737416622125) (lf 35737416622125)) (lf 1135028616763703452) (lf 3227907)) (node (node (lf 25840603750407) (lf 1116978477548503068) (lf 25840603750407) (lf 25840603750407)) (node (lf 1414197357364871227) (lf 140753461313646) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 66527500754985) (lf 3227975)) (node (node (lf 84122707067016) (lf 6862999537914772619308) (lf 84122707067016) (lf 84122707067016)) (lf 12819325087) (lf 2105581) (lf 107212585041944)) (node (node (lf 10773348927599370633250) (lf 81372987424776) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 5839167571) (lf 17114816699) (lf 1026927929504596020))) (node (node (node (lf 873787397950718084) (lf 9298275989428408090648) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1450157) (lf 96767358402586) (lf 1450157) (lf 1450157)) (lf 70925010329693) (lf 3326221)) (node (node (lf 10403094675) (lf 9298185919634883772444) (lf 10403094675) (lf 10403094675)) (node (lf 35738221977645) (lf 107764756545596) (lf 35738221977645) (lf 35738221977645)) (lf 1925227) (lf 3514795)) (node (node (lf 981886983952621714) (lf 1144009971320029230) (lf 981886983952621714) (lf 981886983952621714)) (lf 141300197744829) (lf 2056403) (lf 1135014318951071772)) (node (node (lf 7046832169) (lf 81373255860236) (lf 7046832169) (lf 7046832169)) (lf 121510330671253) (lf 139105067180221) (lf 107215269396544))) (node (node (node (lf 1105927) (lf 756690505747988508) (lf 1105927) (lf 1105927)) (node (lf 516135) (lf 120958896275516) (lf 516135) (lf 516135)) (lf 64328745918533) (lf 3195173)) (node (node (lf 99516071190661) (lf 86867861635102) (lf 99516071190661) (lf 99516071190661)) (node (lf 139100906021037) (lf 140750642741316) (lf 139100906021037) (lf 139100906021037)) (lf 1639378441399517284) (lf 3359091)) (node (node (lf 121506572230797) (lf 9298276008120105762874) (lf 121506572230797) (lf 121506572230797)) (lf 11953868501719538221060) (lf 16712114389) (lf 107213658587176)) (node (node (lf 128655344124076) (lf 8707655913298387664908) (lf 128655344124076) (lf 128655344124076)) (lf 999917328870719638) (lf 14093889002893577404510) (lf 1026937276360065108))) (node (node (node (lf 9740205152082650513412) (lf 8412499009715336232988) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8120705081) (lf 1818718) (lf 8120705081) (lf 8120705081)) (lf 61029942616135) (lf 3522871)) (node (node (lf 10671562903) (lf 9371810772940340330536) (lf 10671562903) (lf 10671562903)) (node (lf 9298023808193998979228) (lf 130856782774366) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 13503584176538449985582) (lf 3539325)) (node (node (lf 122608365592731) (lf 1144039658134208584) (lf 122608365592731) (lf 122608365592731)) (lf 40136939708425) (lf 1153058410180968632) (lf 1035935128222482476)) (node (node (lf 15906349229) (lf 9445795892225754628108) (lf 15906349229) (lf 15906349229)) (lf 9224371956933029675162) (lf 70927023611969) (lf 1035953271707844708)))) (node (node (node (node (lf 286739) (lf 9150395792063801491480) (lf 286739) (lf 286739)) (node (lf 1369129474381430828) (lf 96766955749396) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 69825498701911) (lf 3514795)) (node (node (lf 10671480967) (lf 8412670146501176623132) (lf 10671480967) (lf 10671480967)) (node (lf 138001394393243) (lf 107763951239216) (lf 138001394393243) (lf 138001394393243)) (lf 57731139051561) (lf 3244363)) (node (node (lf 101165338624136) (lf 8412553061706957799468) (lf 101165338624136) (lf 101165338624136)) (lf 17114325151) (lf 1908913) (lf 878296495806578716)) (node (node (lf 6912548903) (lf 108860778528776) (lf 6912548903) (lf 6912548903)) (lf 14698602707) (lf 2072701) (lf 1144021519816441908))) (node (node (node (lf 73733) (lf 6346391615862070296604) (lf 73733) (lf 73733)) (node (lf 4094074901) (lf 127553684439066) (lf 4094074901) (lf 4094074901)) (lf 6913040483) (lf 3293455)) (node (node (lf 29138736029715) (lf 9372062967922403770396) (lf 29138736029715) (lf 29138736029715)) (node (lf 68723839311917) (lf 8117459208518689669180) (lf 68723839311917) (lf 68723839311917)) (lf 16040960235) (lf 3539303)) (node (node (lf 51129237069845) (lf 8486340042399976734772) (lf 51129237069845) (lf 51129237069845)) (lf 1153027620231151792) (lf 8389599349) (lf 107212987498526)) (node (node (lf 828759099802173576) (lf 103363488743436) (lf 828759099802173576) (lf 828759099802173576)) (lf 990909030104334484) (lf 141304224522429) (lf 1135014321366990912))) (node (node (node (lf 4764852231) (lf 9297915703657241051164) (lf 4764852231) (lf 4764852231)) (node (lf 1515687) (lf 120959433146436) (lf 1515687) (lf 1515687)) (lf 130307497681093) (lf 3424553)) (node (node (lf 117110136283269) (lf 9150359772062875484200) (lf 117110136283269) (lf 117110136283269)) (node (lf 139101174472885) (lf 122059079008326) (lf 139101174472885) (lf 139101174472885)) (lf 1639378441399468076) (lf 3375481)) (node (node (lf 121508719730837) (lf 1116998268757999680) (lf 121508719730837) (lf 121508719730837)) (lf 116561454579844) (lf 16980549813) (lf 1035935127954047016)) (node (node (lf 4094042157) (lf 107761535320076) (lf 4094042157) (lf 4094042157)) (lf 6376087635) (lf 140204578824415) (lf 1144030866671910996))) (node (node (node (lf 756688309476966532) (lf 837755299040804892) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12953526453) (lf 2097280) (lf 12953526453) (lf 12953526453)) (lf 131407277777095) (lf 3375425)) (node (node (lf 14429642899) (lf 1116985074618269736) (lf 14429642899) (lf 14429642899)) (node (lf 4362592287) (lf 140753327095916) (lf 4362592287) (lf 4362592287)) (lf 16040911023) (lf 3441023)) (node (node (lf 999903581552459926) (lf 1144052852273938504) (lf 999903581552459926) (lf 999903581552459926)) (lf 876635) (lf 2056315) (lf 878304193596047406)) (node (node (lf 1433647) (lf 108861181181966) (lf 1433647) (lf 1433647)) (lf 53332555767837) (lf 70926620958785) (lf 1117019164512288870)))) (node (node (node (node (lf 1335429) (lf 9297996766251510611992) (lf 1335429) (lf 1335429)) (node (lf 11879702697) (lf 108861583835156) (lf 11879702697) (lf 11879702697)) (lf 140202699612375) (lf 3211529)) (node (node (lf 1171593) (lf 9371909845535072895004) (lf 1171593) (lf 1171593)) (node (lf 35738222026805) (lf 120958090969136) (lf 35738222026805) (lf 35738222026805)) (lf 16712016103) (lf 3359063)) (node (node (lf 85232590957988797898440714) (lf 954857685445673004) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 35738222010417) (lf 958547) (lf 878307490923020316)) (node (node (lf 11342766215) (lf 107761266884616) (lf 11342766215) (lf 11342766215)) (lf 51132995510293) (lf 68726792364093) (lf 963877535123947578))) (node (node (node (lf 4630618117) (lf 9150296715071022415900) (lf 4630618117) (lf 4630618117)) (node (lf 103366442524820) (lf 108863462883376) (lf 103366442524820) (lf 103366442524820)) (lf 15504007331) (lf 3490073)) (node (node (lf 46732801187861) (lf 6862945487022662680606) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115557187765) (lf 129754989428796) (lf 106115557187765) (lf 106115557187765)) (lf 16040943843) (lf 3244397)) (node (node (lf 33537050976269) (lf 9298023803242437673012) (lf 33537050976269) (lf 33537050976269)) (lf 565315) (lf 8389566565) (lf 1026927928028200990)) (node (node (lf 8560118009301034123400) (lf 122055186694156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1098999269653250196) (lf 139104127525053) (lf 13087014984))) (node (node (node (lf 10134610055) (lf 7822194192156302082076) (lf 10134610055) (lf 10134610055)) (node (lf 1368215) (lf 130855037943876) (lf 1368215) (lf 1368215)) (lf 134706081079493) (lf 3309873)) (node (node (lf 7822230218758660702340) (lf 810740296735686696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996946589) (lf 8560289158177139441734) (lf 103915996946589) (lf 103915996946589)) (lf 16980484325) (lf 3473785)) (node (node (lf 990895282651824268) (lf 9372062987713613070400) (lf 990895282651824268) (lf 990895282651824268)) (lf 56630687899719) (lf 9298276040562678857908) (lf 878300894926897196)) (node (node (lf 59927477755949) (lf 108861046964236) (lf 59927477755949) (lf 59927477755949)) (lf 14832853203) (lf 1153061708313116862) (lf 1117010368419266646))) (node (node (node (lf 1155085) (lf 9297996768450533867548) (lf 1155085) (lf 1155085)) (node (lf 12953526441) (lf 130856648556636) (lf 12953526441) (lf 12953526441)) (lf 1071984270166999206) (lf 3547567)) (node (node (lf 1253401) (lf 9298113868637915480104) (lf 1253401) (lf 1253401)) (lf 4228243487) (lf 1958125) (lf 107215269134347)) (node (node (lf 1368227) (lf 1135043453861691488) (lf 1368227) (lf 1368227)) (lf 1925339) (lf 8389615675) (lf 107214061436974)) (node (node (lf 11745419407) (lf 8560289127390813863950) (lf 11745419407) (lf 11745419407)) (lf 12839492374438441861148) (lf 17249067201) (lf 1144050657881211000)))) (node (node (node (node (lf 1597575) (lf 1143997876692123672) (lf 1597575) (lf 1597575)) (node (lf 11879686313) (lf 103364428267546) (lf 11879686313) (lf 11879686313)) (lf 139652943790294) (lf 3195149)) (node (node (lf 1450121) (lf 1134992876326617116) (lf 1450121) (lf 1450121)) (node (lf 33539064504365) (lf 140749300564016) (lf 33539064504365) (lf 33539064504365)) (lf 15638241449) (lf 3293533)) (node (node (lf 837756402579759250) (lf 9150611975841031946284) (lf 837756402579759250) (lf 837756402579759250)) (lf 11806492703664705601584) (lf 2056437) (lf 107212853477404)) (node (node (lf 15503581351) (lf 129751499767816) (lf 15503581351) (lf 15503581351)) (lf 121510330785989) (lf 114852675792886373586534460) (lf 1116999922454822970))) (node (node (node (lf 13221568645) (lf 6420223628153316507676) (lf 13221568645) (lf 13221568645)) (node (lf 134153036538004) (lf 127555160834096) (lf 134153036538004) (lf 134153036538004)) (lf 59930162520133) (lf 3244315)) (node (node (lf 117110136283283) (lf 8486340030305348829214) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916399665325) (lf 122058944790596) (lf 103916399665325) (lf 103916399665325)) (lf 2056427) (lf 3285391)) (node (node (lf 10478164998020038606868) (lf 8486466146488078221370) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1728707) (lf 7852564533) (lf 878296496611885096)) (node (node (lf 15772115117) (lf 6936768482219049484300) (lf 15772115117) (lf 15772115117)) (lf 122609976533143) (lf 9335178535360133824700) (lf 138551552344136))) (node (node (node (lf 13356032135) (lf 9297933718055750565916) (lf 13356032135) (lf 13356032135)) (node (lf 3825639449) (lf 127556637229126) (lf 3825639449) (lf 3825639449)) (lf 1099005867797004484) (lf 3506485)) (node (node (lf 5838675991) (lf 9297996775047603634216) (lf 5838675991) (lf 5838675991)) (node (lf 9298023808194401697964) (lf 129757136912476) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1957999) (lf 3219847)) (node (node (lf 10551960982613777399822) (lf 1144031961552699464) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 126458200121538) (lf 1693423836756607032) (lf 954870334929666092)) (node (node (lf 7315234829) (lf 127552744914956) (lf 7315234829) (lf 7315234829)) (lf 16846151899) (lf 70927023841377) (lf 126456924258400))) (node (node (node (lf 9887652997285959254020) (lf 954848888547246108) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16711622825) (lf 129757942218856) (lf 16711622825) (lf 16711622825)) (lf 66527500755045) (lf 3293509)) (node (node (lf 1261038683667202056) (lf 9298185926231953539112) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 12953575599) (lf 1958065) (lf 878296495538143256)) (node (node (lf 3557138473) (lf 9372081032898448162936) (lf 3557138473) (lf 3557138473)) (lf 5302181903) (lf 16980599003) (lf 878304193998700596)) (node (node (lf 131404458745999) (lf 107762072190996) (lf 131404458745999) (lf 131404458745999)) (lf 139103053717661) (lf 17249018049) (lf 6198817661073102192664))))) (node (node (node (node (node (lf 286725) (lf 6862972505321892069400) (lf 286725) (lf 286725)) (node (lf 35737416622121) (lf 127553281785876) (lf 35737416622121) (lf 35737416622121)) (lf 138553297895580) (lf 3252619)) (node (node (lf 9961593097067773902854) (lf 1134992876326420508) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12819341499) (lf 103365904662576) (lf 12819341499) (lf 12819341499)) (lf 57731273269289) (lf 3293511)) (node (node (lf 101165338640532) (lf 7084360466799689891884) (lf 101165338640532) (lf 101165338640532)) (lf 17114325179) (lf 1941681) (lf 1116999920173121560)) (node (node (lf 10773348923201055637508) (lf 84671522357256) (lf 10773348923201055637508) (lf 10773348923201055637508)) (lf 14430150867) (lf 16846250171) (lf 1035935128759353396))) (node (node (node (lf 1089541) (lf 9372062965723380514840) (lf 1089541) (lf 1089541)) (node (lf 12953460905) (lf 107762474844186) (lf 12953460905) (lf 12953460905)) (lf 1585337444088922204) (lf 3162383)) (node (node (lf 14161191059) (lf 9371972895929856196636) (lf 14161191059) (lf 14161191059)) (node (lf 35738221977629) (lf 8117450201319434911804) (lf 35738221977629) (lf 35738221977629)) (lf 7449976939) (lf 3359079)) (node (node (lf 1286173) (lf 7084387492795500675124) (lf 1286173) (lf 1286173)) (lf 869299194305118384) (lf 1859795) (lf 1144021518205829148)) (node (node (lf 7046766601) (lf 84671790792716) (lf 7046766601) (lf 7046766601)) (lf 134705007206549) (lf 139105067049149) (lf 1026927930309902400))) (node (node (node (lf 1006706695) (lf 8412471988117571960860) (lf 1006706695) (lf 1006706695)) (node (lf 516119) (lf 129754989428796) (lf 516119) (lf 516119)) (lf 7315693637) (lf 3227941)) (node (node (lf 117108257235077) (lf 1144001175227007006) (lf 117108257235077) (lf 117108257235077)) (node (lf 139100906021021) (lf 8560280149878373056580) (lf 139100906021021) (lf 139100906021021)) (lf 1639370194860933164) (lf 3391859)) (node (node (lf 121508719730843) (lf 105559559307328) (lf 121508719730843) (lf 121508719730843)) (lf 11953940559313576148996) (lf 16712114357) (lf 954870334661230632)) (node (node (lf 128655344107682) (lf 103363488743436) (lf 128655344107682) (lf 128655344107682)) (lf 1794139) (lf 14093889002893577404478) (lf 1035944475614822484))) (node (node (node (lf 9740205152083657170950) (lf 9297942725255005323292) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 3825541145) (lf 1900648) (lf 3825541145) (lf 3825541145)) (lf 13208364209916567371814) (lf 3359035)) (node (node (lf 10268893319) (lf 954855485617012776) (lf 10268893319) (lf 10268893319)) (node (lf 1564735) (lf 140752387571806) (lf 1564735) (lf 1564735)) (lf 16040943847) (lf 3359103)) (node (node (lf 122608365592719) (lf 1144040757645852744) (lf 122608365592719) (lf 122608365592719)) (lf 57729259986953) (lf 140754200461496) (lf 1116999921515298860)) (node (node (lf 15906218125) (lf 9445804899425009385484) (lf 15906218125) (lf 15906218125)) (lf 1810525) (lf 70926889590881) (lf 1117018065000661092)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837753100017549336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1369129474381414440) (lf 7231970434992514236436) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 53332690001951) (lf 3547567)) (node (node (lf 11745353871) (lf 9150539909450900865052) (lf 11745353871) (lf 11745353871)) (node (lf 16845856923) (lf 8560172052492199690288) (lf 16845856923) (lf 16845856923)) (lf 66527500509225) (lf 3342667)) (node (node (lf 1269787) (lf 9297996777246626889772) (lf 1269787) (lf 1269787)) (lf 9371810785588751483038) (lf 2105521) (lf 878297595318222876)) (node (node (lf 6912598055) (lf 1114120) (lf 6912598055) (lf 6912598055)) (lf 14430134419) (lf 70926889492573) (lf 878307492936286266))) (node (node (node (lf 4630585349) (lf 6862900449926877265948) (lf 4630585349) (lf 4630585349)) (node (lf 11363716799950966136852) (lf 129752707727386) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 15504023779) (lf 3375385)) (node (node (lf 29139004497941) (lf 9372080982320913285148) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723839311901) (lf 120958896275516) (lf 68723839311901) (lf 68723839311901)) (lf 15906726115) (lf 3309929)) (node (node (lf 33537051025421) (lf 9150422829054728552500) (lf 33537051025421) (lf 33537051025421)) (lf 1153027620231119024) (lf 8121131109) (lf 954870333990141982)) (node (node (lf 1044936280432255142) (lf 107761535320076) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 1098999269653364884) (lf 139104664527069) (lf 1144021520621748288))) (node (node (node (lf 10134560903) (lf 6420241642551826022428) (lf 10134560903) (lf 10134560903)) (node (lf 1515671) (lf 122058944790596) (lf 1515671) (lf 1515671)) (lf 134706081112293) (lf 3522857)) (node (node (lf 6641530511650192507012) (lf 9371720700947792756776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115557073053) (lf 127556637229126) (lf 106115557073053) (lf 106115557073053)) (lf 15906726117) (lf 3408249)) (node (node (lf 121508719730829) (lf 1135012667535917120) (lf 121508719730829) (lf 121508719730829)) (lf 125357547602052) (lf 16443547861) (lf 1116999921246863400)) (node (node (lf 3288702989) (lf 8117450174931155845132) (lf 3288702989) (lf 3288702989)) (lf 8255168603) (lf 1153061709118554334) (lf 117660831187030))) (node (node (node (lf 106507) (lf 8412553052910864777244) (lf 106507) (lf 106507)) (node (lf 12416622761) (lf 122060555403356) (lf 12416622761) (lf 12416622761)) (lf 131407143526599) (lf 3408193)) (node (node (lf 10671546503) (lf 1134999473396187176) (lf 10671546503) (lf 10671546503)) (node (lf 8523358271) (lf 140753461313646) (lf 8523358271) (lf 8523358271)) (lf 17114718383) (lf 3539327)) (node (node (lf 999903581552459918) (lf 1026937269984690260) (lf 999903581552459918) (lf 999903581552459918)) (lf 12175328519692063621130) (lf 8523849851) (lf 878307492130979886)) (node (node (lf 61026184060943) (lf 1163278) (lf 61026184060943) (lf 61026184060943)) (lf 68725987057693) (lf 141304359002361) (lf 1135033563021803622)))) (node (node (node (node (lf 1597573) (lf 864774697781821464) (lf 1597573) (lf 1597573)) (node (lf 12953460911) (lf 120956211920916) (lf 12953460911) (lf 12953460911)) (lf 122610245099679) (lf 3227913)) (node (node (lf 1450127) (lf 1026906483659112476) (lf 1450127) (lf 1450127)) (node (lf 35738222026797) (lf 122057602613296) (lf 35738222026797) (lf 35738222026797)) (lf 15638257833) (lf 3408215)) (node (node (lf 102815008792731) (lf 9298113870836938735660) (lf 102815008792731) (lf 102815008792731)) (lf 70922862567473) (lf 1007715) (lf 107212853280796)) (node (node (lf 15503532199) (lf 108860778528776) (lf 15503532199) (lf 15503532199)) (lf 12544200348022960848916) (lf 114852675792889672658419772) (lf 107214866743354))) (node (node (node (lf 4630683653) (lf 9297870667660967264284) (lf 4630683653) (lf 4630683653)) (node (lf 134153036562613) (lf 1441840) (lf 134153036562613) (lf 134153036562613)) (lf 15772442787) (lf 3522841)) (node (node (lf 86321931657363) (lf 8412490003615593103390) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115557187757) (lf 130854501072956) (lf 106115557187757) (lf 106115557187757)) (lf 16846282987) (lf 3309933)) (node (node (lf 51129237020685) (lf 1144013269854912564) (lf 51129237020685) (lf 51129237020685)) (lf 581699) (lf 8389566549) (lf 1116999920575774750)) (node (node (lf 1044936280432255112) (lf 127552744914956) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 1540282755446358038) (lf 9445872513900345131228) (lf 125357412614216))) (node (node (node (lf 11208351879) (lf 774704904257503260) (lf 11208351879) (lf 11208351879)) (node (lf 104465954029718) (lf 1622086) (lf 104465954029718) (lf 104465954029718)) (lf 9003074085041039229124) (lf 3375413)) (node (node (lf 7822230220957683957892) (lf 7896044225443127574568) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 139100905971885) (lf 8707908146763358076998) (lf 139100905971885) (lf 139100905971885)) (lf 15906676909) (lf 3506553)) (node (node (lf 1302559) (lf 9372081002112122585152) (lf 1302559) (lf 1302559)) (lf 56629748359175) (lf 2039929) (lf 878304193461829676)) (node (node (lf 59926672416781) (lf 8707754992490189996044) (lf 59926672416781) (lf 59926672416781)) (lf 16846135515) (lf 1148555359906676926) (lf 1135024766928781398))) (node (node (node (lf 1206980094170578948) (lf 864776896805077020) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12953526425) (lf 127558247841886) (lf 12953526425) (lf 12953526425)) (lf 1044962122311188646) (lf 3178821)) (node (node (lf 1261021641035644936) (lf 1116985074618466344) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 8523341871) (lf 1958121) (lf 117660831105035)) (node (node (lf 15235080355) (lf 1144050653250650208) (lf 15235080355) (lf 15235080355)) (lf 15705260226) (lf 8523833403) (lf 1026927929101942830)) (node (node (lf 12819226767) (lf 84672327663636) (lf 12819226767) (lf 12819226767)) (lf 12839492372788973043740) (lf 17249050873) (lf 1144052856904466556)))) (node (node (node (node (lf 1335443) (lf 1116976278525444120) (lf 1335443) (lf 1335443)) (node (lf 11879686313) (lf 1261594) (lf 11879686313) (lf 11879686313)) (lf 122610177982622) (lf 3244301)) (node (node (lf 96766553849992) (lf 1144000075715575836) (lf 96766553849992) (lf 96766553849992)) (node (lf 68723570860085) (lf 8560280138883256778800) (lf 68723570860085) (lf 68723570860085)) (lf 136904835899561) (lf 3318163)) (node (node (lf 981871590655615122) (lf 6862999539014284247086) (lf 981871590655615122) (lf 981871590655615122)) (lf 11806492703664705568816) (lf 2007267) (lf 1026927927893983260)) (node (node (lf 15503515783) (lf 8560280116893024223240) (lf 15503515783) (lf 15503515783)) (lf 121510330785941) (lf 141304224768237) (lf 1135014320964337722))) (node (node (node (lf 10000375941) (lf 6862945485923151052828) (lf 10000375941) (lf 10000375941)) (node (lf 516153) (lf 129754184122416) (lf 516153) (lf 516153)) (lf 59930430971973) (lf 3277083)) (node (node (lf 86321931657349) (lf 9150422816960100646942) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916399665309) (lf 127556503011396) (lf 103916399665309) (lf 103916399665309)) (lf 1941613) (lf 3309935)) (node (node (lf 103914386186389) (lf 9150548933142830039098) (lf 103914386186389) (lf 103914386186389)) (lf 1859779) (lf 7852433461) (lf 878300894658461736)) (node (node (lf 15772115119) (lf 7231916387398939181068) (lf 15772115119) (lf 15772115119)) (lf 122060220809414) (lf 9445872510601273245884) (lf 139651063988296))) (node (node (node (lf 1122313) (lf 9371720694350722990108) (lf 1122313) (lf 1122313)) (node (lf 8120639541) (lf 129755660517446) (lf 8120639541) (lf 8120639541)) (lf 1099008066820260036) (lf 3522869)) (node (node (lf 2080563207) (lf 864783493874843688) (lf 2080563207) (lf 2080563207)) (node (lf 9298023808194401697948) (lf 140752253354076) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 69826438291503) (lf 3375485)) (node (node (lf 87421577519247) (lf 136347495694408) (lf 87421577519247) (lf 87421577519247)) (lf 117661100425350) (lf 1693419988130267192) (lf 963877534184423468)) (node (node (lf 59927477723149) (lf 140746884644876) (lf 59927477723149) (lf 59927477723149)) (lf 14967070875) (lf 70927023841345) (lf 136352529055840))) (node (node (node (lf 11611119757) (lf 85768350007324) (lf 11611119757) (lf 11611119757)) (node (lf 16711622809) (lf 130857453863016) (lf 16711622809) (lf 16711622809)) (lf 57731273498697) (lf 3342661)) (node (node (lf 84122774184073) (lf 9298275998224501112872) (lf 84122774184073) (lf 84122774184073)) (lf 12953575583) (lf 17248919785) (lf 878304192119652376)) (node (node (lf 6778363945) (lf 76974940848136) (lf 6778363945) (lf 6778363945)) (lf 7449862223) (lf 16980598971) (lf 878307492533633076)) (node (node (lf 8781505959783715618958) (lf 108861583835156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 138553297944788) (lf 1157564759124410560) (lf 6862900447727854010392))))) (node (node (node (node (node (lf 155655) (lf 6862999526919656341528) (lf 155655) (lf 155655)) (node (lf 35737416605737) (lf 129752305074196) (lf 35737416605737) (lf 35737416605737)) (lf 1826911) (lf 3318163)) (node (node (lf 9961593105863866925062) (lf 1144000075715379228) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12685107355) (lf 8707709976285125509168) (lf 12685107355) (lf 12685107355)) (lf 66527500738633) (lf 3162443)) (node (node (lf 828746454143238280) (lf 9297969755648862617644) (lf 828746454143238280) (lf 828746454143238280)) (lf 12819226783) (lf 2105577) (lf 1135014318682636312)) (node (node (lf 10773348927599370633220) (lf 96766150443016) (lf 10773348927599370633220) (lf 10773348927599370633220)) (lf 14698586323) (lf 16846119099) (lf 1116999922052169780))) (node (node (node (lf 872488965) (lf 9372080980121890029592) (lf 872488965) (lf 872488965)) (node (lf 1450153) (lf 108861986488346) (lf 1450153) (lf 1450153)) (lf 193522637217886) (lf 3211535)) (node (node (lf 14161240211) (lf 9150620974244193681436) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311925) (lf 8560172059089269456956) (lf 68723839311925) (lf 68723839311925)) (lf 8255283307) (lf 3408231)) (node (node (lf 15944730714125) (lf 7896044232040197341236) (lf 15944730714125) (lf 15944730714125)) (lf 9445602264933595545776) (lf 137455329886418) (lf 878297595452440606)) (node (node (lf 57727649128457) (lf 7231817308207136849932) (lf 57727649128457) (lf 57727649128457)) (lf 134704470204565) (lf 141304224719085) (lf 1035935129564659776))) (node (node (node (lf 4764803079) (lf 8486258964412544385052) (lf 4764803079) (lf 4764803079)) (node (lf 1396149973103722518) (lf 108864805060676) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 130307766132963) (lf 3326245)) (node (node (lf 117110136316053) (lf 774711499716657192) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115557138605) (lf 8707854102468317904964) (lf 106115557138605) (lf 106115557138605)) (lf 1639378441399517228) (lf 3506547)) (node (node (lf 103914386137229) (lf 1135012667535720512) (lf 103914386137229) (lf 103914386137229)) (lf 11953940565910645915652) (lf 16980549861) (lf 107213658783784)) (node (node (lf 128655344124066) (lf 8560136003903971360780) (lf 128655344124066) (lf 128655344124066)) (lf 6376104027) (lf 14093889002893577273406) (lf 1117009268907638868))) (node (node (node (lf 9740205152083657170948) (lf 6862999529118679597084) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8120639529) (lf 1933420) (lf 8120639529) (lf 8120639529)) (lf 13208337187768711561254) (lf 3522875)) (node (node (lf 14429659287) (lf 963862685005971496) (lf 14429659287) (lf 14429659287)) (node (lf 4362592315) (lf 129757942218856) (lf 4362592315) (lf 4362592315)) (lf 17114718443) (lf 3383707)) (node (node (lf 855771350710796430) (lf 1135043453861691464) (lf 855771350710796430) (lf 855771350710796430)) (lf 57729259970569) (lf 136905574121656) (lf 1135014320024813612)) (node (node (lf 130304812884109) (lf 96766553096206) (lf 130304812884109) (lf 130304812884109)) (lf 68725987057755) (lf 70926889590849) (lf 1135032463510175844)))) (node (node (node (node (lf 1106053) (lf 8486340027006813945880) (lf 1106053) (lf 1106053)) (node (lf 11879702701) (lf 107762072190996) (lf 11879702701) (lf 11879702701)) (lf 69825498701855) (lf 3383707)) (node (node (lf 95668115988614) (lf 9298113862040845713436) (lf 95668115988614) (lf 95668115988614)) (node (lf 1126004373065261210) (lf 8781532981377116962864) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 13282128667113555558440) (lf 3391829)) (node (node (lf 32437673631771) (lf 9298023798844391161900) (lf 32437673631771) (lf 32437673631771)) (lf 1581121) (lf 1153052362330144944) (lf 878300893853155356)) (node (node (lf 11342766243) (lf 129751499767816) (lf 11342766243) (lf 11342766243)) (lf 8043744303020015894674) (lf 70926889492541) (lf 107214866546746))) (node (node (node (lf 1409392645) (lf 7895918118056491204636) (lf 1409392645) (lf 1409392645)) (node (lf 103916265447573) (lf 9445723842328297963546) (lf 103916265447573) (lf 103916265447573)) (lf 15772459235) (lf 3408153)) (node (node (lf 46731190542357) (lf 6346436652957855711262) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570810925) (lf 122058407919676) (lf 68723570810925) (lf 68723570810925)) (lf 16846266603) (lf 3178861)) (node (node (lf 51129237069837) (lf 9297996781644673400884) (lf 51129237069837) (lf 51129237069837)) (lf 1153027620096901296) (lf 8121131093) (lf 963877533244899358)) (node (node (lf 1044931881915957384) (lf 1146892) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1098995421161226388) (lf 139104664527037) (lf 116561319460936))) (node (node (node (lf 11208302727) (lf 6862963500321660567580) (lf 11208302727) (lf 11208302727)) (node (lf 1564839) (lf 127556503011396) (lf 1564839) (lf 1564839)) (lf 130307766132933) (lf 3178801)) (node (node (lf 7822122132367603810436) (lf 6862972514117985091624) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 139101174472877) (lf 129755660517446) (lf 139101174472877) (lf 139101174472877)) (lf 16980484331) (lf 3424633)) (node (node (lf 846763051944411276) (lf 1144019866924875840) (lf 846763051944411276) (lf 846763051944411276)) (lf 1026937276495052932) (lf 16443547829) (lf 1135014319756378152)) (node (node (lf 7315267629) (lf 8560172032700990390284) (lf 7315267629) (lf 7315267629)) (lf 6376087579) (lf 1153061709118554302) (lf 1026938375871692886))) (node (node (node (lf 122891) (lf 8486340029205837201436) (lf 122891) (lf 122891)) (node (lf 12416622745) (lf 127558113624156) (lf 12416622745) (lf 12416622745)) (lf 131407143297191) (lf 3440961)) (node (node (lf 14429708439) (lf 1144006672785145896) (lf 14429708439) (lf 14429708439)) (node (lf 4228341807) (lf 8707908159957497610334) (lf 4228341807) (lf 4228341807)) (lf 1144045712696983726) (lf 107213926793227)) (node (node (lf 999903581552427150) (lf 9298185950421209350228) (lf 999903581552427150) (lf 999903581552427150)) (lf 1794243) (lf 8389615723) (lf 107214061240366)) (node (node (lf 11879702695) (lf 129751902421006) (lf 11879702695) (lf 11879702695)) (lf 68725718556701) (lf 17249067261) (lf 1144040762276560998)))) (node (node (node (node (lf 1204359) (lf 9298023787849274884120) (lf 1204359) (lf 1204359)) (node (lf 12953460911) (lf 127553281785876) (lf 12953460911) (lf 12953460911)) (lf 140202699612319) (lf 3326217)) (node (node (lf 1155209) (lf 1035913683048071196) (lf 1155209) (lf 1155209)) (node (lf 35738222026781) (lf 127555160834096) (lf 35738222026781) (lf 35738222026781)) (lf 136904835915945) (lf 3424599)) (node (node (lf 120409073885339) (lf 1026915279752134700) (lf 120409073885339) (lf 120409073885339)) (lf 96718788228421268288241712) (lf 1007699) (lf 954870333855924252)) (node (node (lf 15503515811) (lf 120955406614536) (lf 15503515811) (lf 15503515811)) (lf 12544308438262509879316) (lf 114852675792889672658288700) (lf 1026927929907249210))) (node (node (node (lf 565253) (lf 9371657643955939688476) (lf 565253) (lf 565253)) (node (lf 1098981675520925844) (lf 120958090969136) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 8634112179769926238370) (lf 3162395)) (node (node (lf 99516071190675) (lf 6862999530218191224862) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115557187741) (lf 140750105870396) (lf 106115557187741) (lf 106115557187741)) (lf 1958123) (lf 3342701)) (node (node (lf 51131384569877) (lf 9298023806540972556346) (lf 51131384569877) (lf 51131384569877)) (lf 1614019) (lf 8389566517) (lf 1144021518340046878)) (node (node (lf 12550791341) (lf 129751768203276) (lf 12550791341) (lf 12550791341)) (lf 122609976631495) (lf 9445872513900345131196) (lf 126456924258376))) (node (node (node (lf 13355835527) (lf 8412490002516081475612) (lf 13355835527) (lf 13355835527)) (node (lf 1515577) (lf 120959567364166) (lf 1515577) (lf 1515577)) (lf 1099008067021611234) (lf 3391797)) (node (node (lf 7822230220957885309060) (lf 837761896110571560) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 139100905971869) (lf 122060555403356) (lf 139100905971869) (lf 139100905971869)) (lf 16980484269) (lf 3539321)) (node (node (lf 52228882915343) (lf 1144030862041055304) (lf 52228882915343) (lf 52228882915343)) (lf 98530627489893313900199942) (lf 1693423836756607080) (lf 878307491996762156)) (node (node (lf 4094009357) (lf 120955675049996) (lf 4094009357) (lf 4094009357)) (lf 14832853147) (lf 2105473) (lf 1144031966183538774))) (node (node (node (lf 1206988890263601156) (lf 9150449837458353291292) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16711688377) (lf 129757271130206) (lf 16711688377) (lf 16711688377)) (lf 1071983720075411622) (lf 3195205)) (node (node (lf 1261038683667218452) (lf 1134999473396383784) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 8523341855) (lf 16040927409) (lf 125357412614155)) (node (node (lf 1859747) (lf 1144052852273938528) (lf 1859747) (lf 1859747)) (lf 6375989319) (lf 17114833147) (lf 1116999921649516590)) (node (node (lf 16040583343) (lf 7231817312605183361044) (lf 16040583343) (lf 16040583343)) (lf 139103053766869) (lf 141304224751809) (lf 6346382606463792283672)))) (node (node (node (node (lf 1597587) (lf 1134990677303361560) (lf 1597587) (lf 1597587)) (node (lf 12953460909) (lf 120956614574106) (lf 12953460909) (lf 12953460909)) (lf 139652943790238) (lf 3260685)) (node (node (lf 1812111379) (lf 8486529180390187106332) (lf 1812111379) (lf 1812111379)) (node (lf 68723570860077) (lf 8707854091473201627184) (lf 68723570860077) (lf 68723570860077)) (lf 16712016041) (lf 3440993)) (node (node (lf 981886983952629915) (lf 8486340039101441851438) (lf 981886983952629915) (lf 981886983952629915)) (lf 11806492703664571351088) (lf 2007251) (lf 1035935127148740636)) (node (node (lf 1384489) (lf 81373255860236) (lf 1384489) (lf 1384489)) (lf 117112149942421) (lf 141304224768189) (lf 107215269199936))) (node (node (node (lf 13221601413) (lf 756690504137375772) (lf 13221601413) (lf 13221601413)) (node (lf 466983) (lf 107764756545596) (lf 466983) (lf 466983)) (lf 7315726437) (lf 3490077)) (node (node (lf 99516339658901) (lf 9297996769550045495326) (lf 99516339658901) (lf 99516339658901)) (node (lf 139100906021045) (lf 129755526299716) (lf 139100906021045) (lf 139100906021045)) (lf 68726792478821) (lf 3342703)) (node (node (lf 121506572230805) (lf 1035930175722487866) (lf 121506572230805) (lf 121506572230805)) (lf 1613893) (lf 16980582645) (lf 878304193193394216)) (node (node (lf 102266259734690) (lf 96766418878476) (lf 102266259734690) (lf 102266259734690)) (lf 122060220809366) (lf 2089087) (lf 963886881576763476))) (node (node (node (lf 40134926082057) (lf 6862972507520915324956) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362543145) (lf 130855172161606) (lf 4362543145) (lf 4362543145)) (lf 1099008067021611204) (lf 3359031)) (node (node (lf 5838725143) (lf 9150449844055423057960) (lf 5838725143) (lf 5838725143)) (node (lf 9298023808194401632412) (lf 127558247841886) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 61029808201775) (lf 3391869)) (node (node (lf 105014032031887) (lf 138546787385416) (lf 105014032031887) (lf 105014032031887)) (lf 126457193447558) (lf 1693423836756508728) (lf 107213927219244)) (node (node (lf 12685025453) (lf 8707854071681992327180) (lf 12685025453) (lf 12685025453)) (lf 14698569883) (lf 70927023808609) (lf 138551552344160))) (node (node (node (lf 94568470126724) (lf 1026906483658915868) (lf 94568470126724) (lf 94568470126724)) (node (lf 9150449853405299277976) (lf 140753058660456) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 57731273498665) (lf 3162439)) (node (node (lf 101715094446217) (lf 9372062974519473537064) (lf 101715094446217) (lf 101715094446217)) (lf 17114341567) (lf 1941737) (lf 878307490654584856)) (node (node (lf 6778429481) (lf 8117197971152999383048) (lf 6778429481) (lf 6778429481)) (lf 6375989263) (lf 17114816747) (lf 107214463893556)) (node (node (lf 1450033) (lf 1212436) (lf 1450033) (lf 1450033)) (lf 121510666338460) (lf 3162371) (lf 6862945483724127797272))))) (node (node (node (node (node (lf 286727) (lf 810731502253277208) (lf 286727) (lf 286727)) (node (lf 1369121227842879528) (lf 130851816718356) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 69825498701915) (lf 3326211)) (node (node (lf 9961593105864873598986) (lf 954848889352650780) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16845873339) (lf 7305793455477668479024) (lf 16845873339) (lf 16845873339)) (lf 66527500738601) (lf 3195211)) (node (node (lf 101165338640520) (lf 7084387488397454164012) (lf 101165338640520) (lf 101165338640520)) (lf 17114325167) (lf 17248886961) (lf 878294296783290396)) (node (node (lf 3154452519) (lf 107761266884616) (lf 3154452519) (lf 3154452519)) (lf 14295916691) (lf 9372081034554964132026) (lf 1135014320561684532))) (node (node (node (lf 1409359877) (lf 6198817663272125448220) (lf 1409359877) (lf 1409359877)) (node (lf 1581233) (lf 122056126218266) (lf 1581233) (lf 1581233)) (lf 193522637217884) (lf 3244303)) (node (node (lf 1220629) (lf 9298275991627431346204) (lf 1220629) (lf 1220629)) (node (lf 35738221912093) (lf 9445615774628938547260) (lf 35738221912093) (lf 35738221912093)) (lf 8255299691) (lf 3457383)) (node (node (lf 33537051025429) (lf 837768493180338228) (lf 33537051025429) (lf 33537051025429)) (lf 1153027620231151800) (lf 2007157) (lf 878300893987373086)) (node (node (lf 89464347826477860678582280) (lf 84671790792716) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1098999269653364932) (lf 141304224719037) (lf 1116999922857476160))) (node (node (node (lf 1543626759) (lf 9150341751067296202780) (lf 1543626759) (lf 1543626759)) (node (lf 1564857) (lf 1605700) (lf 1564857) (lf 1564857)) (lf 128108474425541) (lf 3375401)) (node (node (lf 117110136348821) (lf 8412490009113151242280) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115557138589) (lf 120959567364166) (lf 106115557138589) (lf 106115557138589)) (lf 13429788191944845590572) (lf 3252619)) (node (node (lf 121506572181645) (lf 1144019866924679232) (lf 121506572181645) (lf 121506572181645)) (lf 125358554259650) (lf 16980549845) (lf 1026927928699289640)) (node (node (lf 1417261) (lf 7305793435686459179020) (lf 1417261) (lf 1417261)) (lf 6241869851) (lf 141304358985951) (lf 1135023667417153620))) (node (node (node (lf 11342651529) (lf 7822257242551085383708) (lf 11342651529) (lf 11342651529)) (node (lf 8120639513) (lf 1949806) (lf 8120639513) (lf 8120639513)) (lf 128108608643271) (lf 3350935)) (node (node (lf 10671546515) (lf 92365419773992) (lf 10671546515) (lf 10671546515)) (node (lf 4362592303) (lf 140753058660456) (lf 4362592303) (lf 4362592303)) (lf 17114718439) (lf 3408255)) (node (node (lf 999886538786652302) (lf 1144050653250650184) (lf 999886538786652302) (lf 999886538786652302)) (lf 745551) (lf 140754200363192) (lf 878300895061114926)) (node (node (lf 1062952877965025420) (lf 107761669537806) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 68725987057749) (lf 70926889394241) (lf 1144039662764933220)))) (node (node (node (node (lf 1204357) (lf 9150422813661565763608) (lf 1204357) (lf 1204357)) (node (lf 11879702697) (lf 8117450179329202356244) (lf 11879702697) (lf 11879702697)) (lf 69825364418591) (lf 3178761)) (node (node (lf 1171597) (lf 963856088607408156) (lf 1171597) (lf 1171597)) (node (lf 1548349) (lf 8117459201921619902512) (lf 1548349) (lf 1548349)) (lf 15638257893) (lf 3490133)) (node (node (lf 85232590831888008332066826) (lf 1144008871808401452) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 35738356260913) (lf 1007733) (lf 878304192388087836)) (node (node (lf 11745435815) (lf 96766150443016) (lf 11745435815) (lf 11745435815)) (lf 1744981) (lf 70926889361469) (lf 954870335869190202))) (node (node (node (lf 106501) (lf 711654509474201628) (lf 106501) (lf 106501)) (node (lf 134702859460757) (lf 107763951239216) (lf 134702859460757) (lf 134702859460757)) (lf 15369789603) (lf 3424537)) (node (node (lf 46732801155093) (lf 6641584558137745408030) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723570810909) (lf 127555966140476) (lf 68723570810909) (lf 68723570810909)) (lf 1941739) (lf 3195245)) (node (node (lf 51131384569883) (lf 8412580087702768582708) (lf 51131384569883) (lf 51131384569883)) (lf 1597507) (lf 8121131061) (lf 107212987695134)) (node (node (lf 1044936279962468488) (lf 120955675049996) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 9003002017000365523092) (lf 139104664395965) (lf 117660831105096))) (node (node (node (lf 13355786375) (lf 774704902646890524) (lf 13355786375) (lf 13355786375)) (node (lf 1564823) (lf 129755526299716) (lf 1564823) (lf 1564823)) (lf 134705812644037) (lf 3211569)) (node (node (lf 7822230220957885309074) (lf 6862999535715749363752) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 139101174472861) (lf 130855172161606) (lf 139101174472861) (lf 139101174472861)) (lf 139104127639725) (lf 3449251)) (node (node (lf 990878240020267148) (lf 9298276011418640646208) (lf 990878240020267148) (lf 990878240020267148)) (lf 56630151028807) (lf 16443416757) (lf 1144021519011135528)) (node (node (lf 33538393350157) (lf 8781532961585907662860) (lf 33538393350157) (lf 33538393350157)) (lf 14967087323) (lf 1153061709118423230) (lf 1035945575126450262))) (node (node (node (lf 221195) (lf 9150422815860589019164) (lf 221195) (lf 221195)) (node (lf 16711622837) (lf 129757136912476) (lf 16711622837) (lf 16711622837)) (lf 1071984270166999238) (lf 3522881)) (node (node (lf 14429642887) (lf 954855486422417448) (lf 14429642887) (lf 14429642887)) (node (lf 8523341883) (lf 8781695136252470034526) (lf 8523341883) (lf 8523341883)) (lf 17248936173) (lf 107214866432011)) (node (node (lf 1335331) (lf 1135032458745249888) (lf 1335331) (lf 1335331)) (lf 1925315) (lf 8389615707) (lf 954870335063883822)) (node (node (lf 12819243183) (lf 127552879132686) (lf 12819243183) (lf 12819243183)) (lf 12839366271999406669852) (lf 17249067257) (lf 1135043458626453624)))) (node (node (node (node (lf 1335431) (lf 9371810764144247308312) (lf 1335431) (lf 1335431)) (node (lf 1450159) (lf 129752305074196) (lf 1450159) (lf 1450159)) (lf 140202699579551) (lf 3178765)) (node (node (lf 1450125) (lf 1116978477548699676) (lf 1450125) (lf 1450125)) (node (lf 68723839311931) (lf 129754184122416) (lf 68723839311931) (lf 68723839311931)) (lf 16712016101) (lf 3277149)) (node (node (lf 120409073901723) (lf 1135001672419639340) (lf 120409073901723) (lf 120409073901723)) (lf 11806492703664705601592) (lf 1666398940121808978) (lf 963877533110681628)) (node (node (lf 11745419399) (lf 127552476479496) (lf 11745419399) (lf 11745419399)) (lf 12544308438262509764628) (lf 114852675792889672121417788) (lf 1035935129162006586))) (node (node (node (lf 10000343173) (lf 6346436651858344083484) (lf 10000343173) (lf 10000343173)) (node (lf 134152768102548) (lf 122057602613296) (lf 134152768102548) (lf 134152768102548)) (lf 1876069) (lf 3195163)) (node (node (lf 117108257235091) (lf 837756398552432670) (lf 117108257235091) (lf 117108257235091)) (node (lf 139101174472891) (lf 108864805060676) (lf 139101174472891) (lf 139101174472891)) (lf 1925347) (lf 3162479)) (node (node (lf 51131384569869) (lf 1144016568389795898) (lf 51131384569869) (lf 51131384569869)) (lf 1630403) (lf 7852564565) (lf 774711499381112872)) (node (node (lf 15772016813) (lf 130851279847436) (lf 15772016813) (lf 15772016813)) (lf 118211661586583) (lf 9445872513899808129212) (lf 136352529055816))) (node (node (node (lf 13355901063) (lf 9150359765465805717532) (lf 13355901063) (lf 13355901063)) (node (lf 4362543157) (lf 122059079008326) (lf 4362543157) (lf 4362543157)) (lf 1062977070778040516) (lf 3424565)) (node (node (lf 2080579607) (lf 8486340035802906968104) (lf 2080579607) (lf 2080579607)) (node (lf 139100905906333) (lf 127558113624156) (lf 139100905906333) (lf 139100905906333)) (lf 1135037413930598572) (lf 3187075)) (node (node (lf 10551816850382935736334) (lf 117654187327560) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 98531217785703672605851654) (lf 13872528070710125199416) (lf 107213927022636)) (node (node (lf 7315365933) (lf 122055186694156) (lf 7315365933) (lf 7315365933)) (lf 14967070931) (lf 70927023841401) (lf 125357412614240))) (node (node (node (lf 1206988891270258698) (lf 9371810766343270563868) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12416524441) (lf 130856782774366) (lf 12416524441) (lf 12416524441)) (lf 1908841) (lf 3227973)) (node (node (lf 1261038683667218440) (lf 1144006672785342504) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 12953575611) (lf 2105583) (lf 878287699444989976)) (node (node (lf 6778429475) (lf 9372081021903331885156) (lf 6778429475) (lf 6778429475)) (lf 7449731143) (lf 16980599019) (lf 1135014320159031342)) (node (node (lf 16040452239) (lf 103364025614356) (lf 16040452239) (lf 16040452239)) (lf 121510733455517) (lf 17249050817) (lf 6862891440528599253016)))) (node (node (node (node (lf 1597603) (lf 1143997876692320280) (lf 1597603) (lf 1597603)) (node (lf 12953460909) (lf 129752707727386) (lf 12953460909) (lf 12953460909)) (lf 139652943757470) (lf 3293453)) (node (node (lf 10134659219) (lf 9150611967044938924060) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860061) (lf 8560289146082511536176) (lf 68723570860061) (lf 68723570860061)) (lf 1117020816129425576) (lf 3490145)) (node (node (lf 981886983818403986) (lf 9150422825756193669166) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115691421873) (lf 2056419) (lf 1116999920441557020)) (node (node (lf 3288670217) (lf 7231790286609372577804) (lf 3288670217) (lf 3288670217)) (lf 134705007206597) (lf 139105067180253) (lf 954870336271843392))) (node (node (node (lf 13221666949) (lf 7822176177757792567324) (lf 13221666949) (lf 13221666949)) (node (lf 466967) (lf 1540156) (lf 466967) (lf 466967)) (lf 7047258181) (lf 3359007)) (node (node (lf 117108525703317) (lf 963857187447832606) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916399599773) (lf 130855037943876) (lf 103916399599773) (lf 103916399599773)) (lf 68726792429613) (lf 3482023)) (node (node (lf 103914386186381) (lf 9150620990736868098106) (lf 103914386186381) (lf 103914386186381)) (lf 55531042054213) (lf 16712114405) (lf 878307491728326696)) (node (node (lf 128654538801314) (lf 8117360102938608271372) (lf 128654538801314) (lf 128654538801314)) (lf 118211594469526) (lf 70927023726687) (lf 116561319559252))) (node (node (node (lf 9740061028098481635332) (lf 783712103512260636) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4362543129) (lf 1802332) (lf 4362543129) (lf 4362543129)) (lf 1892455) (lf 3473719)) (node (node (lf 10268893331) (lf 9298023796645367906344) (lf 10268893331) (lf 10268893331)) (node (lf 9298010295745849426076) (lf 129757271130206) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13503516619794991923246) (lf 3416479)) (node (node (lf 122606218076303) (lf 139646433230920) (lf 122606218076303) (lf 122606218076303)) (lf 57729259987013) (lf 140754200461544) (lf 1026927928967725100)) (node (node (lf 12684992653) (lf 8560289126291302236172) (lf 12684992653) (lf 12684992653)) (lf 16846119067) (lf 70927023808577) (lf 139651063988320))) (node (node (node (lf 1171471) (lf 1035913683047874588) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 130857722298476) (lf 1531963) (lf 1531963)) (lf 66527500755017) (lf 3211591)) (node (node (lf 828746454143238280) (lf 9372080988917983051816) (lf 828746454143238280) (lf 828746454143238280)) (lf 12819325103) (lf 15906709681) (lf 107212584845336)) (node (node (lf 6778429485) (lf 78074452492296) (lf 6778429485) (lf 6778429485)) (lf 7449731087) (lf 17114816731) (lf 107214464090164)) (node (node (lf 26941189365801) (lf 120956211920916) (lf 26941189365801) (lf 26941189365801)) (lf 138553297944732) (lf 3195139) (lf 774702705234247704))))))
set_option maxRecDepth 524288 in
private def p18145 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c625edc39d0a49199633286ea97af04cc0168078975f0e441a24b73878e02740884b6d88c20d5a5b4c02500e51b9601f83a106991b7e1e686b68dbb010c04146d980aa0232333c1eb161100160aa8667000a020a270c4a303d6138236bc05517111b1e0218617160a0212362c27f174d1b0e0358b688c0700c430146b7805a2db2350c331175d19c61988bd68ccf01bc5b94631824a18c21a0c33106810d16198834486870cc41a1411180de04421abc33306ad043e037810e810f01b4043408380da020a1aac33306a901ce035807280ef01ac03b407980d601e2332c6710cc9192e338864a8c6719c431946078cce181a322c6670c89197e36c865e80171b6400546418db21902347c6a10d1d18f6350863c8d131b7c36146878dbe1b7231fc6e50c7d180636386008bff1b5c2ff45fd8dae17f2342c6d70d6d145e362851686d71a241b5465f8d0e0daa2ffc68506d5091632f8244801717fc00546078c0e002a300c601001517f62fe800a97b30cc41b2843b00562f52584c37900da2c225bec03906950e2e1c58b7c893709e424d4b2786ca2c9a1acc33706b10e3619c838c86b70cdc1ad4435867610d21a3c335068d0d3619a834c86970cd41a5465b8be6196a59dc33516752db60358125013a2db403c4bcd8cea184235dc3d317991a6e34d86ba889f111c227852497af00c40ec84430c05012e025804d04a52f561a18bd38d62130a30ac6670c292f46022863a979f0e141f0415b82b6094a5e6c3d10a49198612286710cc118de36c8636974712dc5d14349866a0d2250cc9a9148204b450c4bb58c22186636c8618954f00945da4aa39546162c5534bcb8f421eac2ee87a697930f3c1fe4bc78afe173a31ac0250c692f1647d88f50bba23fa5e1c1f304a52f06180828c934707dc046412f978204dc09789a2978326bc0958a1c977f163c56c4bbd83ee12d40df4bbb897214925dcc4b503812ede1c18524976b069458846c38d86145a5d9c01502412e9e0fb84b5174d2ec65d48524975f00c421d860280cb00641b9406380ca00040314bad83d22cb25d5c39f073212c2367c0ed077d1a76366869c8d2b1b3c34a4ba9867612dc1b944b3897212dc29244b1896612c42924ba7838a005c0464ba584fe070a08ec3db02392e8e0ba81c497430cec2924b9f88420fc25cec00f023d2e1619a8b848c43199c3104b9b896a0dca5ccc5470b6916ee05085ba972f12d40e24b9587b6046a5c9c02500e91ae60b18307011918d603986170c321b5c36c86350c22043c00280608c77009403045a78d7218ea2cec59d0b4e14925c8c04f06b92e3e0d08b2e971b2e2c03a46998d661a625c5c64309892cb601281a516592e26234835c970f13ac2fd46518d3619425b4c03116d12e1601f83a106912e0e0c48af08d671a6c3594b8186e2106a5bfc4e506e52df607483bc96a70c0c5a94b5d817a08d613682348c47188c36b860e8d171a2c1b546138d8e184a371cb5d0dc51abe36c86ae96f709ec5874b75893a2dd25bcc2fd0be20caa5bbc6e50dc52dd613c856096e70f340aa810e96e3093c1954b6f8d0201d233ac6d90ce92db60878b030c2d2da65b4807296d70e0c1df4b6986821a0631086670cf5189e34086c70c4d195e367865696cf02bc11546638dca198a4fac12d13e92d962498b63832611ca0b5c16b04552d4613c8b508d8302ac360822a8937126c2b04b6185f60caa32dc2790a7a12742b0460b8c16196a5afc5750b951a3636f868c96bb1b943644b5b8cda1b3636786cc96b318243694b578aea16d20b5c6550d95059e0b3824f02d51afe28f85b28cdf182c33746a78d7e1a9a5aac54304de1582360cb5501e9183630686c10a2d2d5631686558dbe19525a9c5810b9d1976306865d0489192636786488d471b94351462f8c5e1b3c3364b518a7a15825a7c54d046d18c609689fe8c1318243184b4d8b0214925a4c42916911a463728690969715d42e64b4986a21192082c27701ca04125a3c383075916ee1ea811a8b6f16ec28c85b6968b039422ec3830779115e2a285b90a3e1152218c195086211c2196c5190a420eaa084c4570a361172080c10904960402194c32d048e0ca25a1c8e111b6177446e4b4184f215042b24b3f8142046a355c2770361181630286aa8d631ac433bc6c70ced2cf613a8566967700f41a5435d866e0d721d8c2790acd06ce0d9824f0ba10ea61d4851d076106ce1de85210b9506b60d6824903652ce613d8566966f09ec2b24b3583322cce2158470966314fc2af4b2f805e072c596c0751657081c594c6190db2193a588c36316212c9e198843b00560d0a301c0750c36180c33b8342964b187434bc6b90d2d2c8e1988443006a0d0a590c4af06e52c7e2548372963b05d42924b1b80922c660f58084962f0f6c1b94183805e060c03a4b158b22131a03ac06b00e92c4e01a819f06c22c460228060961f14f42b1408580da0212586c273065519f636b867c9617007c008834a961301240424b078c2e2c1636b862296071b5c31a46438d661a6c30f41838306186c3638642848708fc121831696030f9c29985948d3f1a8434f40bb87020eca059c0b30176008257fc3030b020a3257ec2e906352bee139810695f3066423a492f84b609844974af780f6054210cc21915eb01ec0f34af381ca0ef2578c42908c5) (ReplayFast.packedGroup 6 0x2d401043c98792183436d859499fb074c3504cfb86e62e8619c8ba08c2b0d940d28615164d33e62a0855e99ef00945538bb5193d33d619983c506ea17fa679c44d069533c61e283f299df12bc0df467b80720d22075c11701d5020e1be80828c2b185433d4c2587060eea332c3c5184905761b1815c8b870bbc2b982810cca170a676c0a1023133962b885948a7314e41154a198a623392097c12f143133ae20580dc99d3153c062823499cf09942ab4ce5897e15c414e859299c7099c48244c7898e190c03b4ce181b203d266fc05d034d337629a822a876312741d842338a9208ca2fac5f504ea2c3a66dc0bd029932662978c9899b314f42af4cd7860e174266ac5db17d715ac2e24b6997d62da2669c55919a31654667c6870d95314e2948c52999b15cc2e24ccb84d62d3a664c365152915962a1856486cf0d9c087456584de15921b3c3670105331e50d812d14bd331650d812513f9017e309805e998727ac0aa8a60934f04a44d34cc18a822cda313c62702b932fe16583288413081c12e82088297077c0a54c11805e304265ec5af0a4932ee1e7841c9787094c5e18283037932e60cf81cb041531de09d8c76996f2f740f58c42920f0df44834c439886081a65ac1df00f932ce12881a8846309b41184cb1896a13b2657c36f004132b660583a7019932ae00b843106b90d5e1bb8356962310ac237460f808a0d8c588860f02b932a62c884a30459329e0c4846588521192652c05508d60d72651c285038132861b884cd08010d5e0228356993f074c03a4c9d8afa2d7264dc38318af03b41de43ef8a8e0eaa1cbc3ef00ed0e4e1cb8511072503e612c8c5681bb037405d40f381f208fc07945c18ad6170264cc25b0ab1325e2a1826f046503fe033827701fd00160028616992b00f41a64c93890a156a648c2270651323e1c083948427084c0df4c87866e0dca4e0c05506b5243607283be92170874194490782aa1b72482c52d0ab1169e2a385b28297052c03e40b7818602dc010404d86da013401080390211044604e802d0b4e0442481ca8513812406480890d120a0a4448549019202241c14d890292030a5c152890081c7031464340df81c6037c0104c8d806201d2002cb03160a0df40024c1980623062645c0e9004132260ba86ba8b4f169c30e807883af075c4dc4a85839607545424c878a9e08da642c409017530ee2978c3a990700c45b7834080c3010c0304c8186e201f400881c280af015c1ae46038662180a63fc34908b52fae0218beb0c2d2c960e984c487df2c941f74c7d80920d5a5c5c57b17811af631086bc845b2e2c03c40fd81fa08b40654c7b805a04cc0394c79806201ca63bc0a118eb0a1408f4c738ba2172c12385190ac531c62958554833313a40cc84708c5b036412c80f50c5618b4348865507661444115457981ae03da2bbc5770af20dca637c08b02d931b617985c298d711e45784b89809e2e22624c02f087a3122634c52f0ab5319e2b585c298cb14cc12f82a516cd318e5248c618b16293a53eca7914fa162c5364c5f8bda0c1c2758b4a98bb176c62dc2eb062d3166174831696bb2dfc2e642d585aa2d7262bc0af01e92f060898bc098ab0ba4629c5e504c215645ad8316973f0f145cf4683879e0dca302c43d0305123624686050d0530d62ff86ad09892e065c084190612173259fcc35167d31461b883fc989f00ec0a3807c97b70e945ed4c4d873e0e6429246458c8a1ad2625c0251893130c3218074988f00b403a4c4598161492621cb050c992f56198843b17a931061ed816c97fb15341194bcd896a2ff2589c36100562c4a146c57b0519185630a806096272c4c2218bcc89730f6425c4c3f87b20f5c61646618cc21b5261ec03508860d12043c1eb010d2c661bf8b189877096c2ab4c3987fe0ff42a385770a4930de2c083030b9930d6180811e98671a1c2c94c3187060eaa617c3df07ba30b622484510a4912e625c83729857128c1e185fe9853151422a4c27879e2c82612c37b0bfd308e603807898430cfc3d14bc383e22f0a5b6c3cf07f5028e051838d876a0e32029c24702d10146028805304a505761bb8b6c82b705740ad45178d1e145a60fc4ab06e51a4e1c083b3072a1a3434946478cba191c0d34c1d81062c1c0394c1b8946130a60ccc0700e5305e25a8b16982b078c03e4c138d022eba608c1cb00e9303e0ba843481ab150c06a46b782aa1ada602c44d16f92c266028b08981b07b40df4c0b8196153c0664c098062072c21f8075180f1a041a14c058c4a186403a44ab895a12ac2924c038a9a08e2600c6bb0a4a12b41b94bff890a211a5fec1f703892fee19a837297e70df45f940d584de158a067c0d5001e033a5fcc3dd0a492fd65fa8aa697ef072c5898bf5976a2e4a5f9c15501052fc630b807897df0c0c2c085d2848b1a9c1224bdd86fe2f725f6c67b0c4201ca58ec43f06ca0d0a17fc2ff0519045608a83dd07be2c740e1467f8cfe1864039460f8cfa183a075c5851781039e12980e701d600825f5cb0501052fa62c584c897cf152c22d4be58a46116a5f1c46906b105be0b78b96974b0a345d14b73869218e62a58454801702741e3806d0c7207a404286250c6e002c5b9816f174918e60df81c102de09fc300863902212f365e6834297c31534136823297bf182407b4bdd8086)) (q (ReplayFast.packedGroup 6 0x20d6206840b112120b6417882d081220d24e2c50513891836429885907ce21420c8c0c10c1906360c8818c9967063c0458d7884ef09dc07f80671965330e1ea8c86980f00ac6038b92831b06340104c7d8afa172a61fc18f03f530ce6618a1a830b14bc61d8c330d95060625781c080070614001818085ff161417f4ac3888610f45614c2d887a2aea33fc67f1499148e291851f07c1307e28c851f08b519fe21e843f149d18561268247035116ae01586148b3f0cd461f8c1e899b167c26685ab19f519d6012867f18f9184601f8c2d06950bbe33182ee8b3315f46c145978a8e2d1a0fcc1f901190e1e1c38385023d00166b6812d0009143e03086110cea2c7218ec5970a1e166218cc2fb02d908ee18e823b06312efe5df8d4115612efe2c68bbe92470ab414e89229a2f0a2c5dd4c018a5e05ac61d4baf85260aa4150892c93732ac40e68a8513712a962218aa49297177c4a54b3f85363002199c3331a2d13861bf84e08d1309d4344457381422cfa177c2ef0ae5028e1eb80a28c6b03845d7400b8252002a037c06f0c6930e61b88c389b3300ac69a4d978afa0dca02fc19f004a30440c1861b000e017a6cac39d089d364e251837b09bd0dde199837688970cd45cd4445888a112a592c4a3164936460f58b8e9b1f148c28d83aa9ae307642518d709b1b00fc1a4408786fe021a216c42d185313446144d8b86b2015c22e4d898b222ad26c3c0d50195361615a81c29b0713ac6c0c3070b9935fe2a286bf08b52a160ec8a848d03110c3404d3b888634ea6bec0af141935ee0ec8abc9af30c140fd494b8bae17744a54c4395122a441c88a08868700c41a1807897db00c45f6834493772af40e689ba810b310c04243df87aa04f41fe428987be0a2260ac03b182935de018833100d60f1c2ff86171ad935d6006805916660d2a22ac4af096e11526b9c15f08392eae5d58d6e98632df431c867a8c7b15046184139845604e431e86588d1317e424b85608abf12442af85670a360924238442988521a226b8c58b171935be19a86829407280c4d945738ae60a026b6c12d00e5020e02180829ad715042b1463780aa0d72087c637021d0196032808c9a53067c59744a989521a0a600c53519c903ae07586d88897112c600428981420a246944d6983b62e326b3c54d0a4935960af808c86870d0c30d4d6387b6057c20d415d808a05726b0c4af17f5357e1ed815f02351236014848c8c1f0284694448d8346183a1abc46106c6068c21e848d06ad35761428150997b1d440be875e948327441af89d8868719dc1a243418062186433a807306860d040918a4097072e0c4fe45a38b4632f26adc1dd037d3106620811e9ab30b4406846718ce22992521ca43026e29ba027c04f06b5290621b838f1481355e2848ae49aab05c40e24a1f94de04b450f4c4582ea03846224d5387b631da6a8c1dd19451a4e06c8692994731dc1b88ca28b8b2ddc2e24bd589462f526a7c5891a311a065eb86810065353656b8d4b86be2b1a4c9cd4b1a9a0d7c4c94d4d932e352e1b28361159535261be85fe9a5734ac30f4d478d2e0fca6a2c5210b650af615e81c29a87119c6074d418b162aaa260c4a3098119e600d801101a508b62218679164504c62c68131045934fe2518bd89a7b34540904c93826e324a68cc03107f60ffc1c781231a312eee0e28ba317752fc60928d2d17e1018e0cf806318212ece1ed8bb29a7710fc5724ca9806210ec6544d398266162c1164d3786c22f4268bc3751a2d34d60d2860e9a67056c36c44a7850a079a1e5c4a7079617fa698c54508b52cae5958c9e9a5f09a41294d2d86f6345a34cc6990991323e0e88591099102ee06c80ba85c30b840da82da8ccb128c332437789460ddc2ff46c582a61b122e8c2fd0ba12e0e1c88a5e8da3297c2c88a3e8a2f0e0428b8c8e8d4f128c26246a58d4e1b42344c6890d4a2e0a658c1f719612f4e2518bd28cf319e4695c6b309912f4e01a8443039a2f4a04fc03701f6027c0664d298276047a693c0e104a534960a483fc9a4707e436c4d21860e0be42fd4d1f867e0fca61ac251035509fe2518c3482df09fc0b74b9d973a1322640c011172d2e7668f820a827f077c142813f19022e7403e4d1f8d5e193a68bc06f1a2d347622181cd0985328661c837293e716bc35d46318c6227cc50ec133143927ce31889f287e30f1c09683f09767057c5d9808c9483328426b49f7948204dc09989f69483290409889fe9a370e0c1d34d1980f21a041a04a0394da04cc5014d17879a17fa68ac3df17f10bfe0e182ff037d344e25784d69a23146428f84589a1f03b41294ca986be0d0a1dbc0e1020503a607483b69927076c654411586e2045235bc3cd0d6d0446092811098ab14a462a4c4983b23122637c52b192503f601b80fc975f0c146374b1d80522c72019c033175d2c6e0f08b1a99ab0bac66a4c7d86f231f2666c2ef1999329e23e8ca698d3096c6344b8388fa2e0a5e9cbd30685343601e8348981f12dc60740e384da038a16ac54905a9342e0728b6a893714fc24d4d0984d20caa683c5b109ad32b61178524876f03941db8cac982700c46098c7a8d870cc43614d05872230f22ddc13d0b75340e0ee828303de06f258dc4af05060702313c04906f2189c58d4d0184f6158a67fc01f037d018e5da80628c1b) (ReplayFast.packedGroup 6 0x188e0a7888280b30164236835c80c3010c0308623163111a62348d8a8e272df42158c308dc701b46a446db815603d45ac8c988d8f0fac356c2af01620e52355c2670a52334a350c2750ac11a7617e8bc681cf0c14073468f860a349a32ec5411a0108f611e82410bce0c5a305c1130116059a299c54304de08da077c0ef191514562a08b46851b0b0c14643958a6608ac32c860b0d1e1b841ca85150b2918c658380828c1f1b1c5c9460d86ca19c22e1cb43178a176c2f285e712e5167e0128d34859300941648074885f128c26186ad0d6a2c143108b19000201d2190cb930c86306a18fc64b0daa339a042c1eb06fe0212164cbb51a6d04be23f87e2821b105c18480ed0b9e14841e040c185e2035c32e40b588a2167a025cafb025e0c7c190810d0a9a09b4060804b0169030619a833b08b213ec22d40b5821a09b45a780b50182008421780e3063e153416484fb18fd0d160188b6f0689161e19c833507fe0eba18fc26d042a04345a780c101c615340978587085e089c18f832a8b0f09b409782b1058a08540de43ed8b0e2e821a6ca4113990c7e58d8c7e842b0be410a832a85df089c5bc42c986921162163c2fd0b9d08be03e809a82e705cc4d541c18c621a72094c9a5139604a44cf410d81c6043409782c70592170c136812f10a2043416282c705920fb40bd8828821b043437181c1012a26ba0e0c1c1025e043437186db058a09b4117808f10a225f404989bf10c2067c463422f825e35b405a80c1058a0ac46d1831f013507066b680c1069a04bc08686e30db60b14163807d13ba110c4e54191999e3392086c26d021a040a0b9ca49026627e2086c1910dc61b6c09782c5058e0b241368851021a0fb4537410d844e03041a6812f032220fc37182c5058e0ac4164828f04da07041f682ef02e62de4282832b05f633b452484431212246448a88a5116604345164173825e08bc05a80c100e20b1c158826d01e22a6c3558ac300be33b442c899b05f605ca177c12f05920b1c162883f032203041a683ed0dc62924350843b1232122c46341c190ae21544268837108e14ac132855b16f21b24177885a832320fc36d812f038218346b680c1069a0b1c15882c91af6170c43c833f0321183637186db00e2089c430860c83831b8c36d81c10e26074c113860c83831b6c099884b0dc61b6c09782c5058e0ac405a884919da183c43f837101160702425c1d9140921260ec8a1e8d03076434047138dc61b6c5374191911a219c4458191090a28646678c70863f0c7c389483f8a8609b42fc85628e27065c697460d83b22a722e1c96b0b85065e4258171032e06f21f6c60d07da1c4c48b43ed87da0fac4884829909220a41f583e7107d212647888f507d22122430c1cb039a277242cc60f05122fe2425c171195e070a414c8ef10811c4e1f4891282e70cec697804b02e6008230ac61506551b8e09782c70592038c20146db825e089c136850106560be458d46ab94da28a409689b28d3b26844d389d48b87228444483e7112504be113826d025e09341914159880a05622c7c6cd0ab1159620682f517d507b62aa81818d3a108a097c18108ee15940c08227025e11dc13681aa839f1c4c010412f830221ec6d18cdb025e2f84423418184da08cc0c04191910e178c44541819b46060411381e70a020ca2083c05b020d060643d8da319b604bc69782fb1b3e25dc113819103da170c0e78ce90b1e14dc201887d0d560f9c0c0882910b6213420686e3192e215a0c0c4bf03022a72355c871115625b43718c97114d073e0c88d9f025e21ec6d18cdb044e25dc2e1884b19d2163c36d81d1039e07fc201887d10b20f9c42480670652141435546e38bba1b8a42cc18113b91b6e0f68ce9032204bc43d8da319b6089c4bb8d9f0b86163c29b8d2f05f60b8c4148c9710c61b6c429485180ce041a36dc85910b6175c206896e8b8733a464b85c310b2214442d884d10ae15c42eb82ef0db62c0442945c3830226e20f6c87b1b46336c0978d9f12ee089c0c881ed192e2a0c1368bfd10d6218445188a110aa227c0ff85d70b86210c26d80670362124c44e41ed90f6368c66d812f032209b45fe81ec90c721bc453829d10ad212e42e8863053a212a4b7c85910b625bc42b4bff8bc61764454496f97d61ba4366855492db2264419840d115521f64348d9d1131211e441887c907b20f44234883910612245ff4883913e122c421487b846221ea371c5550dc6333243eccfb10f921ee0c88d2f05f6220a097c1231a5e0bec0c88ce904da35b46768da310f604ba4b5c96b07d20fac4b6496b92d60fb44b74da384da025408348ef91de0fb447a4da18bc62b6a6cfc2f91a5d367614e88529b3717744554d79912e22642eb889a846302f41184aa386da0ff2441cced046121ee11984028b1f2144433829d1119037620780dc8b1b16345518ab08b1b163c2c68ac490f321e444183e710f521fe17d8880908b107c4168aac907b20f423f848b108920f641e848110fd25de17e8d2e914b17742f18976910331040b248479102211c24188a49adb09b40814d418bae23da67dc83d090e2202620cc41023107b6450886b053a21520c8c2f704da0c8c17b826d1a5e05c40f68231020e012c0c8836f043b08740df489187da0fac3df483583b6164442c482d905a20d4447840f1135))) (q (q (ReplayFast.packedGroup 6 0x3fc476817905d9118e17c85e904c2326436986d50c1219bc11d8317048607f417382e501ee248449b805b033e06d4476890f035a05fc24c896085f317a4130828f05420a8c1528291121e22144b489371716230c64c86d50cde2bf40fe807b09aa079a162c17d12c214fc24b8b36851b17542f38b0f12d1098e48280e312a907fe154896905260a9c49b88850183044c180828c809707f40ff8203121e251c162832903fe243c1018947058a09a40fe85d50646093c060804b1031030613182f905f624844618187018218ac36488750af10ece49b82ed836a243a163c937036a24820f2c189034d060629f868882d70f3c1ff415781b2338431586330d221b541d985110ab1036e6cb8b5c80a3014404640818102036c0ab40659212077c032411d88c61c1a032c2fd044e17c4195827102d62c3408e869d058e17442be84eb16fe019400c801300d2026a08ec22705fa17c4195824b02d6242415981810afe360c2e68c81044e0bf42f888ab12120b2c586816b0656092c1388275030215fc2e684e709e60f3c159811d03ca01a400a80cb038220f453141e5974e026a0c0c18106de32720c0c41b06e60ce464383be82d7242416582b30be20bf4113832b04960604272816b11020c6400e841506e505ae0c084eb05fa089c2f8832b04e20954125816b161a242416682cb056622ac0f285cf082a105c5d985c909d6139c5bf83ff003a004c065862d0e3a1c1c38b86f70e1620e4386848101b20bb4477462d811e07022e4c2fd0be2089c455890905660b2c586832b049606040f285cf082e10542028275051e2dfc3c287030e3e1f44055862c8aa733144e441e589d615fc2e4865283030bf411385f1065609d41388249161a242416682cb056622ac2e885cd0d56101420a84170a32147c2be801d0026244408f80cb07fe161c0c087850e061c7c3f787d10f8a02ac29a88910d250606414818109a607940e084638e1a05f438d4181866a116c489416b8aa6118c17e82270be20cac1388255161a242416682cb05660a3c455816b0301194e0b4811f00362e5a0b5c22705fa17c419582490a3e15fc2be89110aa609c412a8b0d12120b2c159828f11561aac39e87970df61de40b5870e8303173c2e68415082e060437d8b7e830310143298865124a03640c0465389ca139c329870f06e5194e29780ab045619643048ce111a605ac49c455385fa089c2f88463065609d4586890905960acc14788ab1256203c43780ab0aa6173c20284170c5a24ea2a9c90905fa089c2f8832b04ea0acc3cc86aa88c7242416682cb05660a3c11382fd0be222ac23185530cc224ac3cc88bb10de250412c80ab19ba194c35286ab8afe365a352cd830b9a247c27386a5127d198611385128aa72424159822705fa17c45868463101e144e13a8b788303099c360892d124e14a42f183eb03021562231c2fd0be2089c58685530b9a139c6c18909059a0b2c159828f11560cac12a827108c6144c46788b5125a246c494892701ae14a40c382f10902178c33085568a27144c438886d105621a441d885d107212042f180c10d9230ea289c52f015608ac329851311ae22c446686a583160302289c52f015608ac329816b117224740c380c088c7139c26c88050fee2044401880d0ffa061c240880b0d56178c2898c3b0d4a118a2a9c9090566089c17e85f11156154c12d8267100905ae29780ab090205aa2a9c57d0afe15a428f8909059a0b2c159828f044e0bf42f888ab065609241388911116e1aac2a9886c8d571aac3fd86db101922de11382fd0be22424159857d0a3e15fc1958249122209c445b88d512791aae35588bd125a035c360c52f0d81154e2b4855312120b3416582b3051e089c17e85f11156236446a86db10ca21c43fb883b0a5e178c06b84811532155c369819f17bd1b6e36d87fd100a2044240852f0bc60fac66885568db7035c36d892d0d57178c1f586aa91ab242416582b3044e0bf42f888ab124e21a446a880b0156120406b890691b323c445846db81561b6c48385e30902236241cc189031620e2414c74d0e8a20a46d04913893e1432488c4e7190e11d2484c5f11215241e6348b5901e923c645a88bb10561fec45e8481055e14bc055816b82d631a2477c66118d122ae13482c5064922a625c8bb08c8f0b9c0c3825d0c8d1a3e5618ac4831f063c34748a58062327a1e9c3d30aee1002092c1251435228e35d8ca08b5316c42d4850c888b07842578b21088a341a450c1cb107d227e64f8b071631119e1e883d3089e0d1c1cf846680bf072c02f446786e21aec2338435002e0d7244ec97312ea17944a644b18d760e642588bfa912f049450e416d8496091c0b6488d816208aa09cc0b107d204e2445c5e307ce2cfa444cd59019911161e8844480fb361403e48838576070a2d2c25b1801166e2cd85a5174116862d085ad174121fe0b881f119dd21f62bb8b9890f7104c62b487987320d1a43bc18b09b62bc243ac1a50ab921ce1738c5290d70afc6894867878a1b8a431c86309f22aca431c863012e270a431c5030a122ac44308aae885f074c21748618946312242cc1cd033e32da42ac18f0351043e4838155079a0274087862490a30f5c1b9484d9092212e43a88770bba21ca424c8491152178444b48498bbe17a444d483f834a32da2d5c0430b55) (ReplayFast.packedGroup 6 0x1c7c2eb80650e45182630a821504d209cc0c0821d04260ca453486090ec618ac3b285e30eb918ae19d833500260ce400e82cf0b461c2406581728c2b0874109832914d21854166839580ca174210ec36f003e09d410a821d04ea08541b7801f072a0caa304c3350c1118561b78cfe8c1335ec4dd4213843e0dbc00f821289370cec19b849a8bd71d343f2817d0f0d088e534836f003e06fc0e1821509d60adc13a85d08253088c09445d18ba217ac3ef85d70fb917ae2ee85e30fe517463f787f10bb21f6a2e4c7a908c7118c3d344e986760cdc2748af88b7332f40bc817b0f0116862d087f30bc21f722d0c5e70bb61f7a2bcc0d50f0d0ece1d985438fde17a43ee42bd85a60af2297c351156d060627e81808a230c245a5450f947a0c4c51744e5856e0b340e144638bc61e821d9c5e50bce1f6a0c0c181066a2aea1cac2f703890606281833b066e11dc1d98181072a135426884e508c6121c24287b516c61d02272c33b066e1fa43f1876316c605ec3a5449b89ce11ba231c4d114d20cec19b87e108de11cc27385a1049209343f383250bbe1e8a1cac181076611dc19d8337072a118c278846e8913122424587e288c71fa424587b4872b06041d984770a0629a423187e9072a1fac3a485d704e22de43f6446386760cdc231846e88fb0cec19b87e116c61d1a231c33b066e2d8c273874b0e9a175c3a7418188ee0cec19b818108e609242b344598e9a176c3a7418188ee2d541d98783030213545a8876102f21d220c0c477076629a43f581810fda176c59e87a483030ecc3f5836f08b21e940c0806509ad116653485e70fb1108e2ba8ba0876f1e9c23c87a287670ecc211812f876e04bc3d943b788f60eda211c3b1084510ae3d6847b0f81108e1d9842308fa120c3d944238e8e11ec3a043b3876611dc17684d114d20fcc3a6874b0bc61d121f9c48109061eda1d9c4f10936134c22f85030766108c21581cb07e510ae2818477012a06b2211c335066e2a342308a8687670ecc3ab43f3866a0cdc4e38461139d0bb619d833505d90ede23c87b6872b0e543f543b38ec611fc3b043958fd217943d242f98efe17843c442ed8a7e1162163c2c303850b16138861485371dec14d878a853b30843cf4293853a0a4c14b8764853b1d5414e87a885730ae43aa82990ef50ae614982910ea10a7e0d28060851b07ac584426b8a8a114a131c7110f160a7c3d4424383460d94287423384962dc2118c3cf066a0e7c1cc88a88447225c4fa8a0e841b102c206895883ff118433a41f581a2222464b41af9a1a2cec1c784370d320fca0d5c1f700a100060e9808503d60004595418f83ea12d40e281bf0506079a0c6c5750a7a17ac2da4135848e0924045816d03f6101426c85c0820b09c41118b7881eb27dc07a899d026a26ba07cc57b0b7103de2f68b4a81eb27dc4d440f387b635ca06cc5290bc61562033c2750bf2019c2b140af8bf22dd2033c5430a7e24cc4b0806702fa23b2033c3b100ce17e44a34067815e019c59c80d9093a23b206cc543126614fc0be896080cf02bc13d80d9014e019c1db88c280cf036405385d50a7a25a42a18933054a095c057854112aa0ba44af83170cda1a541628ceb00ce23b206cc53d12d2150c49982a504ae17542a08955072a15044aa853d12d20f9c4af40af8a8624cc2a089550a7a25a440c80d90baa03cc057894681e717e406c40af84b202bc1528c650cb21954304866b048603d206cc81901e6251c07b824b0a8624cc2a089550a7a25a463286590d3e182428e80d912b20ef4202895f07ce179c21140f781e6251c4af828d14d1036606c80f881e7150c2a080f701e60b2c48540f78a7e25842a1893302fe243a079c8191266255405780cf13f903266c786388173218c541404b928e0414499804b01720a3c0648969055608c444240c984da0a3c11940b98192243c0828933009609b405c82d3046502e6064890f12ce041449980b90d961a1c4a3895f0bd225a42fd8529156a0ae41688937110a0fac67240c98096259c082893301721b54337894712be17a413080c904da316418b823b11860b9c1028921031e23b2064c2a9054e25a416a88848097259c082893301721b54337894712be17a413080c911da03cc025890f040a07fc57e88c2809703cc06488ed12be251c4b38105126602e436a866f0bd209840c681ab009624840da8937052e25a426a80f683570c6c54c82e7041a24820c6c0f3019223b44af894712ce041449980b90daa19bc2f482610bf6135407b831b05ce0b9416340f7851e07f40258921036a24dc14a8af5110903ce06488ed12be251c4b38105126602e436a866f0bd2098418b823b05ce0b9410283b312410326082893304d6257c4a3881912ce02e436a866f0da618242f4826101920a3c11985fb14d1032618b823b04860b9c0fe80f71242016c42a40b9928e257c2f482610f7624144aa8263103215642ae85290a5611dc4b4896105da23b4665826b014e02e40648233031a0a3c0d781ab00b607f4079862f04750bb613085590a56258429489690aba11dc2408963085630a2131c94704c2257c2f4826280cf019c4ac410592ce257c4a385e905da3262033c06702090bb64b3894712be118c40c82f90a5e17a413086cb0daa1954337822b014e316418b88c305ce0b94490893701c2)) (q (ReplayFast.packedGroup 6 0x52413a81811ad61efa11bc3b102fa1d0a0c0ca690bb201f419f87b0829316f42008a68821b1f1c19f87e4816329a405883b281af123c24d40b1845202c43f2810d093a035c3a6410d81621ee45aa87e500fa0cfc3e3854116ea17aa06bc17d0af102c653485e70162052406b87190b42360c11485190fae2dd43a282c70f6206040be877f04de031c11b40d78292043406b41878f761f9c19f87c8821b29a42f383370b421dc408687cb07621d14163825d030e080c23b8491092e1f643eb87b103020d4432e84650e021aa43258cde81af052453485e70ee21cbc1d8874501ae0b1e16382290fad035e10184770f62060432e870101ae017432342c78e8a2d5425f4229892e0bb210ec773067e1dba0fac731067e1caa069c33b066e1ed45b28740816329a405883b30246004c00e81f50cba035406941f58246004c00e8d86816302c40a4418180fa1efc24b80f7867e1f5a058c0b102460e4c07b889102460e4c4ff40b1816203540a4c3b314d104a619a83390a9e0eba058c12306da0ffc53485e701ee1dfc05887be81ef0cd41d4407d94d20cd40c080f702460524163822907d204a41c98abd00fa1fcc2c58a0f075207d203ec14914d204a423c833501ee048c1f48393045201f42ed87870546116438280ab14160b6c142821c88b306040a48a69058e04a423c862d0fca08a43c3852f02fa116223cc0f70246052409483e9072608a403e818114d20cd43d4877b157a162c50780ab01621bf432e879e880316843d587a90bb21e82094c12907d308a40a480f70246004c00e80d30cba032a163c2c702920be629e8422858f052407b812303020db419a82c70cba100417c80f70246004c114801d02920b1c32e80d306da100419a87870f8e02c450783e90fb90b1e16380f7024605241148013003a032c1c9854285f30be455e439386da0cd419c84010a820eb217cca690b160cd452442c781ee048c1148013003a032c19a87050f0e02ac4fc422981aa0522109c4eb1795052603e821314d205242e4421394d20ecc0a4c149045201f453485490846084c2a482c6845303dc091807d14d2004c00e812901a6151c11482c7884613aa114c7a10bba108c3d5421b8a8e0cd419c83a684271eac2ee87a082530cd419c8213043606042db80f702460cd40098129030216dc07b812306da007463a421d866a048c0098129996a04a210dc0f702462a8a0fac7c901621e220a4c0f700fa29a43d3812306da0cd4009801d09d61f6c2ba8ba10a8e15241fe80d30f8a1e141f480b1141d03de0fa821d01ee086c64b81490a65086e07b8229043a060453482c7043615245ab84ea858f0dbc00f8608843729a41d9822881ef08a453482f9076629a411482f903ea0b1c19d83350672168c07b85e90f0a05f40bf83930ec6086c28740f794d213ac3bf87db01ee05f43a240f783020cd455e8a6906760cdc5b287d908f203dc27c84f3154a0c4c54540f798be0dbc00f80f706060712275c4eb0fbe177c3ed44eb8bd217843f843938e8a17a43a542f98452060453483930a7a0be4275818d16ea1d142f0874e89d707d419d83390b450be61c981f5058e08a40c08a6906760ce42d1818d02fa0be21c9c2c7086e0e4c2f581f506da0fec2a08b7487270b1c1148a690bce0e4c25fc17d0efd0e4e1148a690bce0ec43a242c7845207d40c08a6907260b1a231c49902110e4e19d8335072634c41dbc7d70bd21f8a1c9c33b067218b43eb85e10aa61f9a163c22914d20b1c3f285e70fad0b1e0fa818106da0cec19a82c708b508a60fa818106da0cec19a822908b61514163c54b07f508a60fa83e3043a01f419d833506720cdc3d182c70f520fe43d0879f097e1cfc5b2865b0f4a1e9c1db85a308c61dec63486cb0d1a0e4c1148aa0897f01f43d182c70f5207d419d83390b4601f416387a90f4212fc231c07d030229a42a48c970b6a1e9c2ba85dd0f550b1e03e8a69058e118a183c30709d630fa163c07d0302087416383b10e7d0b1e1638c97097f05f43bd42c7866a12fc55e41f5843a07d41b7807d0b1a0b1c3d4458d80fa060453483350b1a04243d18c610d1d163619a8a690302163403e86330c5a1e8c24e873f02fa05ec315463380fa18be2318a68897f12fc0be862b8eaa0b443bd460985a2220a0fac1f50a8729a40c0833518c507d61b781f5043a0b1e0c085b705ae007c16341f583ea150a2b3c54d08b5150e2a18a6883eb0874304862b03ea0b4464b41f58f0e18bc13c8563066a004c00e85410f8e14bc38281f51af914be13c833506720cdc2b3890d092a1f4c3dc852f0fd518be3c381810c5a1f940be874c8c5b0cec19a862e8c5708740c0833b066a18b4315862f8a7e116a316c36f003e220c64b462b8c121f943b2861582fe1e1a304c21d03020dbc00f85b70a7a16cc2bd82d70385087603e818114d21c4410e86090e3e1c642f385e10e421c8c29e85750b65182603e87110c1229a210ec07d0e2229a410e871f0c1317a438c421d80fa1c4410e818114d20cec19c87190bc21c8c2a9c5a303190876534836d066a004c19c801d0e4210042f2871f0cba03542a080cb0759084e2a383ac80fb0dbc00f80130426089c194807d0426089c0ef83288427087419a8a6906da004c00e82130652185410a827304d2182465f82b3059a047c06585530e42) (q (ReplayFast.packedGroup 6 0x17b406c82610a6a095c3f787030f0a05ec3cc8571052e08ec33586871602038c3e2417b86760ce42c08b4d0aca153c31540d994d217b406c823b15fa0c6c14782e705ca05ec3bb87250ed20aac2c08bc10e1505ee10b8a3281f3101421240d9818219b4366864901a6036406080f908ee12240abc49b0a5d03e653480f90fd2141424d40f9866e03e40f2874b044a141451c40d994d219b436680d30c920cdc06b87e901b203e40f2874b044a126451c40f986c2141452c40d9866e120c1af874b044a28c2069ca690bda31bc06c855d0fca11fc06b87ea81831ec4069879d018203e43db85e904c229a40ab85ed0f7205ec33686cd01b105ee00f80130032007418a823b15fa1e3414782ab0e5216045e081ce82af1e743d880f90f6e17a453485fb0f760bac3d887b70bd229a4130833b066a0ce418d866d0d9a24143d6854702ae166c2ce8a8304420894283845302f5055e11f815681f31e7406e822f0f75030606980bb018203762f782f90161030606980bb0f3a1ec43db85e904c229a42f687b90182037406c86d50cde03e43948c59051e0a94674877c81f31ec4069879d01761edc2f48a690bda1ee406080dd04c2036436486630da61a7c00f80130032007407c81cf01ff0fac21340f9817e038407f8741040a080c3ab876d036a0a043c640dd8f721ec41b680dc81831edc3ce87b10bd229a42f687b906da030406ec7ad07f60f9c52f40c18f3a1ec43db85e914d217b43dc833b0672030415282970efa1e342a78b4c81831ec43db879d0bd229a42f687b90a521bfc13386d50cde098419d833918aa21cc18b87290eda0b945c3878d041e2d340da854b02f502ee3ce87b10f761784534822f0f6e17ec13080c101761ec43dd85e114d20db419d8339066e03743d68d0b08321ebc204859d1559037613085e1120a1b543378c5a81831ec43dd822f0f6e09842f0836d06720cdc0ab823f0f5a2414364869101f20b543be82910f1a030420e8729077603743d740f9851e0db400f8013003200740e783fd05460a9c14a877d0eae1e342a484d501f108fe147801f0026006400e83af19d2073c151877c82af1edc13087b10f76178405dc6ff0176151c3dd87b1066a0ce42a983ad0f5e029c204815681771bfc3db87bb0f621eb467185530d921ebc3488409017508be2f08a690be61ee4117828f054a325c3be422f8bc229a42f987b9045e1bac33786e70d0e15ac58087ad18ba097412f87410dfe1274660422f99aa0c1c20284090e52150c3d740d381a608bc03284230eae15142a487b302fe1df2117c0d30f621eec2fb8a690bba17d43db40d38f72019c2f887b900ce17543d8836d002600643dd856b01a61d042a984190f5e102411f87b50bf21edc1f98529044e15543648b770a1e18bc5f58ccd0eda1ca4171878d0c6a04d4305808b064601a4159822e847f154c3dc80670bf21eec3d887af08121ee42b580670baa1edc13284e901b21db436482f30b89034e3dc87bb00ce1ec40ce85f901a6154c3db852900ce17543d784090b821ba4366869501b2155464c8267047e04bc3be86ff190a332c06287ac8b8315ac03385d50a1e18bc2e0876d0e521364107462f85ea103c5f5417b8e821ecc0bd87568b1f019c2ea85290b1e1ba22b3c4d30acd116e2a2845a8c571f14304c7b7067e1f8a2f5c2a10ea5116e19d833508b50ebe05f83ae8ba317dc48543af8a8e0eba240c54708450ebe19a833907f20eba22dc4d108b50c7e5448443152d069e132818909020c7c0d345c9880a10242a187ce8b7b0f9432f45b9897606122d0c0311845163615f879487970f2c3a645798fca1e0415287a28acf0cec19a85668acb0cec19c8d6685370fb414d41c995620724481455386da0ce419b83bb077e03b420e454386720cdc07683c084cf099c2ac453584ce097c3d345338a6a14a43c2452f825e11f43da84850fd1143e26d8c6c89d71e9c1408798897f141405842818ae20b9414b828088f3098418d866d0d9a155c294852b0fc9116619c83370d9d02c605880670f51052603381490fe50c6607083188817102c3ea44018976116a1f6c2a5052e1de218ac2e5052e0c521e5c73b054a1cfa178c371170104c60ed813081030bc404043958a7622321c9c33910a1096612c8b66864f0aa44914325879e3492183c5d90ac9083e1078cb285df0e2443d40678b12019a108c211060d08de0168bf0826300b40984223805a34e210fc37b0795019e1928227043e29a403385d1064a0dbc00f8329044630dc0e1421f864a29a403383948303047c0e040f78b721d1c39d817f0e7102be07b87be80cf0c940a480af0cc2019a057c32504ea02bc10f8229064a052403e836f06da061c3c4854103020fb210fc325042a0dbc00f82fd16f2356c19340af864a09d4114814900fa02bc1c7833f030e2de4082821f0e8e05e43af40af815e08a42a082370f8102be19282750452052405782ef02fa1f9c5bc8179043e1d7a177c2ef0e9d0c96058807d064a1dec1c982290f46100419f879f0a822dd40be873e880302c43ce43e982aa286a1c9c0b10c5d0c9605880d50c5d0b6e19b8a54858f1264269810885630bdc13482b10649060613482f705620c9a0a4ca69029216f42e84149845206043f2814904ea01f43dc833f1ad61f1a0c0c22914d217643eb8a690bb2) (ReplayFast.packedGroup 6 0x29a419d8335067200cc01ac54b02061492019c6d50cde1b2c34380c704c202f41c780f9015a14cc06080e314d217b406c8157045e08d401987810886164c2b88779006a03dc3a882010ece2e1c1078c590e4d00d60da88730ecd00ce1f283e30d961a1c32a86c90cc609840fe822b014e00d460980330ce602a425d81cd0ebe0a0403d858d03cd02a637a8a690bda0dbc19d832f066e164c2b685710bfe1e5411d84d70ebe03dc1008b650ee61f84108834f011e274a01ac6cb0caa098411580a7006a1a1c53485ed06760cbc19b817d02fe110c0bb85930ada15c411f823b0dde1cf45b28797047a0d441a783530f221a2c685860701521bea11ec6d50cde1b24351823d08c908fe0bb8443006a0dbc19d833709ae03dc5b28761047e1414569423f8dda0cbc19b8351069e0d4c3ad836b0c02342c05486f8847701ec15f8150846b1a1c0918a690fae1dfc0bf875d088601ec2c985710ade1e4c1cb82bf138908be343853301c606462ca831d0ada035e61e86b11a3902f607c80ad0a66030406380e314d217b419d8339017a0cfc06b8551015e18244978b4d07ce034c0c881a6840b1dfc3c2826101a5035e06080c701c603e405680bd01ae081453485ed06da0fec534822f0a0a0db41fd8ad6845f030419b8d4a840b0f9c1c887db0efe1f6423f85a483cb0cd40e740bd8a6603040718a690bda0cd43e282610ab21b2c34380bd0a02073e28281088207344427d8c1e817b14cc19d83390aa21f0429284430ad2164a056c0f90182031c07180bd015a040c05781e50f8a098429485590d921b54331866f0502069c2c081ce83cb0304304852d04c2156436486cb0daa198c343866f05022c040d38569039f0aec5e08c5903e9069e3c7833f0f29040e19a8339018b153c0f240ad817a03e406080c701c629a42f6836d07fe02b43ed871f02f61e6430487e307d60b943e2853119ca031437087030cde033629a8316815b0db406080c701c629a42f683ff017a03e4130852902ae155c36586d30daa1a1c34f866f020603342a780ad0251033619d8339169a14942b481ce815b004c00e80cd112203fc5098701015a1efa081c52904c20db41ff80c106760ce413680c5025231640fa889101c216542b48aab195a040a094c715067e1c6a05ec0f90182031c0718a690bda0db406b85650ad2171c2c080bd07fe073c0d340c5818a04a20e7c205039e1e4a102c52904c2034c36586870b2a0fac38781cf85ca314a0d3c7db0e3e1e641f582e5039e1fa419c8af30fa20d4416d40bd8182031c07185650b02153407c80d9034e08bc05e823519960b443a582050ec508be3cc82e5039f1c0c29a83170cd2198c27541a78aca15a42a680c101c60cec19a82610a52156436586870802164a07cc0c1018e038c53485ed01b21fbc3ee826101a61b2c36a86550cde03e406b87eb08fe073c11781a70f3508be53485ed03fa0cec19c8581169a1594293854b0f0e1f1c2d28259014e1c1413b874d040a080c3b281b50eed073e2f681fd051e073c3cd85810aca1e1c15082a30eca08fc39041cf85220a4c2b3878681f303040718a690bda1fbc3ee826101a61b5433786c906760cd419c87e5067e1f1c07c87870a9e2d343cd81a7052a079439041a785ca0c5a07cc26114d217b40bf876501f20c5c17382e50eee06d43cd40f98d460cec00c8337051e0a8c14887210f3616040da8bc10eee0234101874d16ca1fac0c58c6b03d627aa063c0c1018e1ea424082170539031e3d080c10f4e03642c485290bc603e43d18157067e31c43cf86c90d961a1c0d3878b039e08bc06341a78d461e8c19f879f0bc614a4378833b065e0ce419b8b4d0a9e1dec0bf8755036a1dac0d3817d08861cfc1058593063a2d94327856d0f4a16f40c584dd18d5069e3bd8067051e0abc28087550e2201ec0fe81e681f31e842f185290b1207f419d833901ae1e9423f85550d961a1c11d8581169a15942a5877b0f3e096c1f386c70e2203e414782ad047e1d5207cc1fd063a073425d8755057e2bd206cc0c106da0cec19a8339066e03643d087a701f2035c3d2847f042e02c43d485d50a5215543658687047616045a685650a961dec3cf83fb04b60f9c363871104820c7425d810908c6141c39f8a8f06c2069a120c28f055a1d54110823f89a62bd211dc7a90a5202c42ea878b0476031c2b38292818f15c45808ce50f3e0f8c1f58129018e1c4211dc78b0ae21dec14d85b90ef61e2c19d833511162f9c3cf40f981b203043d387a302ae0cfc3cf84810162175427b8c710d961a1c11d87a1067e1e7c24080b10baa31c4369869f0f52073c07c8bee8477120405885d50f521e9c29587a106760ce42a78b4d0f1628643aa8221045e339454183eb05a21c42117c54f066a0ce413181e5818e0eb20e7c77b0f160a6c2b884430309055e23b848b02ad038e1d98423090215141db833f0f7e17a43e240d9818203643ed826101c6035c3ec847f039e1efc296855b0daa19bc0f283b3042f151421141e594d208ec18d85ed05ce0b943ee87710f260aa40da875c839f1f6c130833b067212042a583b30fba2d3429487930aae2d6c18a40e38fb609843eb833f0a5612143df8481076611e42ab824105d20b9c364872f0ee21a8c22c84e90f962d243ec40d981b20ecc2f484230a8e151431540d994d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2200ec01908ee004c03e85d5066e1d043db83f304ca121c3da87b309d2126c588876d0f76136427782f300661ee42c78c668033004c03e83350a0a2aea009c01300320074042836d06760cdc5b280ad07f6030405780b1017a2b2c0568085003a03040868035003e02bc19b801906da0fec19d8b65016235341f380dd06a2154c3de40bd810a0074060810d066e0d7c21583e714a902c604287c3067e1f82056c0191682007a034c7e708f61fb2009c0130033007401a84be8027007401a80b1003e0374042836d0676004c00c83370a0213dc060846f0aa6264c20c80691982061c0578d3b066e1d1c3e687e106a210242418ad0810b021424b801e810b0bb400f407b85962bda01ac227006a144c00f4035803a05242fc801e803b007400f403386760cd4135401d8bea14f421185f314d2007419d83390b46086c1148035018100762f980330c5a14f42b1827901aa2dec01985b700f6007404280f6803b0cd40098339003a032c1d68aa280f701ec2f98b0e815317243ec407b812600cc0c680ad066a004c00e824b048e09bc13d85f30b6e01ec1fc80cb017a220411085150152211203dc033031a16dc551822900f500ce280803309fa1354268865b16aa03da056c57b015902f61b68339003a0cdc08f8881083a0f040338aad1436049c50040ad8a7a2e82054c2b90f1617ac3bc408585ae2bd201ac0af006a0a7203dc14914d203040c380af0bc20a741678c90806b17840c3401f8066007c28081e48067007c019845b0291007e0198035010a02a404280ad012a024404c80c100f600d4019833500260ce400e833709ee1414280801f018e02f42a9821b07520e9c03385fb02da0bec18c83230276302a05ec0130672006419b816700ce342c1e08069049630d200fc50109ee02441b7836d003e004c00c83370832107468580ed00d2083c05e81650602071205ec09501320dbc00f81bf094e0712042c0ad018201ec05e8084818f2b445778aed153e27c44ef81d3018b07ac0188b08817b141419b8a590132024404a85050a0213dc19a8337069a2a545728031193e185c58289ef0cce29ea042c0ad01320212056c0ad006602f45348213044e02160198a690426052419d8339010902f606083370a0a264a056c0c1006a00cc19b89930a0a02a610d8148810b168c194407b86760cdc23b8489025e14bc23e8b63090a1d2a033c0670fbe102c39a406780ce1cbc204872c80cf103420787ca806b03040198187006a019c315807b090a0cfc0a4850b021a14a42b585d506760cdc28280af0bf611bc63887c30d921b2c3518b770d0e21dc183821d03ea348409a8323051e05da03dc0c100ce0434019814906da0cdc3e0850507f602bc1f38d4c80cf019c534850b00f502061b68553083101ee0338a69006a00cc03d859b018202bc2c4818706da0cbc2a9841914ce28cc5328a3f14c207441bd8409080e1bcc13f407b86760ce42ce40678066061c31580c10bba02ba01ac033006a13dc0a44035818200cc0c3862b06de007c01a829d044e17dc2728328806b177c27b8a68806700cc2f8822700ce00d410b807b0f0e09a45bc407b842e01942f880670eca04140bc874c806b00cc2f8806700ca00d43b287e50c2a01942f8822706de007c15881c2806b00cc032836f003e317c0df4033818e03e401982a5052e00d43c2817b0f3100d606080f9018e00cc1528297055600d415480d9061e0c4414780e314d217b419d8335066e01ec1f68751040a16041818aff178206d4364810b0e4e1d9c351863f040602041e58b650f0611fc0c5808515e20b1c2bc408589b202140ac85d280f714a406080e314d20cd419c80a902ae155c3648691018a01ea054c3350206159203dc5290182038c5348339066e02bc0ab81a70b022f040fa807b067e0f9c0f68ceb080a0eec3e6407b8eb206d43b782030e86140410c403586760ce4386870f0b022d342b2854f025100ce07c80c1018e038c53485ed01b202b42998033006a098403d87190efe02a444880bd019a1b2c2ac40cd86da1954343822b0b26110c05387d70a96161a05ec89104c20cec19c85690ae214943c9854b02ae1f5c2ab817f0daa1d743378317036a0b9c3b840a984c2326435686cb0d0e064203dc0c70182036407c80ad006600d413080e301a61b4c34f807b01fe1c3203dc0c1018e038c06c80f9015a00cc01a826101a61b5433786cb0caa0db453485ed0a6607f411580a700f60fac1f387150b0e152c0ab871b023a05fc2218709030a15c438781b50e160b9c06682770ded01ee06986cb0d0e14cc53485ed06760cd419c8595063a15a42b684bb0a4a035c1c781cf0aa100d61b680e314d217b41ff8533066e1f6c38f878507d6095c01a8c59062e1ccc17384590eea1f4427487e906a20b84554403584ae19b433586570d0e0e540c8403381f202b429980c1018e038c06c81fd06760ce405e80330f0a00d43cc8b4d0a961f8c0be807b015205fc2218763063a0afc1f18af682fb1f8c2c080c1018e038c53485ed05d20b9c399877517822e1c274886b041e127c69d403585ca15c401a87e300f602a40bbc4430b2502a6370866f019a05f438182770e9501ee12b80a7017e14e438186550cd6033201aca6906760cd419c8034806703e405685330182031c07182610ab202f406080c701c6) (ReplayFast.packedGroup 6 0x260a004ca47054a02641538b8900fe34ec54b8ae5142e072c60881a11826185c0c18ad9160a2c0c0a4800700120a6c5158cc518660d9a153c9fd08860a9404c82a714662e0c11542a7853629840ec86b70292286a152c26b13150a862c58212853f04d452f4243807e363400e8cab048508f62f684188313003c0c4416f8a3a3512088ccf916620d1a04ec02d013a04440b785fc82c314745f240c983962fd2040c0810191051627c809a81fb0f5406940e9807e36341a5839d0479027e27b83288077051401d8cb480b3016402780a1027603f404f80e904a605845ca40fb85de034a074c0371722013c23680e9077a094c1ee8572813f00dc07d809f1816346a14ecbc90b2e05aa14dc0f909c62e42064c03d167603241a44299807e0d2c6ca8348852f2e2410140e7824600ca026c0a1027631dc142804d01fa33b407381c4852b0f6c09340ef807a33cc59d8349003a32ac1ce80ef016a0ef2144c1eb0396183a008c1dd050a31dc1b881c3002207ba110c01d069232ac1a583830a9612cc6438221018107be0ee80a118ee3544144813b050a0dc41ee81ef188233b462281c2808f011c1a34189869206241a54239980608e42a78c9485270e4c05a42918946137a117c1cd045d00be0178d7082e305c4606410b8216070209cc53b02710a0607f85b284ff2d7c2e5857f07f5090e077824284ef00fc1a4834b01ee3652137c1530b760fa20e8c4a303a22f62136c02b06ca0a7a133ca8902b2263a02bc25108e2015a013c02704ce26b208ecbc9023a05aa133c9eb012a025c51984fd13162164532426394a609861b08a4683c72df42478b90828f098c20d402794be26b4013809514c613640308a5304c2031e4c58365148d01861b1898a804f298c0a3826b135a009c6278b85012e071c03089e712fe00ac5ea81e313d901860e38061107e261c5e981e3131901860e38985145e00ac5ea80c6804f136404b826113d628cc4c581a5004e018401589f884c32cec01e801d0692152c655839901de0ef422a80f8828f298c13589ad04da313c0a38097170a099c13089e913ca36644bf4261982a071c1308989107e28c2130c62704c109b613589ad13d6025c136898913f6009c518426d8c4e28ca135c0951359099e5178a450c4e279a019cbc9073600ca132cb3b003a00f41a481899b1e0622131c5110831098651c8a3b06ae261212fc1cb1465075e0e681d6824f152c093425d82c607cc36c40bf807e02fc1a4404790f20e7c0234003839a000a013c1a5004e0182009c1e102aa004c43f8b3284b7110c26442598732011e2338046841708c407b8349068e003c105844e84af0fa404142458a361afa11ac583046908f6228823c84870e741de42418a3e2e9211fc175037d028e1ce80a2847b12ac0bd423b83462b92040cb3b088e34345f1846901ee020211bc3db01b908d62c280d2845f068421e8b9c8433000410c422b83a60d12114c1d3000201d2113c6b1191d000630f80010c2d088e5948c10843b04cc2c58bd7044618741b48d46842710ec109421b894608da000c6510d362c14000421983a6311a06bc4a301ad06d630b861d0dc61a5c25e8cf08177074405d40eb837206d407580d2842f074c0d0860484130e8c1cd811e8007323c322800283130cb40404087873212ca023c4b317f500060e984a303d60dfc21780011632138433380870412137c0c48ca7008e0bd412242138062074c6958c9e841f31f42e5857f01a5006e69e801b041d08463188b9280670f3c019420f8a42345a060c3710181082e1eb838c840b0b342e842038e262e42100cd3b0cfd07e609b883483eb110c616404b92b6250c2ef804a83db257c4ae85d712b507965e285d90bc623f20e7c85b10ae177442941a7978a3504479419b861201a20cacd7917fe366c4534191913a252c4b885db1291046e68a811a831b0634480832712620a6449a418d861a2ebc4804187830e236a0c5c82d15c5061e47a85db11ed061602180a882ff0bbc4d1406f878e01ba0bec39f096105ee61780d28043008423a4157895a055a0bbc389077505b618481f882cb0f3408886c50dbd04866ae8120814b029409041598056090a0abc3d901a5055625781e11a0d05261ea8104826b12d407c412f87360e8c259412d883a343c20c401380261112094c01307a5049e00988a8823f004c45140db8026036a08ec01310f9039e00980e681df004c07740df8026037a087c013163d02de00980b6821b004c613410580262e6a081c013182d03fe009857681f3004c34140f7802612e2071c013162d03760098b2081b3004c5bf40d380260dca059c013016503360968a1a819710fc0ea85a0818f078c51d40c185fe070a05dc43d034202ea05ec127021d02ee2648003054a082a058c5e311d502be25781c4815b2dcc5be40a982aa0df40968c1c810b072c64640818a962eda03ec013186e12a45a94021802606540cd802080d3004c5e38d970b9d019e0d08996806b2df4064867a8067004c1b98ba91871007e20a8bc6803b0d6c6ba8358803308c45e44013802601f419d8335066e006423b850109ee11bc00f801d033a0424297401f802601f42fc80dd003211dc19d833709ee11bc05d85010c5a01a419a80810aa62afc55c8ab700ce1184054401d803a006400f848b07e61fa200fc74b08fe)) (q (ReplayFast.packedGroup 6 0x2ec6b44035807e01fc0f7402f94ce13e4014c007005d006e01f81590c21004652f8a6900922982003c0991466004419e800714ce006c6c884fd14c5006e008833d000e299c0088a3314ca07ac1bf8031067a001c0e9801b018a117c5c880348037229435e8290800729940018a66802328cc0268a4716fa10dc2178a65180a36445314009888600e2002c98b009a13640278081000a00245c2804315722e4c30b8b0500522fcc0a985bb144500260278a47000a0024026808114ca2e4c30b801b0022297c251806d19ea294a008cb930c2e2c141bf860f03d213640148153013e0044121401b89b22e4c30b8b050052054c1bf860f03d22b540508ac904860a6400d8082814319f4036837702ba0f1c56e8a270023006c14c4005801200140ec8ade800b013c0048081000a2e146bd4005809e291c0268081000a028401f81c709b201fc0ea80a919460a1409d819702320c1400881fa8153072c05c400580120764002400989fa01340278009157622842818a8880130134040800909b22b742468243159100260408b8501d20134040802500861364004848d048602a4512404f810201341bf8289009e28ca04fc37f0105013e281804e810701fc6198cc716d1013e027804d14c2027c00284a3198e020a002c02515b20014515409f809a013c5308a650946020c04ec1fd00fe297c09b80110171020e1988c790c2e219c52f404f94c201341bf8289009e09bc040c02d13f9013e026821103aa02e410881c709b200a4312804f0b620d0428184fd1991013e53281d9042100be03f8071013500b6016802e808f053c423403b95d62b9c4308ae8806f082c11880f9068e10b45b6402d80e20274016802f006e2e242788202805f00ec531802f007b13f4532402f94ce00ec531802d03b200f452381e31316011c0178a5e808f128c0168047086e312a01eca67043228cc0ec84a308860264625898a807700ec4c58a671b22013a01dca6710c222845328503146500b601d8a67005a298c01e848d14a5019e529815d14c500be01780598a0a29a2016c37f007a00b41448a32805b00b427f8a64805b00f40168043113e1424519403d9316294c01e804f813228ca01ec03d009b00ec533403d839600b4146403b8006085a01cc4a303b62c5201acacf04522b3200dc5190a3e0a2c00d40298dba020c1bf8ae08017324c0ff8acc8007000c038807f09f2026c0018037001613e425a8d6f01c6331c5be8a33086e13dc0e980770c3e1acc14f8be914d1002e001807100fe13e404d800b09e6000c27c8037089601c425a84bb00722df433d8035015a01641d285231466013c02681e903ce115c08a802903f228fa014cb8f15ad002e279800309f201c425d803700fe05240b38c33013605242258071052e19ec5c2817709ee01641fa8cf907ee33140c78831105e20cc5e385e30315000e01e826b006e12d400180ab09e6019c04b81ad1ade12ec005809f09ee16dc05d88df147e0c4c534400b854a010c09f803d0156025c01b8003096a038c6b7826b097600ec0ef808109e606b403381cd0e6e00a450d89fd14a60de4005413f853e000a01ec0bd0155000e135803d000602aa05dc4bb177e362456d400394c202f404b807f1316000c0b38c3304ae189431486af0c82194427981ad00ce04fc53180bb147d04fe0ef81cd1159000e05e803708960f0c09f84f300ce297c53186d1147e073421e8002817b025c51940ab84d6027201ec26b09f202f44d684f3035a00dc22584f300ce00f40a5814900fe059c6198d0d170a0fdc0808239104e1fe445780ab13f902f613584f9006e05244de8a93131e288401e814b017200dc05e8b851411000e1178003054606ba0acc39d0691013e25a804e80b32c2c0ba8638809f06fc5cb81e7050e0a145e740498842064201bc007148d00264cb8add1452061456b400789e229940ac807100fe00240fe809b09ee075c003829b00fe0564038800903fa087452f8a690542298a003c159001207f403881d700fe0874024807f03ae12ec0ac8071001207f410e81d3000e00dc027838b03ea0424115838f00b2059c61988b303ce222457983890209016627b81d7000e052402c8159001212ec53481b5177e084a10ecb89013505660ac81fd04d613cc0244067833e019a024c0491315056610e815909e6099c54a4159812e25ec27a815913b1087604c8095137902a60548ac683af085c25d81d7148e294c10e8a33010a186c33b8ca9054f13cc531421d948e19c41b080991315075e0eb821789e229920ebca53148e13e44d68a331626072604a898a836b229430f86b303a612ec5c48a7d04b506862c58d1f17d1060e0eb81c8828b080447c400789e2291c0038a64813b01fc0a24049809228ca003c007001213cc024c5ab14c5002627c8a32800f262c52389fd04d6001c5298a650132002409a8a3303a60a7c5c184f7043a29a2004c09900120124452809d024b04cc52f409d80120cc45308b8314be02745f6404986622a446218a9302660492004c00900920de40188c1d00fe05246194125982631ec04ec3c5036900260a48124800f00244c8800913320a94003800913021a044ca4007801226440048999054a0cc4004806d1302076422184f9131e13cc45289970c3e185c10b81a10d6619440038207098605240f48369013a) (q (ReplayFast.packedGroup 6 0x27c1a5803f068e363c196808b0046003c047804716fa141427e8cd7008603546b585410c7a013c13a809501a606ec0db8d3d031a0b640a781c11089010e000809319ae363c0458043017a048c0a8807913822be424f82c5050a34f42a3801080f300040498cd703d2262c22e8383184a092c128823307de0eac31b81a9018e0a142a7845f15c60b640e38078817b00040498cd71b1e022c08d8547017a117411980f3818e29a205ec0010126335c4e08af9093e0b1400840438002335c0a781c10086034c0f881f3036e06ec05e882d14c102f60498101131611741c1824b07de06a405e80a50189027e0008093069600fc1a38d8f065a022c0f4808f008e2df44c5809f0a0a053c0e08d81083a107c079863d032a2a6469489da81f3024c4de40f3870a2f6c1f740ed810e0fdc06940a58126029204ac3850d760eaa023c4f709e6011c67c8346808f13c402380ed000203fc02a8347012a13c42d340478002024c0238a6901e618dc1a389c109ce117411980c681e713c407640ef81260924126832a81db00dc2798b7d131629944d680931466298c67b8a5281d326b409289fc81cf024c5194047812613cc0818b7d16760d2c1a384f7035a00fc67c8bab14c6070402340e3977a0002066c001011603b4209807f0389031e0c880c70bc617742f48952818f031c2f085e712f1031e4a785d912a101e603c80c7032203342f185d90bce254203cc0930b862a6403c8206819b024c2108a3514e226bc00c8a6e818f024c0cf8a98818b20dc427805d0fe902fe46488c5090a231a05ec09305ba342416f40798c9e193430c868500f227846c989e28177016452f40b98136299a05bc093015102d61e780028167051c0b783be80a7092c0294087873e021a056c42114c1028e40f881d0bb6204a04fc001006e027c1ed815f0312028a04fcd63000101de282800102060f6c04f80f31ac6019c61b8077077d028e0908d5e814312d4533409f800201541ed8d6501a6166407940599436009406683c700f2187c30d861d0d6619dc34b8a65164e298c04f81a100b1027e01280cd00f2186c33b8b2314c9024e049800080c3000420283e3021a024c04f8037135a02a407c84b7079e0284282800300c2048c048898b0056128403c861f0d66028c2c484c514c9028e07c84b7079e1414001806102462db41c7834308862992048c0910001028600080a10b5202444c580a9014602ae1b28a628153097c4d640a3879e34644db89b51a7e26ca050c33d01460534050811c814703e425080330246028c052ca850305028e19e820114ca130c35a862118f226b2050c3cf029a05ac14e823c813f297c09a809d89e2000404e8093146e021430d86770122262c53a8b2709e629ca04ec001011e26c204dc1d30641026605980b707f9025e24b8491181d02561ae846b02f9020e1fe89f30805015e251805681032ef41608bcc80ff0c0408b816880ef057c052406f994a18dc4e0819909c603ec36c406d8bae2072033c24b049e094406d812c803711dc1f18091006e055c03380c70a0227044d68111076a06b4066801b016a188a033c037131628cc03386d903d226b40e58b2c80cf054c50d8a3300ce03344d64067834a01bc4d6406197920e0c61c405783a6353c5c6404f8a7a16ca026c8e5081223b201ac0350bce178447f40498892113459a805708e21b64126817b02d1010e1968bce807713341fd4039976a021201bc08f000100d647085d911bd00be2a38280805b04ec06740278876089c5934001800227aa00cc1d30071000e00c80d28003000c000807f004e0132014c5e712bd0066178841900170f642be80d28007002c53180030079002e00c80038976002c00180bd012a21644c54019803200a42788a668053000c00cc0190016025c519809500c2189a00cc4d908ee002c1f18a650032294c07782648033002c00c8a4704da072200cc0bd0015002600486b1164d002e00089ac801310ec2604007896608fc2924005892e124458584348003000428180288003001c000800513322a5c01a8005001200b45c28a16800b002c01784a300020024003800500321b941d0843716da2f241928589024602e40ed84c6803300045198a47000e262c306850914c5002e0008007000a0024017802d13022824012803b141a006401b8123142201cc30b867d02ba002a01dc001005a282400389810c1a002e2848a14800300bc1bf8007005a07ac00581d30c1e2604005802f085e10dc00486e5005e0dfc0f581d30c1e07f400389910002229201cc0770c862c92005c0071332002c0178bdd0c4a18640048007000a2e1455e80e718f1002e0168a16801300240144001805e001c000898e8013297c0058081000e00bc1bf800514ca291c2518d771436354c04e886318f2190c0044035957a18346ab400b805a27f4003807100fe026c01f8007000a00bc26c8035001636341a58039198e010c6c683a5007e0d2c28580a304ee049c25981dd050200746558cf90076070c0b883b90822340c0ca825305760ad405f822504f9010e0038005006a002c6c6803f069600e401784d904ee088201cc007000a028c14a4035800e262a005c5090016331c012802f00e6185c33e806680170094003800501c6128401a88630016142c01c400b804a00bc56c8acd15ca290c1b1800a8073) (ReplayFast.packedGroup 6 0x50c009836514ca27f45318a3f0a0a04c4534404194ce27f410d8a608067004c532400f8076003c029816b080600cc0518c9b008100ce0298403071e003c055803b000601bc03b80331905014e0098003001e0424055803b006e162408e8053017216bc0828c890101014e037801d0026011c0528c8d0c3e1acc12d823b017e29e2007c0ab006e004c2798505001e014c5e4812907fa3144201827f07a20f5402d805f0106149402380a50a7a29a466281ce80bf025c282800f00a604a41fe8c5108062f241ea805b09e609fc055803314d233140e78849040a212a02dc013019e15242da8c890579014e27980ab0076000c0378013071e014c1a28c83086e03a41b0805f01460e0c02d8d430746047a02dc013007613cc1c780ab00de014c001834501d2320c1b0805f0146141408b81b300b5017e56780d71599016e051845d0a2a2d1c05e854701e5014e05580338396039a007c50509e600ec03780f100b6003c019820f00ce014c031812f0746030c5a280d31912028c1fa80df00be040405d807c80c701bc02d803301e200ec1fe806307a2017c57980a280a7014c060405f81ce0d8402f406380de039c07880630155019e5bd865d080501360cd8b530111003e1ef85bb001e03f41ea80990866082201dc003148d00c60188056802713c42808013009a0f3c05a806716d600ea026c013009a30940bb803a809b140427e84f1041e01bc01b89ad0026000c03b809d14c6068c00e804d11cd03060708106813b027453140bb8176257c10688c2813b2b8407f8ac880fb031c571401389fa140400184f1195602a4051855f095e043406e801300fa033466180c1192213540638041158101f6278807d19ae02ba03bca6306ca048203ac43100ed015e0388057003601ba02bc05714ea027403a81cb02aa10dc301409d80ae29d404e8a1b155a04ac06584fd14e5027603a81cb07aa03f408c8d1880af027403a8bd314ed00c60428617006201ac198805706f630aa05bcc0913590106037803714c626b41b280e7016e02145da81a3022a18ec0f4804100f104762f98cd881d7038408e40bb817622fc20488c08177103c106895680a30144276824d08e502ae01b89ac80ef12bc67781c503c203aa02ccbf714a5006e4d680e70396006c03b80ab180e000c11b82008037039c0e580610176049c00d805881f3039c042861b0c260d94092401b81ce021430d86130036298c07c8a528037006c531412781ce021430d8677163a29b205dc4fd01ce072c03080ba824b33f407c8a5a82430d8c55b40e581ca047613d81068237023453140918396024201fc495032609e401f410184e6041a02dc05b020100fe02d803e804b016c012401d80b6007208cc371099903361b880cc822f000c14e4115965a039a000c08d0001009e01380e68227074407340ff8b3e039a07ccaa701cd01b60368d5481c701545dc409381c60acc07f409181f207344da405f80be00dc4e8405f80be01be048898a80bf000c55b805b00be018c221899309fa2b3201ac035030d000603780008037024c00d800082230594000408181020002087c09316c1040e12e800081d703ac00040138026000207fcbcd000103ee699800081eb348c00040ed82da0002074c093063d03260d58000818b268c00040bd812608ca05cc0930b5101460288000815318dc00040a39382000204fc15b0001025636c8000811f1ae4000408d8dae0002045cbc3000102265d38000810f024c2864079811a000203ac093146d01b60f8800080ab07dc000404981260caa023c09303cd010e0f98000807f024c0d84025812606a200ec093035900660af8000801f0224000400580aa0002001c0010122262c001808f1359000e0498a3300060014531844d086e299404d84f314cd001600280c901cd001e6588000800b001c0028a62800f024c0008003086e11345198a5314ca1b5c05c4005800a299c049800101ce01c40548a5300aa27040038a6502fe043a003c00113820094001843700ea187c59686b303d2130c36c84a101f500160498a3309b2000c21b809b0002000c5298a650c6e132c14980488007024c0008b7d1316011c047800314c602a44d68a671466167c529801d10c229946b082ef175a1b62001c505068e003c00183f5010e034a001c001068e0d2c0068005011a000c023820f001e00641cf839916162eec11a8301010e001c62680fd04820acc07940199ad6014c04380fc801f0004023800306960034002808d16fa00fc0808347011e262c6c784fd001e0ec46b5854100a60eac04a80d300320e1c14281b9014a03d406240198126048c5348a3314ca26b453380190b16297a008c0a3002220942f38816802317642f08814801f0004001834709fa00bc023820f06960034002808d007e2c2c04780e9001e053c08981bd00f60042011c81f00da206a007c347000613f40178047041e0654534400380020d2c0068005011a00fc1a3808f008e35940b1800f065a053c0e085cd14d2363c27e802f032a150431e80950005003e1188346800b0004023808b001e14140028cbb00163602002c0010046010c045834b007e0d1c612800f0a0a011c66b808f175212dc07683d507ea001403c8ae313ae33140ca4079905a33144d64043801e0d1c1cf839901da047a011c347001e0e7c12c400f8002)))) (q (q (ReplayFast.packedGroup 5 0x72c003819d0592294a000c06f000e17540028011018e0004107808f0015004601f80a8801b0114073400780de0044003800d0026005447d85e911e900562f285e711e5004e00388dd11be178c46d400d8346001c00880c70baa000c02680f71b060a9c0058c37049e040c0478ba3002a003400b8021015e071404382f1093e05841df4011802201bc2ea80bd1922001c01180570202004c00c801e8047175417e80230015006602e80188047031400b80928033006441285e3104500662ec85dd1041004e0f6805d0045004603785d5021e09cc13480070022004c02e801905f6175402d801f803e17642f18966803f25942ee896880331754087826904e6004c02e895d0baa043c1348273002601744ad85d5021e09a4139801300ba175c4af85d505f6016a009c013103a201c40d81790bae1ffc032881e80270bec2ea801310421774412801f01b5004e2ec85e31046202403281791001004600380570022001c47480b111cd00462ea82fb017a000c0088019033500460b484170146098a003c00f0baa01bc01b80d5008e014c01a805f000e004407780bd04ea012410a810105ee158c6b58079012a2e8c28e85270a7e00540068017077611d406881c5037a01ec1b8803310be226c44788951082226444988870ad60e0426d842880231754023803500be01bc001801101ca028c1318012800f1754023803500be00dc25a8055000e13c4014804280bf2d4c0448c72806b011c03785d501d600d40cd8010806b09d4087401180de00d4008805d0025016e00f81050baa002a023c037008201ba003c055096a1754024806f006a004c082805d002209ec064800701c201fc0364043808601e418580170506011c0df4007801e0134003810509e6158428e85190a360f8407d8472809b0134107405181da007c03c402981ea09d427986a10a360142009c029128a004c4a34029805225742f089688053176c014400b80d2002c2e6404984ea012202bc1e5034d014e056800f14bd01161898a3e8083000c00d8a468067003c09181808063072c4d640138bb2250a007c003148e02ac009806f00622994001826306ca298c0468a670946014c50d802b0662003c091807300c2185c6968a60806300cc055804101ce33f4018811b14cd01060298a1b00de00ac073800f0246004c02080a7006e26b403980570d86306407c86170a6e00cc0188439008a29742798a58808b19f403783e3008a0dd41998355094a145a020c0ab00a6286c037833101ce004c03881cb00ae006c53289fd02220102029c0e7001e004c0a080fd135a014c53280310141014e07e84a100de003c0a089ad027a) (ReplayFast.packedGroup 4 0x95447388e302722342003c00f006e001400085d509e2002c0178549000e038a005c00f000217542788280800f0a140078123038219e4040400580de039c00980010016001c00280150032007c01b8003135a00442df8a51010a186c27e8677163a29ea00fc4d51195004601b89ad0006292c0088b2f14ae07a405484fd00e9006601b80308027067c073400b8baa021c0078007000a00542ea8003000235fc01782810a7a127c00980a3006e039c04880ab1726187434b800b0a9205bc2c4805315e60fc450d802d0031004e00985d5000611d4077805304c6012a00cc037000600042c489ad0122002c5c9861f0c36187435986770d2e00643538a0514ea04cc5cf401994fe29446828a06802b00dc0204013801e00042ea8244800b00042ea8575186e36045d1800f000217545af8b4b049e023c00b80050aea360461b8013002a07141b880b2802b16b426783930a49004e2ea8001169609345af808f049e091c00b808a800f01bc00e84fd000d004601c8d36800f01bc00e8493000d002e0078a6f149229c4221809a800f000c000803700de162405480e7135a072c1318a65045a291a000c5d5000203bc0038271004a01ba000c06f0002039c01b8003000e06744d681cb1726186c309800b148a09845e8400b800201bc01b89ad01ce)) (q (ReplayFast.packedGroup 3 0x2924538811314d9001e51f800714ca00ac0138a7b192602aa003c003149e29342c881a3003a04240a240058a0a13dc28080030b1200140078a6f149229c40048a6c800b000c5238a65004e298a000c001001a02ac03780e7044632e2000c00509e20014279800f0baa000c0008d7f000e039c037801d033e002c16b82011085002e00080050022003c0058007000a00042ea80e30af60b0c027884c8017001402a800a80230b3415b80e28017000400285d501b2014400b8080800f003c000800705820b4c2ea8123006e000c002806f051e13c4279802f003a020425a806d011219e40b981c10216280c04f81a306ca) (q (ReplayFast.packedGroup 2 0xe00581cb191a186c33b800314ce02341318b228017072c646861f0d66185c038801b066201ac147803d0946026c59284410872002c3328a608017003c0008a6b06f6087c1e485fe80131404532400781ce01bc0388a6306ca02da002c005000229a2002c06f001e000c51f850109ee1414002800714de) (ReplayFast.packedGroup 0 0x55803b00de039c00280070016000c000808d00b1000600080091501))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18145 : (runProg 6 (evenMask 217) (s18145,get4 s18145 0) p18145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [42] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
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
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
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
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h16 h38 h44 h72 h80 h82 h85 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u103 := (R u120 (R u104 (R u72 Z2047 72) 104) 120)
  have u102 := (R u120 (R u104 (R u72 Z2053 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2056 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2057 72) 104) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u89 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u59 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u123 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u18 := (R (R (R (R (R Z7404 u16 16) u44 44) u80 80) u82 82) u108 108)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s18145 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4963,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1203,(R (R Z7197 u16 16) u80 80),Z1203,Z1203⟩,(R Z2380 u102 102),Z3321⟩,⟨⟨Z317,(R Z5154 u100 100),Z317,Z317⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z7488 u16 16) u80 80),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2656,Z3645⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5431,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u91 Z1591 91),(R u120 (R u104 Z2899 104) 120),(R Z4096 u112 112)⟩,⟨⟨(R u18 Z905 18),(R (R Z6757 u44 44) u108 108),(R u18 Z905 18),(R u18 Z905 18)⟩,(R u57 Z2067 57),(R u121 Z3144 121),Z4448⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5054,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u120 (R u72 Z1243 72) 120),(R (R Z7336 u44 44) u108 108),(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,Z2438,Z3380⟩,⟨⟨(R u65 Z437 65),Z5181,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1511,(R (R Z7690 u44 44) u108 108),Z1511,Z1511⟩,Z2700,Z3763⟩,⟨⟨(R Z670 u69 69),(R Z5550 u100 100),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1636,(R u121 Z2940 121),Z4184⟩,⟨⟨(R u18 Z1002 18),(R (R Z6910 u44 44) u108 108),(R u18 Z1002 18),(R u18 Z1002 18)⟩,Z2161,Z3193,(R Z4528 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5081 u112 112),Z88,Z88⟩,⟨(R u27 Z1371 27),(R (R Z7438 u16 16) u80 80),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2558,Z3489⟩,⟨⟨Z499,(R (R Z5270 u100 100) u112 112),Z499,Z499⟩,⟨Z1535,(R (R Z7753 u44 44) u108 108),Z1535,Z1535⟩,(R (R Z2774 u38 38) u56 56),Z3833⟩,⟨⟨Z706,Z5705,Z706,Z706⟩,(R Z1734 u38 38),(R u121 Z2975 121),(R Z4276 u100 100)⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z6979,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R Z2222 u123 123),(R Z3232 u59 59),Z4600⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5109,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z1401 27),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2600,Z3579⟩,⟨⟨(R u91 Z544 91),Z5372,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1552,(R (R Z7825 u44 44) u108 108),Z1552,Z1552⟩,(R Z2830 u56 56),Z3879⟩,⟨⟨Z766,(R Z5778 u100 100),Z766,Z766⟩,Z1822,(R Z3100 u123 123),Z4352⟩,⟨⟨(R u85 Z1130 85),Z7035,(R u85 Z1130 85),(R u85 Z1130 85)⟩,Z2325,Z3274,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4988,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z7231 u44 44) u108 108),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2388,Z3337⟩,⟨⟨(R u72 Z331 72),Z5159,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1483,(R (R Z7645 u44 44) u108 108),Z1483,Z1483⟩,Z2663,Z3665⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5448,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u91 Z1598 91),(R u120 (R u104 Z2904 104) 120),Z4132⟩,⟨⟨(R u27 Z945 27),(R (R Z6784 u16 16) u80 80),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u121 Z2102 121),Z3158,Z4468⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z5058,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1324 18),(R (R Z7379 u44 44) u108 108),(R u18 Z1324 18),(R u18 Z1324 18)⟩,(R u57 Z2490 57),Z3388⟩,⟨⟨Z462,Z5191,Z462,Z462⟩,⟨Z1515,Z7699,Z1515,Z1515⟩,(R u101 Z2729 101),Z3792⟩,⟨⟨Z678,Z5593,Z678,Z678⟩,(R Z1656 u80 80),(R u57 Z2947 57),(R Z4216 u100 100)⟩,⟨⟨(R Z1036 u82 82),(R (R Z6935 u16 16) u80 80),(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R Z2165 u108 108),Z3200,Z4548⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5086,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1380 91),(R (R Z7447 u16 16) u80 80),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2573,Z3510⟩,⟨⟨Z505,Z5324,Z505,Z505⟩,⟨Z1539,(R (R Z7777 u44 44) u108 108),Z1539,Z1539⟩,(R (R Z2779 u38 38) u56 56),Z3858⟩,⟨⟨Z716,(R Z5735 u112 112),Z716,Z716⟩,(R (R Z1760 u100 100) u102 102),(R u121 Z2979 121),Z4296⟩,⟨⟨(R u18 Z1106 18),(R (R Z6994 u44 44) u108 108),(R u18 Z1106 18),(R u18 Z1106 18)⟩,(R u37 Z2287 37),Z3251,Z4620⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z5131 u112 112),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u91 Z1421 91),(R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2626,Z3614⟩,⟨⟨(R u91 Z554 91),(R Z5379 u100 100),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1559 27),(R (R Z7831 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u120 Z2839 120),Z3883⟩,⟨⟨(R Z773 u80 80),(R Z5788 u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u37 Z1885 37),Z3105,Z4376⟩,⟨⟨Z1148,(R (R Z7073 u16 16) u80 80),Z1148,Z1148⟩,Z2342,Z3283,Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5000,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u120 Z1234 120),(R (R Z7258 u44 44) u108 108),(R u120 Z1234 120),(R u120 Z1234 120)⟩,Z2420,Z3352⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z5171,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1501,(R (R Z7667 u44 44) u108 108),Z1501,Z1501⟩,(R u120 Z2678 120),Z3716⟩,⟨⟨Z643,(R Z5474 u112 112),Z643,Z643⟩,Z1617,(R u57 Z2917 57),Z4148⟩,⟨⟨(R u91 Z970 91),(R (R Z6841 u44 44) u108 108),(R u91 Z970 91),(R u91 Z970 91)⟩,Z2135,Z3178,Z4484⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5070,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R Z7425 u16 16) u80 80),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,(R u121 Z2529 121),Z3437⟩,⟨⟨Z478,Z5196,Z478,Z478⟩,⟨Z1527,(R (R Z7715 u44 44) u108 108),Z1527,Z1527⟩,(R u101 Z2738 101),Z3813⟩,⟨⟨Z688,Z5606,Z688,Z688⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2951 57),Z4232⟩,⟨⟨Z1040,(R (R Z6941 u16 16) u80 80),Z1040,Z1040⟩,(R Z2169 u108 108),Z3204,(R (R Z4564 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5093,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1390 91),(R (R Z7451 u16 16) u80 80),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2584,Z3550⟩,⟨⟨Z509,(R Z5342 u100 100),Z509,Z509⟩,⟨Z1543,Z7787,Z1543,Z1543⟩,(R u120 Z2790 120),Z3862⟩,⟨⟨(R Z723 u80 80),Z5751,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1773,Z2998,Z4320⟩,⟨⟨Z1110,(R (R Z7002 u44 44) u108 108),Z1110,Z1110⟩,(R u101 Z2307 101),(R Z3262 u123 123),Z4640⟩⟩,⟨⟨⟨Z247,Z5136,Z247,Z247⟩,⟨(R u91 Z1425 91),(R (R Z7477 u16 16) u80 80),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2642 u123 123),Z3620⟩,⟨⟨Z565,Z5388,Z565,Z565⟩,(R u27 Z1570 27),(R u120 (R u104 Z2888 104) 120),Z3930⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5850 u112 112),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 Z1901 101),(R u57 Z3112 57),(R Z4396 u112 112)⟩,⟨⟨(R u85 Z1186 85),Z7163,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R Z2353 u38 38),(R u120 Z3299 120),Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5020 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u72 Z1239 72),(R (R Z7296 u16 16) u80 80),(R u72 Z1239 72),(R u72 Z1239 72)⟩,(R (R Z2429 u103 103) u112 112),Z3373⟩,⟨⟨(R u104 (R u72 Z398 72) 104),(R Z5176 u112 112),(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1505,(R (R Z7672 u44 44) u108 108),Z1505,Z1505⟩,(R u120 Z2686 120),Z3747⟩,⟨⟨(R Z665 u69 69),Z5496,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1630 u16 16),(R u121 Z2931 121),(R Z4164 u112 112)⟩,⟨⟨(R u91 Z980 91),(R (R Z6866 u44 44) u108 108),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2148,Z3184,Z4504⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5074,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1358 u82 82) u89 89),(R (R Z7430 u16 16) u80 80),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,Z2547,Z3445⟩,⟨⟨Z495,Z5253,Z495,Z495⟩,⟨Z1531,(R (R Z7749 u44 44) u108 108),Z1531,Z1531⟩,(R u101 (R u85 Z2746 85) 101),Z3823⟩,⟨⟨(R Z694 u16 16),Z5682,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2955 57),Z4256⟩,⟨⟨(R u85 Z1077 85),Z6971,(R u85 Z1077 85),(R u85 Z1077 85)⟩,Z2214,Z3209,(R Z4584 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5100,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1397 27),(R (R Z7457 u16 16) u80 80),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2591 u82 82),Z3569⟩,⟨⟨(R u27 Z522 27),Z5361,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1548,(R (R Z7820 u44 44) u108 108),Z1548,Z1548⟩,Z2806,Z3868⟩,⟨⟨(R Z748 u16 16),(R Z5767 u100 100),(R Z748 u16 16),(R Z748 u16 16)⟩,(R (R Z1812 u100 100) u103 103),(R (R Z3075 u44 44) u59 59),Z4336⟩,⟨⟨(R u18 Z1114 18),(R (R Z7018 u44 44) u108 108),(R u18 Z1114 18),(R u18 Z1114 18)⟩,(R u101 Z2316 101),Z3267,(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z5148 u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1429 91),(R (R Z7483 u16 16) u80 80),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2649,Z3639⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5406,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,(R u91 Z1584 91),(R u120 (R u104 Z2895 104) 120),Z4064⟩,⟨⟨(R u18 Z894 18),Z5872,(R u18 Z894 18),(R u18 Z894 18)⟩,(R u37 Z1971 37),(R u121 Z3137 121),Z4424⟩,⟨⟨Z1194,(R (R Z7192 u16 16) u80 80),Z1194,Z1194⟩,Z2374,(R u120 Z3308 120),Z4921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4967,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1206,(R (R Z7198 u16 16) u80 80),Z1206,Z1206⟩,(R (R Z2381 u102 102) u112 112),Z3322⟩,⟨⟨(R Z322 u8 8),(R Z5155 u100 100),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1475 85),(R (R Z7636 u44 44) u108 108),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2657,Z3649⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5432,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u91 Z1592 91),(R u120 (R u104 Z2901 104) 120),Z4112⟩,⟨⟨(R u18 Z906 18),(R (R Z6772 u44 44) u108 108),(R u18 Z906 18),(R u18 Z906 18)⟩,(R u121 Z2093 121),(R u121 Z3149 121),Z4452⟩⟩,⟨⟨⟨Z35,Z5055,Z35,Z35⟩,⟨(R u120 Z1245 120),(R (R Z7355 u44 44) u108 108),(R u120 Z1245 120),(R u120 Z1245 120)⟩,(R (R Z2458 u16 16) u44 44),Z3382⟩,⟨⟨(R u65 Z441 65),Z5182,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1512,Z7691,Z1512,Z1512⟩,(R u37 Z2703 37),Z3784⟩,⟨⟨Z671,Z5587,Z671,Z671⟩,(R Z1653 u80 80),(R u121 Z2942 121),Z4188⟩,⟨⟨(R u18 Z1005 18),(R (R Z6917 u16 16) u80 80),(R u18 Z1005 18),(R u18 Z1005 18)⟩,Z2162,Z3194,Z4532⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5082,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1372 27),(R (R Z7441 u16 16) u80 80),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u18 Z2560 18),Z3491⟩,⟨⟨Z500,(R Z5276 u100 100),Z500,Z500⟩,⟨Z1536,Z7755,Z1536,Z1536⟩,(R (R Z2776 u38 38) u56 56),Z3835⟩,⟨⟨Z707,(R (R Z5710 u100 100) u112 112),Z707,Z707⟩,(R Z1735 u38 38),(R u121 Z2976 121),Z4280⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R (R Z6985 u44 44) u108 108),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,Z2276,(R Z3233 u59 59),Z4604⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5113,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u27 Z1402 27),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2616 u59 59),Z3589⟩,⟨⟨(R u91 Z546 91),(R Z5373 u100 100),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1553,(R (R Z7826 u44 44) u108 108),Z1553,Z1553⟩,(R u120 Z2833 120),Z3880⟩,⟨⟨Z770,(R Z5782 u100 100),Z770,Z770⟩,Z1828,(R (R Z3101 u108 108) u123 123),Z4360⟩,⟨⟨(R u85 Z1131 85),Z7036,(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2329,Z3276,Z4684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4995 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z7238,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2389,Z3339⟩,⟨⟨(R u72 Z334 72),Z5162,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u85 Z1493 85),Z7648,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2667,Z3670⟩,⟨⟨Z618,Z5452,Z618,Z618⟩,Z1603,(R u120 (R u104 Z2905 104) 120),Z4136⟩,⟨⟨(R u27 Z954 27),(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u121 Z2106 121),Z3172,Z4472⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5061,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1330 u25 25),(R (R Z7380 u44 44) u108 108),(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R u121 Z2516 121),Z3432⟩,⟨⟨Z471,Z5192,Z471,Z471⟩,⟨Z1516,(R (R Z7712 u44 44) u108 108),Z1516,Z1516⟩,(R u101 Z2732 101),Z3799⟩,⟨⟨Z679,Z5595,Z679,Z679⟩,(R Z1657 u80 80),(R u57 Z2948 57),Z4220⟩,⟨⟨(R Z1037 u82 82),(R (R Z6936 u16 16) u80 80),(R Z1037 u82 82),(R Z1037 u82 82)⟩,(R Z2166 u108 108),Z3201,Z4552⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5088,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1381 91),(R (R Z7448 u16 16) u80 80),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2578,Z3515⟩,⟨⟨Z506,Z5326,Z506,Z506⟩,⟨Z1540,(R (R Z7778 u44 44) u108 108),Z1540,Z1540⟩,(R u120 Z2780 120),Z3859⟩,⟨⟨Z717,(R Z5736 u112 112),Z717,Z717⟩,(R (R Z1761 u100 100) u102 102),(R u121 Z2980 121),Z4304⟩,⟨⟨(R u18 Z1107 18),Z6995,(R u18 Z1107 18),(R u18 Z1107 18)⟩,(R u37 Z2290 37),(R Z3258 u123 123),(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5132,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1422 91),(R (R Z7474 u16 16) u80 80),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2632,Z3615⟩,⟨⟨(R u91 Z555 91),(R Z5380 u100 100),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1560 27),(R (R Z7832 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u120 Z2841 120),Z3886⟩,⟨⟨(R Z774 u80 80),(R Z5796 u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,(R (R u37 Z1888 37) u38 38),(R u57 Z3106 57),Z4380⟩,⟨⟨Z1158,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z1158,Z1158⟩,Z2345,Z3291,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5005 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u72 Z1235 72),(R (R Z7272 u44 44) u108 108),(R u72 Z1235 72),(R u72 Z1235 72)⟩,Z2421,Z3353⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R Z5172 u112 112),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1502,(R (R Z7668 u44 44) u108 108),Z1502,Z1502⟩,(R u120 Z2680 120),Z3718⟩,⟨⟨Z647,Z5479,Z647,Z647⟩,Z1621,(R u57 Z2923 57),(R Z4152 u100 100)⟩,⟨⟨(R u91 Z971 91),(R (R Z6849 u44 44) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,(R Z2139 u44 44),Z3180,(R Z4488 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5071,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u121 Z2532 121),Z3439⟩,⟨⟨Z486,Z5216,Z486,Z486⟩,⟨Z1528,(R (R Z7716 u44 44) u108 108),Z1528,Z1528⟩,(R u101 Z2740 101),Z3816⟩,⟨⟨Z689,(R Z5616 u100 100),Z689,Z689⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2952 57),Z4244⟩,⟨⟨(R Z1041 u82 82),(R (R Z6942 u16 16) u80 80),(R Z1041 u82 82),(R Z1041 u82 82)⟩,(R (R Z2193 u44 44) u59 59),Z3205,(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5095 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2588,Z3563⟩,⟨⟨Z510,Z5355,Z510,Z510⟩,⟨Z1544,Z7791,Z1544,Z1544⟩,(R u120 Z2792 120),Z3863⟩,⟨⟨Z724,Z5752,Z724,Z724⟩,Z1775,Z3052,Z4324⟩,⟨⟨Z1111,Z7006,Z1111,Z1111⟩,(R u101 Z2310 101),(R Z3263 u123 123),Z4644⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z5141 u112 112),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1426 91),(R (R Z7479 u16 16) u80 80),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2644 u123 123),Z3632⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z5400 u112 112),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u27 Z1571 27),(R u120 (R u104 Z2891 104) 120),Z3942⟩,⟨⟨(R u65 Z872 65),(R Z5851 u112 112),(R u65 Z872 65),(R u65 Z872 65)⟩,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R u57 Z3118 57),Z4400⟩,⟨⟨(R u85 Z1188 85),(R (R Z7173 u16 16) u80 80),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R Z2354 u38 38),(R u120 Z3301 120),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5039 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u120 Z1240 120),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u120 Z1240 120),(R u120 Z1240 120)⟩,(R (R Z2430 u103 103) u112 112),Z3375⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R Z5177 u112 112),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1507,Z7674,Z1507,Z1507⟩,Z2688,Z3756⟩,⟨⟨(R Z666 u69 69),Z5509,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1631 u16 16),(R u121 Z2932 121),Z4168⟩,⟨⟨(R u91 Z982 91),Z6870,(R u91 Z982 91),(R u91 Z982 91)⟩,Z2150,Z3186,Z4508⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5076,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z1363 27),(R (R Z7431 u16 16) u80 80),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2553,Z3446⟩,⟨⟨Z496,Z5255,Z496,Z496⟩,⟨Z1532,(R (R Z7750 u44 44) u108 108),Z1532,Z1532⟩,Z2753,Z3824⟩,⟨⟨Z703,Z5684,Z703,Z703⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2956 57),Z4264⟩,⟨⟨(R u85 Z1083 85),Z6972,(R u85 Z1083 85),(R u85 Z1083 85)⟩,(R (R Z2217 u108 108) u123 123),Z3210,(R Z4588 u100 100)⟩⟩,⟨⟨⟨Z141,Z5101,Z141,Z141⟩,⟨(R u27 Z1398 27),(R (R Z7458 u16 16) u80 80),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2592 u82 82),Z3570⟩,⟨⟨(R u27 Z529 27),(R Z5366 u112 112),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1549,(R (R Z7822 u44 44) u108 108),Z1549,Z1549⟩,Z2824,Z3873⟩,⟨⟨Z761,(R (R Z5771 u100 100) u112 112),Z761,Z761⟩,(R (R Z1813 u100 100) u103 103),(R (R Z3076 u44 44) u59 59),Z4340⟩,⟨⟨Z1115,(R (R Z7021 u44 44) u108 108),Z1115,Z1115⟩,(R u101 Z2317 101),Z3268,(R Z4664 u112 112)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R Z5150 u100 100) u112 112),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1430 91),(R (R Z7484 u16 16) u80 80),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2650,Z3641⟩,⟨⟨Z593,Z5415,Z593,Z593⟩,(R u91 Z1585 91),(R u120 Z2896 120),Z4076⟩,⟨⟨(R u18 Z896 18),(R (R Z6724 u44 44) u108 108),(R u18 Z896 18),(R u18 Z896 18)⟩,(R u37 Z1972 37),(R u121 Z3138 121),Z4428⟩,⟨⟨Z1199,(R (R Z7193 u16 16) u80 80),Z1199,Z1199⟩,(R (R Z2376 u102 102) u112 112),(R Z3313 u112 112),Z4925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4979,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1212,(R (R Z7199 u16 16) u80 80),Z1212,Z1212⟩,Z2382,Z3326⟩,⟨⟨(R Z323 u8 8),(R Z5156 u100 100),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1481 85),Z7640,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2661,Z3661⟩,⟨⟨(R Z615 u108 108),Z5441,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u91 Z1596 91),(R u120 (R u104 Z2902 104) 120),Z4116⟩,⟨⟨(R u18 Z909 18),(R (R Z6781 u16 16) u80 80),(R u18 Z909 18),(R u18 Z909 18)⟩,(R u121 Z2096 121),(R u121 Z3150 121),Z4460⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5056,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u120 (R u72 Z1246 72) 120),(R (R Z7363 u44 44) u108 108),(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,(R (R (R Z2460 u16 16) u40 40) u44 44),Z3384⟩,⟨⟨(R u65 Z450 65),Z5184,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1513,Z7693,Z1513,Z1513⟩,(R u37 Z2708 37),Z3786⟩,⟨⟨Z676,Z5590,Z676,Z676⟩,Z1654,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4200⟩,⟨⟨Z1008,Z6922,Z1008,Z1008⟩,Z2163,Z3195,Z4536⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5083,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7444 u16 16) u80 80),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2568,Z3496⟩,⟨⟨Z501,(R Z5317 u100 100),Z501,Z501⟩,⟨Z1537,Z7756,Z1537,Z1537⟩,(R (R Z2777 u38 38) u56 56),Z3840⟩,⟨⟨Z714,(R Z5715 u100 100),Z714,Z714⟩,(R Z1737 u38 38),(R u121 Z2977 121),(R Z4288 u112 112)⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z6988,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u37 Z2278 37),(R Z3234 u59 59),Z4612⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5115,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u27 Z1403 27),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2618 u59 59),Z3596⟩,⟨⟨(R u91 Z548 91),(R Z5374 u100 100),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1554 27),(R (R Z7827 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u120 Z2834 120),Z3881⟩,⟨⟨(R Z771 u80 80),(R Z5786 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,Z1834,(R (R Z3102 u108 108) u123 123),Z4364⟩,⟨⟨Z1141,(R (R Z7070 u16 16) u80 80),Z1141,Z1141⟩,Z2332,Z3277,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4997,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u72 Z1230 72),(R (R Z7250 u44 44) u108 108),(R u72 Z1230 72),(R u72 Z1230 72)⟩,Z2392,Z3341⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5163,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1496 u89 89),Z7650,(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R Z2670 u56 56),Z3708⟩,⟨⟨Z621,Z5462,Z621,Z621⟩,Z1606,(R u120 Z2907 120),Z4140⟩,⟨⟨(R u91 Z964 91),(R (R Z6790 u16 16) u80 80),(R u91 Z964 91),(R u91 Z964 91)⟩,Z2112,Z3173,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5065,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1345,Z7387,Z1345,Z1345⟩,(R u121 Z2519 121),Z3433⟩,⟨⟨Z472,Z5193,Z472,Z472⟩,⟨Z1518,(R (R Z7713 u44 44) u108 108),Z1518,Z1518⟩,(R u101 Z2734 101),Z3810⟩,⟨⟨Z680,Z5596,Z680,Z680⟩,(R Z1658 u80 80),(R u57 Z2949 57),Z4224⟩,⟨⟨(R Z1038 u82 82),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R Z1038 u82 82),(R Z1038 u82 82)⟩,(R Z2167 u108 108),Z3202,(R Z4556 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5090,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1387 91),(R (R Z7449 u16 16) u80 80),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2579,Z3545⟩,⟨⟨Z507,Z5328,Z507,Z507⟩,⟨Z1541,(R (R Z7779 u44 44) u108 108),Z1541,Z1541⟩,(R u120 Z2781 120),Z3860⟩,⟨⟨(R Z718 u80 80),(R Z5737 u112 112),(R Z718 u80 80),(R Z718 u80 80)⟩,(R Z1762 u100 100),(R u121 Z2981 121),Z4308⟩,⟨⟨(R u18 Z1108 18),Z6997,(R u18 Z1108 18),(R u18 Z1108 18)⟩,(R u37 Z2291 37),(R Z3259 u123 123),Z4628⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5133,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1423 91),(R (R Z7475 u16 16) u80 80),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2639,Z3616⟩,⟨⟨(R u91 Z557 91),(R Z5381 u100 100),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1564 27),Z7843,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2858 u103 103),Z3914⟩,⟨⟨(R Z775 u80 80),Z5805,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u101 Z1898 101),(R u57 Z3110 57),(R Z4384 u100 100)⟩,⟨⟨(R u85 Z1175 85),(R (R Z7079 u16 16) u80 80),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2348,(R u120 Z3292 120),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5010,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u120 Z1236 120),(R (R Z7274 u44 44) u108 108),(R u120 Z1236 120),(R u120 Z1236 120)⟩,Z2424,Z3359⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R Z5173 u112 112),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1503,(R (R Z7669 u44 44) u108 108),Z1503,Z1503⟩,Z2682,Z3719⟩,⟨⟨Z654,(R Z5488 u112 112),Z654,Z654⟩,Z1628,(R u57 Z2924 57),Z4156⟩,⟨⟨(R u91 Z977 91),(R (R Z6863 u44 44) u108 108),(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z2140 u44 44),Z3181,Z4492⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z5072,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1356 u89 89),(R (R Z7428 u16 16) u80 80),(R Z1356 u89 89),(R Z1356 u89 89)⟩,Z2537,Z3441⟩,⟨⟨Z488,Z5235,Z488,Z488⟩,⟨Z1529,(R (R Z7717 u44 44) u108 108),Z1529,Z1529⟩,(R u101 (R u85 Z2742 85) 101),Z3817⟩,⟨⟨Z690,Z5661,Z690,Z690⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2953 57),Z4252⟩,⟨⟨(R u85 Z1070 85),(R (R Z6943 u16 16) u80 80),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2207,Z3206,(R Z4572 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5096,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1394,(R (R Z7455 u16 16) u80 80),Z1394,Z1394⟩,(R Z2589 u82 82),Z3564⟩,⟨⟨Z511,(R Z5356 u112 112),Z511,Z511⟩,⟨Z1545,(R (R Z7818 u44 44) u108 108),Z1545,Z1545⟩,(R u120 Z2794 120),Z3864⟩,⟨⟨Z739,(R Z5760 u100 100),Z739,Z739⟩,Z1787,(R (R Z3073 u44 44) u59 59),Z4328⟩,⟨⟨(R u18 Z1112 18),(R (R Z7016 u44 44) u108 108),(R u18 Z1112 18),(R u18 Z1112 18)⟩,(R u101 Z2311 101),Z3264,Z4648⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5145,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1427 91),(R (R Z7480 u16 16) u80 80),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2646 u123 123),Z3633⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z5401 u112 112),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u27 Z1572 27),(R u120 Z2892 120),Z3950⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5852 u112 112),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u37 Z1969 37),(R u121 Z3132 121),Z4412⟩,⟨⟨(R u85 Z1189 85),Z7178,(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2361,Z3303,Z4906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5040 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u72 Z1241 72),(R (R Z7301 u16 16) u80 80),(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R (R Z2432 u103 103) u112 112),Z3376⟩,⟨⟨(R u1 Z411 1),Z5178,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1509,Z7675,Z1509,Z1509⟩,(R u120 Z2691 120),Z3760⟩,⟨⟨(R Z668 u69 69),Z5527,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1632 u16 16),(R u121 Z2933 121),Z4172⟩,⟨⟨Z989,(R (R Z6902 u16 16) u80 80),Z989,Z989⟩,Z2152,Z3188,(R Z4516 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5078 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z1364 27),(R (R Z7434 u16 16) u80 80),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u18 Z2554 18),Z3456⟩,⟨⟨Z497,Z5256,Z497,Z497⟩,⟨Z1533,(R (R Z7751 u44 44) u108 108),Z1533,Z1533⟩,Z2758,Z3825⟩,⟨⟨Z704,(R Z5688 u112 112),Z704,Z704⟩,Z1712,(R u121 Z2973 121),Z4268⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R (R Z6975 u44 44) u108 108),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R (R Z2219 u108 108) u123 123),Z3211,Z4592⟩⟩,⟨⟨⟨Z161,Z5103,Z161,Z161⟩,⟨(R u27 Z1399 27),(R (R Z7459 u16 16) u80 80),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2593 u82 82),Z3572⟩,⟨⟨(R u27 Z531 27),Z5370,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1550,(R (R Z7823 u44 44) u108 108),Z1550,Z1550⟩,Z2825,Z3874⟩,⟨⟨Z764,(R (R Z5772 u100 100) u112 112),Z764,Z764⟩,(R (R Z1814 u100 100) u103 103),(R (R Z3077 u44 44) u59 59),(R Z4344 u112 112)⟩,⟨⟨(R u85 Z1123 85),Z7024,(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u101 Z2320 101),Z3270,(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z5151 u100 100),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1446,(R (R Z7485 u16 16) u80 80),Z1446,Z1446⟩,Z2651,Z3642⟩,⟨⟨Z605,Z5416,Z605,Z605⟩,(R u91 Z1586 91),(R u120 (R u104 Z2897 104) 120),Z4080⟩,⟨⟨(R u18 Z898 18),Z6725,(R u18 Z898 18),(R u18 Z898 18)⟩,(R u37 Z1973 37),(R u121 Z3142 121),(R Z4432 u100 100)⟩,⟨⟨Z1201,(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),Z1201,Z1201⟩,(R (R Z2377 u102 102) u112 112),Z3317,Z4940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4984 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z7200 u16 16) u80 80),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2385,Z3327⟩,⟨⟨(R Z324 u8 8),(R Z5158 u112 112),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1482 85),Z7643,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2662,Z3663⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5443,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u91 Z1597 91),(R u120 Z2903 120),Z4128⟩,⟨⟨(R u27 Z941 27),(R (R Z6783 u16 16) u80 80),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u121 Z2100 121),Z3155,Z4464⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5057,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u120 (R u72 Z1247 72) 120),(R (R Z7378 u44 44) u108 108),(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,(R (R (R Z2461 u16 16) u40 40) u44 44),Z3385⟩,⟨⟨Z459,Z5190,Z459,Z459⟩,⟨Z1514,Z7696,Z1514,Z1514⟩,(R u37 Z2714 37),Z3789⟩,⟨⟨Z677,(R Z5591 u112 112),Z677,Z677⟩,(R Z1655 u80 80),Z2946,Z4204⟩,⟨⟨Z1014,(R (R Z6925 u44 44) u108 108),Z1014,Z1014⟩,(R Z2164 u108 108),Z3197,Z4544⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5085,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1379 91),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2570,Z3508⟩,⟨⟨Z504,Z5321,Z504,Z504⟩,⟨Z1538,(R (R Z7776 u44 44) u108 108),Z1538,Z1538⟩,(R Z2778 u38 38),Z3854⟩,⟨⟨Z715,(R Z5716 u100 100),Z715,Z715⟩,(R (R Z1759 u100 100) u102 102),(R u121 Z2978 121),Z4292⟩,⟨⟨Z1095,Z6992,Z1095,Z1095⟩,(R u37 Z2285 37),Z3240,Z4616⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5129,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u27 Z1404 27),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2623,Z3613⟩,⟨⟨(R u91 Z550 91),(R (R Z5375 u100 100) u112 112),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1558 27),(R (R Z7829 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u120 Z2837 120),Z3882⟩,⟨⟨(R Z772 u80 80),(R Z5787 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u37 Z1879 37),(R (R Z3103 u108 108) u123 123),Z4372⟩,⟨⟨(R Z1147 u82 82),(R (R Z7072 u16 16) u80 80),(R Z1147 u82 82),(R Z1147 u82 82)⟩,Z2341,Z3280,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4999,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u72 Z1233 72),Z7251,(R u72 Z1233 72),(R u72 Z1233 72)⟩,Z2401,Z3351⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z5165 u112 112),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1500,Z7654,Z1500,Z1500⟩,(R u120 Z2674 120),Z3713⟩,⟨⟨Z640,(R Z5472 u100 100),Z640,Z640⟩,Z1608,(R u57 Z2915 57),Z4144⟩,⟨⟨(R u91 Z967 91),(R (R Z6822 u44 44) u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2117,Z3174,Z4480⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z5066 u112 112),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1352,(R (R Z7424 u16 16) u80 80),Z1352,Z1352⟩,(R u121 Z2523 121),Z3434⟩,⟨⟨Z475,Z5195,Z475,Z475⟩,⟨Z1519,(R (R Z7714 u44 44) u108 108),Z1519,Z1519⟩,(R u101 (R u85 Z2736 85) 101),Z3811⟩,⟨⟨Z681,Z5602,Z681,Z681⟩,Z1659,(R u57 Z2950 57),(R Z4228 u112 112)⟩,⟨⟨(R Z1039 u82 82),(R (R Z6940 u16 16) u80 80),(R Z1039 u82 82),(R Z1039 u82 82)⟩,Z2168,Z3203,(R Z4560 u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5092 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1388 91),(R (R Z7450 u16 16) u80 80),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2581,Z3546⟩,⟨⟨Z508,Z5340,Z508,Z508⟩,⟨Z1542,(R (R Z7780 u44 44) u108 108),Z1542,Z1542⟩,Z2788,Z3861⟩,⟨⟨(R Z719 u80 80),Z5750,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1771,(R u121 Z2982 121),Z4312⟩,⟨⟨Z1109,Z6999,Z1109,Z1109⟩,(R u101 Z2304 101),(R Z3260 u123 123),Z4632⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5135,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1424 91),(R (R Z7476 u16 16) u80 80),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2641 u123 123),Z3619⟩,⟨⟨(R u91 Z558 91),(R Z5383 u112 112),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1566 27),Z7844,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u120 Z2887 120),Z3926⟩,⟨⟨Z830,(R Z5841 u112 112),Z830,Z830⟩,(R u101 Z1899 101),(R u57 Z3111 57),Z4388⟩,⟨⟨(R u85 Z1176 85),(R (R Z7154 u44 44) u108 108),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R Z2351 u38 38),(R u120 Z3295 120),Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5011,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u120 (R u72 Z1237 72) 120),(R (R Z7275 u44 44) u108 108),(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,Z2427,Z3372⟩,⟨⟨(R u104 (R u72 Z395 72) 104),(R Z5175 u112 112),(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1504,(R (R Z7670 u44 44) u108 108),Z1504,Z1504⟩,(R u120 Z2684 120),Z3746⟩,⟨⟨Z660,(R Z5492 u112 112),Z660,Z660⟩,(R Z1629 u16 16),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4160⟩,⟨⟨(R u91 Z979 91),(R (R Z6865 u44 44) u108 108),(R u91 Z979 91),(R u91 Z979 91)⟩,(R Z2143 u44 44),Z3182,Z4496⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5073,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1357 u82 82) u89 89),(R (R Z7429 u16 16) u80 80),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,Z2541,Z3443⟩,⟨⟨Z489,(R Z5251 u112 112),Z489,Z489⟩,⟨Z1530,(R (R Z7734 u44 44) u108 108),Z1530,Z1530⟩,(R u101 (R u85 Z2745 85) 101),Z3818⟩,⟨⟨Z691,(R Z5671 u100 100),Z691,Z691⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2954 57),Z4255⟩,⟨⟨(R u85 Z1072 85),(R (R Z6944 u16 16) u80 80),(R u85 Z1072 85),(R u85 Z1072 85)⟩,Z2211,Z3208,(R Z4580 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5099,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1395 27),(R (R Z7456 u16 16) u80 80),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2590 u82 82),Z3566⟩,⟨⟨(R u27 Z518 27),Z5358,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1546,(R (R Z7819 u44 44) u108 108),Z1546,Z1546⟩,(R Z2804 u102 102),Z3866⟩,⟨⟨(R Z745 u16 16),(R (R Z5761 u100 100) u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,Z1788,(R Z3074 u59 59),(R Z4332 u100 100)⟩,⟨⟨(R u18 Z1113 18),(R (R Z7017 u44 44) u108 108),(R u18 Z1113 18),(R u18 Z1113 18)⟩,(R u101 Z2313 101),Z3265,(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z5147,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1428 91),(R (R Z7481 u16 16) u80 80),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2647,Z3635⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z5402 u112 112),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R u91 Z1580 91),(R u120 (R u104 Z2893 104) 120),Z4052⟩,⟨⟨(R u18 Z892 18),Z5862,(R u18 Z892 18),(R u18 Z892 18)⟩,(R u37 Z1970 37),(R u121 Z3136 121),Z4416⟩,⟨⟨(R u85 Z1190 85),(R (R Z7191 u16 16) u80 80),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2362,(R u120 Z3305 120),Z4909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5041 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u120 Z1242 120),(R (R Z7304 u16 16) u80 80),(R u120 Z1242 120),(R u120 Z1242 120)⟩,(R (R Z2433 u103 103) u112 112),Z3378⟩,⟨⟨(R u65 Z434 65),Z5180,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1510,Z7678,Z1510,Z1510⟩,(R Z2697 u100 100),Z3762⟩,⟨⟨(R Z669 u69 69),Z5529,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1634,(R u121 Z2939 121),Z4180⟩,⟨⟨(R u18 Z1001 18),Z6907,(R u18 Z1001 18),(R u18 Z1001 18)⟩,Z2160,Z3192,Z4520⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5079,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z1365 27),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u18 Z2557 18),Z3460⟩,⟨⟨Z498,(R Z5269 u100 100),Z498,Z498⟩,⟨Z1534,(R (R Z7752 u44 44) u108 108),Z1534,Z1534⟩,Z2771,Z3830⟩,⟨⟨Z705,Z5699,Z705,Z705⟩,Z1726,(R u121 Z2974 121),Z4272⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z6976,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R (R Z2220 u108 108) u123 123),Z3219,(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5108 u112 112),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1400 27),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2594,Z3577⟩,⟨⟨(R u91 Z541 91),Z5371,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1551,(R (R Z7824 u44 44) u108 108),Z1551,Z1551⟩,(R Z2829 u56 56),Z3875⟩,⟨⟨Z765,(R (R Z5773 u100 100) u112 112),Z765,Z765⟩,Z1821,(R (R Z3099 u108 108) u123 123),Z4348⟩,⟨⟨(R u85 Z1129 85),Z7027,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u101 Z2322 101),Z3271,(R Z4672 u112 112)⟩⟩,⟨⟨⟨Z300,(R Z5152 u100 100),Z300,Z300⟩,⟨Z1447,(R (R Z7486 u16 16) u80 80),Z1447,Z1447⟩,Z2655,Z3644⟩,⟨⟨(R Z612 u80 80),Z5417,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u91 Z1590 91),(R u120 Z2898 120),(R Z4084 u100 100)⟩,⟨⟨(R u18 Z901 18),(R (R Z6733 u16 16) u80 80),(R u18 Z901 18),(R u18 Z901 18)⟩,(R u37 Z1974 37),(R u121 Z3143 121),(R Z4444 u112 112)⟩,⟨⟨Z1202,(R (R Z7196 u16 16) u80 80),Z1202,Z1202⟩,(R (R Z2379 u102 102) u112 112),Z3319,(R Z4959 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18145 ok18145)
