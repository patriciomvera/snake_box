import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s25000 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506547) (lf 57349) (lf 57349)) (node (lf 3154468903) (lf 1026938375871692886) (lf 3154468903) (lf 3154468903)) (node (lf 14966972559) (lf 891789696731217932) (lf 14966972559) (lf 14966972559)) (node (lf 7852564533) (lf 129755660517446) (lf 7852564533) (lf 7852564533))) (node (node (lf 1155085) (lf 900827138327379996) (lf 1155085) (lf 1155085)) (node (lf 1368215) (lf 8855337961075482624028) (lf 1368215) (lf 1368215)) (node (lf 136353804779672) (lf 990869989521440782) (lf 136353804779672) (lf 136353804779672)) (lf 141304224653533)) (node (node (lf 1515673) (lf 1134999474403246120) (lf 1515673) (lf 1515673)) (node (lf 139101174472885) (lf 1112511164086730778) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504023779) (lf 9445795896623801139220) (lf 15504023779) (lf 15504023779)) (lf 1157564759124410608)) (node (node (lf 12953297049) (lf 1035935129162006586) (lf 12953297049) (lf 12953297049)) (node (lf 127007083520135) (lf 882780298319003656) (lf 127007083520135) (lf 127007083520135)) (node (lf 1957999) (lf 1153052355081388068) (lf 1957999) (lf 1957999)) (lf 3375425))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 385065) (lf 131954482479200) (lf 385065) (lf 385065)) (node (lf 14430134419) (lf 7305757406889440149516) (lf 14430134419) (lf 14430134419)) (node (lf 2040055) (lf 130856782774366) (lf 2040055) (lf 2040055))) (node (node (lf 114358739894408) (lf 756691608145297438) (lf 114358739894408) (lf 114358739894408)) (node (lf 12416622761) (lf 1144006672785342504) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 9445723835731228196878) (lf 14698569883) (lf 14698569883)) (lf 70927023595583)) (node (node (lf 33537051025421) (lf 107214061436974) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341883) (lf 1112511166368432188) (lf 8523341883) (lf 8523341883)) (node (lf 129757741859012) (lf 107762474844186) (lf 129757741859012) (lf 129757741859012)) (lf 3326217)) (node (node (lf 6778429477) (lf 107215269396544) (lf 6778429477) (lf 6778429477)) (node (lf 14027399305) (lf 103363220307976) (lf 14027399305) (lf 14027399305)) (node (lf 131407411994799) (lf 999913472794427434) (lf 131407411994799) (lf 131407411994799)) (lf 3293515))) (node (node (node (lf 10000375941) (lf 837753102903230488) (lf 10000375941) (lf 10000375941)) (node (lf 1532083) (lf 1080990363735162982) (lf 1532083) (lf 1532083)) (node (lf 16443482325) (lf 9445669791436188024844) (lf 16443482325) (lf 16443482325)) (lf 8389615723)) (node (node (lf 99516339658901) (lf 1026927928028200990) (lf 99516339658901) (lf 99516339658901)) (node (lf 855787295844221082) (lf 1080969471202164800) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1135028616763703452) (lf 882786895388770324) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9408965512754617893054)) (node (node (lf 121508719730843) (lf 900818890849321012) (lf 121508719730843) (lf 121508719730843)) (node (lf 8657575993) (lf 16577822828) (lf 8657575993) (lf 8657575993)) (node (lf 1925227) (lf 344100) (lf 1925227) (lf 1925227)) (lf 3408153)) (node (node (lf 31338833158153) (lf 109960491696200) (lf 31338833158153) (lf 31338833158153)) (node (lf 1925315) (lf 8191345235418162102280) (lf 1925315) (lf 1925315)) (node (lf 141303419363565) (lf 107764756545596) (lf 141303419363565) (lf 141303419363565)) (lf 3539287))) (node (node (node (lf 9740205143286557491204) (lf 1080971123154092056) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 417831) (lf 1144050654123114616) (lf 417831) (lf 417831)) (node (lf 122609976631495) (lf 693632410356760590) (lf 122609976631495) (lf 122609976631495)) (lf 70926889361469)) (node (node (lf 14429708439) (lf 878307491728326696) (lf 14429708439) (lf 14429708439)) (node (lf 4362575925) (lf 1135043453861691488) (lf 4362575925) (lf 4362575925)) (node (lf 1004422578034032798) (lf 8117414150532183326740) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 70926889525313)) (node (node (lf 10671579279) (lf 1135014320561684532) (lf 10671579279) (lf 10671579279)) (node (lf 55531042054213) (lf 666607514460258312) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129722712165) (lf 936857579513495588) (lf 62129722712165) (lf 62129722712165)) (lf 3391797)) (node (node (lf 4093992997) (lf 116561319559252) (lf 4093992997) (lf 4093992997)) (node (lf 6376005711) (lf 6936615359831718608908) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 122058944790596) (lf 2007219) (lf 2007219)) (lf 3359079)))) (node (node (node (node (lf 548871) (lf 3424633) (lf 548871) (lf 548871)) (node (lf 7449468967) (lf 1080981571400237142) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192777) (lf 9395535884) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712114389) (lf 8707863116264642429008) (lf 16712114389) (lf 16712114389))) (node (node (lf 9961593097067773902854) (lf 85771235885084) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1515577) (lf 9372026939125384740892) (lf 1515577) (lf 1515577)) (node (lf 6241869907) (lf 1071934784022069262) (lf 6241869907) (lf 6241869907)) (lf 139104664527037)) (node (node (lf 85232590957989897477251082) (lf 810743599766863918) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1135012671898730676) (lf 135804450734116) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15772442787) (lf 882790193923653658) (lf 15772442787) (lf 15772442787)) (lf 1157563659344281792)) (node (node (lf 2617548835) (lf 1116999922454822970) (lf 2617548835) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 1071931485487136776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826572574767) (lf 1071960072789655594) (lf 69826572574767) (lf 69826572574767)) (lf 3522881))) (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (node (lf 7583686697) (lf 138551552344160) (lf 7583686697) (lf 7583686697)) (node (lf 51132995625029) (lf 7674728317161321299980) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 140753461313646) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 878300893987373086) (lf 10403094675) (lf 10403094675)) (node (lf 12953526425) (lf 9372080988917983051816) (lf 12953526425) (lf 12953526425)) (node (lf 51133398294557) (lf 129751902421006) (lf 51133398294557) (lf 51133398294557)) (lf 115457138711701987074490430)) (node (node (lf 51129237020685) (lf 1080959577409585198) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953575611) (lf 936857582130823238) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 8191291202118238208026) (lf 1892455) (lf 1892455)) (lf 3260685)) (node (node (lf 6912532515) (lf 1035935129564659776) (lf 6912532515) (lf 6912532515)) (node (lf 876635) (lf 107761266884616) (lf 876635) (lf 876635)) (node (lf 8855513644349823500462) (lf 14764703786) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244369))) (node (node (node (lf 1006706695) (lf 900803497686532120) (lf 1006706695) (lf 1006706695)) (node (lf 33538661720085) (lf 1135033559263707238) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206597) (lf 122055186694156) (lf 134705007206597) (lf 134705007206597)) (lf 8255266875)) (node (node (lf 6641530511650192507012) (lf 1116979578335592478) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1126004372998078618) (lf 9150666030031676768320) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 9932406804) (lf 1826911) (lf 1826911)) (lf 70927023841377)) (node (node (lf 12684861581) (lf 963869285632622644) (lf 12684861581) (lf 12684861581)) (node (lf 12953559225) (lf 7231754255613330292744) (lf 12953559225) (lf 12953559225)) (node (lf 7315742763) (lf 891816085010481188) (lf 7315742763) (lf 7315742763)) (lf 3162395)) (node (node (lf 11342758024) (lf 1035937878545055816) (lf 11342758024) (lf 11342758024)) (node (lf 8634058124478226382986) (lf 9445723832432693313544) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 132507124990160) (lf 8781641074365243818044) (lf 132507124990160) (lf 132507124990160)) (lf 3277151))) (node (node (node (lf 11342651529) (lf 1135014318682636312) (lf 11342651529) (lf 11342651529)) (node (lf 93696104730989123072213014) (lf 1080947480969609240) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430150809) (lf 8707556835206096961550) (lf 14430150809) (lf 14430150809)) (lf 114852675792889672658288700)) (node (node (lf 31337759285257) (lf 954870334661230632) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389140541) (lf 9372063014101892137072) (lf 8389140541) (lf 8389140541)) (node (lf 53332690051153) (lf 8707745989688981749780) (lf 53332690051153) (lf 53332690051153)) (lf 70926620958785)) (node (node (lf 12819095695) (lf 878307492936286266) (lf 12819095695) (lf 12819095695)) (node (lf 11953940565910645915652) (lf 8117233999950018412552) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584194661) (lf 999913472794427428) (lf 7584194661) (lf 7584194661)) (lf 3522869)) (node (node (lf 7315365931) (lf 1035944475614822484) (lf 7315365931) (lf 7315365931)) (node (lf 7449731143) (lf 7674512144379207122956) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 140750642741316) (lf 2056403) (lf 2056403)) (lf 3506535)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 61027123585039) (lf 1135024766928781398) (lf 61027123585039) (lf 61027123585039)) (node (lf 1513271053890756686) (lf 891789696731267084) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980549813) (lf 140751448047696) (lf 16980549813) (lf 16980549813))) (node (node (lf 7600842271574514024582) (lf 1035935127148740636) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120639541) (lf 6641611585233067819048) (lf 8120639541) (lf 8120639541)) (node (lf 6107586587) (lf 8117450176030667472910) (lf 6107586587) (lf 6107586587)) (lf 9445872513900345131196)) (node (node (lf 6862900449933387776138) (lf 878307492130979886) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1135012671898681500) (lf 974884) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 64328745918533) (lf 846761396367867930) (lf 64328745918533) (lf 64328745918533)) (lf 3326211)) (node (node (lf 87650737709102135901454371) (lf 1144021520219095098) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 40136939708425) (lf 936823494652805128) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361578709332567834702) (lf 13153894442) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3227973))) (node (node (node (lf 4630585349) (lf 878287699444989976) (lf 4630585349) (lf 4630585349)) (node (lf 925761) (lf 1080989264223535204) (lf 925761) (lf 925761)) (node (lf 12544308438262509879316) (lf 8781532961585907662860) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1693419988264583224)) (node (node (lf 15944596496403) (lf 900806796221415454) (lf 15944596496403) (lf 15944596496403)) (node (lf 16711622809) (lf 9298239972726016966702) (lf 16711622809) (lf 16711622809)) (node (lf 68725718556701) (lf 693635709294297108) (lf 68725718556701) (lf 68725718556701)) (lf 141304358887615)) (node (node (lf 10478164998020038606860) (lf 1135002772938129454) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819325103) (lf 16577593424) (lf 12819325103) (lf 12819325103)) (node (lf 13208400242012120989734) (lf 129752707727386) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3244303)) (node (node (lf 15503532199) (lf 1116999922857476160) (lf 15503532199) (lf 15503532199)) (node (lf 1794253) (lf 7674737322161552801800) (lf 1794253) (lf 1794253)) (node (lf 1974385) (lf 14898937898) (lf 1974385) (lf 1974385)) (lf 3375445))) (node (node (node (lf 4764852231) (lf 963877532842246168) (lf 4764852231) (lf 4764852231)) (node (lf 93091568007182266614972436) (lf 1117024658312331376) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104422856248672278) (lf 666610812592488462) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980598971)) (node (node (lf 7822230220957683957892) (lf 1144001176099864606) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738222026781) (lf 9372062987713613070400) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701855) (lf 846758097832984596) (lf 69825498701855) (lf 69825498701855)) (lf 70927023808577)) (node (node (lf 121506572181645) (lf 1026919680415924276) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 639585916293333000) (lf 1597507) (lf 1597507)) (node (lf 7181459499) (lf 1071960072789655588) (lf 7181459499) (lf 7181459499)) (lf 3440927)) (node (node (lf 3959775267) (lf 1117002671837872200) (lf 3959775267) (lf 3959775267)) (node (lf 14832738501) (lf 9445732839631948070920) (lf 14832738501) (lf 14832738501)) (node (lf 958547) (lf 140750105870396) (lf 958547) (lf 958547)) (lf 3440993))) (node (node (node (lf 1138699) (lf 756690508633669660) (lf 1138699) (lf 1138699)) (node (lf 1515671) (lf 756690505747988508) (lf 1515671) (lf 1515671)) (node (lf 16711852233) (lf 990869989521391630) (lf 16711852233) (lf 16711852233)) (lf 141304224768221)) (node (node (lf 10330428896601853558792) (lf 107213658783784) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570810909) (lf 1112518859460280328) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585337444088922204) (lf 8191345242015231868948) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 141304359002305)) (node (node (lf 122608365592719) (lf 954870335869190202) (lf 122608365592719) (lf 122608365592719)) (node (lf 8412670172895966150788) (lf 8781316786604770230280) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127639781) (lf 1062970465587003428) (lf 139104127639781) (lf 139104127639781)) (lf 3473719)) (node (node (lf 892965) (lf 1117009268907638868) (lf 892965) (lf 892965)) (node (lf 7449731087) (lf 7305604284502109274124) (lf 7449731087) (lf 7449731087)) (node (lf 8389599349) (lf 114362497499206) (lf 8389599349) (lf 8389599349)) (lf 3211631)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 130853629116558) (lf 125357412614240) (lf 130853629116558) (lf 130853629116558)) (node (lf 5839167571) (lf 9395585036) (lf 5839167571) (lf 5839167571)) (node (lf 991351) (lf 129757136912476) (lf 991351) (lf 991351))) (node (node (lf 1712271) (lf 1134992877333479452) (lf 1712271) (lf 1712271)) (node (lf 3825541145) (lf 954855486422417448) (lf 3825541145) (lf 3825541145)) (node (lf 14832853147) (lf 114358739402766) (lf 14832853147) (lf 14832853147)) (lf 9445872510601273245884)) (node (node (lf 1286173) (lf 954870335063883822) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 114357195898922) (lf 4362592287) (lf 4362592287)) (node (lf 130307497681093) (lf 10335109146) (lf 130307497681093) (lf 130307497681093)) (lf 3383707)) (node (node (lf 6778298403) (lf 954870336271843392) (lf 6778298403) (lf 6778298403)) (node (lf 14027399367) (lf 1062924286098227208) (lf 14027399367) (lf 14027399367)) (node (lf 110621361574202983892762670) (lf 936857579513495594) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3211591))) (node (node (node (lf 4630683653) (lf 783709907374686232) (lf 4630683653) (lf 4630683653)) (node (lf 483379) (lf 1135032459752079460) (lf 483379) (lf 483379)) (node (lf 14295916693) (lf 8781541968785162420236) (lf 14295916693) (lf 14295916693)) (lf 17249018041)) (node (node (lf 46732801155093) (lf 963877533244899358) (lf 46732801155093) (lf 46732801155093)) (node (lf 67623924883483) (lf 1144013269855109172) (lf 67623924883483) (lf 67623924883483)) (node (lf 12839492372788973043740) (lf 8191048004439824875540) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445881521099734106334)) (node (node (lf 14832345243) (lf 837768496066019380) (lf 14832345243) (lf 14832345243)) (node (lf 17114325167) (lf 16577708126) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720846502) (lf 108856349114404) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391763)) (node (node (lf 1384489) (lf 1144021520621748288) (lf 1384489) (lf 1384489)) (node (lf 1794255) (lf 114358336749576) (lf 1794255) (lf 1794255)) (node (lf 8657969263) (lf 15972810794) (lf 8657969263) (lf 8657969263)) (lf 3408215))) (node (node (node (lf 13356032135) (lf 1026927927625547800) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759956) (lf 1144046256076603504) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134471) (lf 7305577264003856629774) (lf 14430134471) (lf 14430134471)) (lf 16846119099)) (node (node (lf 5838675991) (lf 878300894658461736) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860085) (lf 1080990361923141728) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424395685918) (lf 9932455956) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70926889590897)) (node (node (lf 52228882915343) (lf 1080971125033140276) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630403) (lf 78074452492296) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 13153894436) (lf 16846266603) (lf 16846266603)) (lf 3457321)) (node (node (lf 352293) (lf 1144024269602144328) (lf 352293) (lf 352293)) (node (lf 14832738445) (lf 8781713103371979554824) (lf 14832738445) (lf 14832738445)) (node (lf 2023669) (lf 8707800059272789360708) (lf 2023669) (lf 2023669)) (lf 3375461))) (node (node (node (lf 352267) (lf 878304192388087836) (lf 352267) (lf 352267)) (node (lf 1466519) (lf 8855220867485170778140) (lf 1466519) (lf 1466519)) (node (lf 136353804878024) (lf 1071934784022020110) (lf 136353804878024) (lf 136353804878024)) (lf 139105067049149)) (node (node (lf 10268876937) (lf 1080956278874701864) (lf 10268876937) (lf 10268876937)) (node (lf 103916399665309) (lf 81367283351572) (lf 103916399665309) (lf 103916399665309)) (node (lf 6913040483) (lf 8707863083279293595668) (lf 6913040483) (lf 6913040483)) (lf 141304224751857)) (node (node (lf 1302681) (lf 107214866743354) (lf 1302681) (lf 1302681)) (node (lf 98530627489893313900199942) (lf 7674539163777948139528) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080994218402152652) (lf 1071978764487606308) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3391803)) (node (node (lf 4093943821) (lf 1144030866671910996) (lf 4093943821) (lf 4093943821)) (node (lf 14966972615) (lf 84671790792716) (lf 14966972615) (lf 14966972615)) (node (lf 8389566565) (lf 120959567364166) (lf 8389566565) (lf 8389566565)) (lf 3359091))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 3154468879) (lf 1035945571368353878) (lf 3154468879) (lf 3154468879)) (node (lf 16040714383) (lf 936825693676011532) (lf 16040714383) (lf 16040714383)) (node (lf 7852433461) (lf 130855172161606) (lf 7852433461) (lf 7852433461))) (node (node (lf 1206980094170578948) (lf 954870333855924252) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 2023591) (lf 1026906483659112476) (lf 2023591) (lf 2023591)) (node (lf 136353670561944) (lf 999877188910399502) (lf 136353670561944) (lf 136353670561944)) (lf 141304224653501)) (node (node (lf 1269787) (lf 1135014319756378152) (lf 1269787) (lf 1269787)) (node (lf 139101174472861) (lf 16576233508) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772459235) (lf 9445804903823055896596) (lf 15772459235) (lf 15772459235)) (lf 1157564759124410560)) (node (node (lf 1581213) (lf 1080966174479351866) (lf 1581213) (lf 1581213)) (node (lf 8486466157489772093634) (lf 936823494652755976) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129856929895) (lf 891816085010481194) (lf 62129856929895) (lf 62129856929895)) (lf 3408193))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 532527) (lf 136348770959456) (lf 532527) (lf 532527)) (node (lf 14698569875) (lf 103363488743436) (lf 14698569875) (lf 14698569875)) (node (lf 2089207) (lf 140752387571806) (lf 2089207) (lf 2089207))) (node (node (lf 1812111379) (lf 878294296917508126) (lf 1812111379) (lf 1812111379)) (node (lf 12416622745) (lf 8855464068462118993960) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 122055320911886) (lf 16846119067) (lf 16846119067)) (lf 115457138711704186634747998)) (node (node (lf 51129237069837) (lf 1026916381881040942) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228243487) (lf 12617932860) (lf 4228243487) (lf 4228243487)) (node (lf 134155788370116) (lf 8707745992987516633114) (lf 134155788370116) (lf 134155788370116)) (lf 3178765)) (node (node (lf 1368103) (lf 1026926277485690944) (lf 1368103) (lf 1368103)) (node (lf 936859236700815496) (lf 8781496930589865377800) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140203773452463) (lf 13959299114) (lf 140203773452463) (lf 140203773452463)) (lf 3342667))) (node (node (node (lf 13221601413) (lf 878304192119652376) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 1080990367493259366) (lf 1466531) (lf 1466531)) (node (lf 14832803989) (lf 8191345237617185357836) (lf 14832803989) (lf 14832803989)) (lf 8389615707)) (node (node (lf 117108525703317) (lf 1035914785042776094) (lf 117108525703317) (lf 117108525703317)) (node (lf 1126004373065261234) (lf 1116998268757999680) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1135028616763637916) (lf 891794094777729044) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 2105473)) (node (node (lf 10537312397) (lf 900827139937992756) (lf 10537312397) (lf 10537312397)) (node (lf 11806492703664705601592) (lf 15972810803) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449976939) (lf 129749620178980) (lf 7449976939) (lf 7449976939)) (lf 3424537)) (node (node (lf 3825541129) (lf 109964249792584) (lf 3825541129) (lf 3825541129)) (node (lf 1925339) (lf 120955406614536) (lf 1925339) (lf 1925339)) (node (lf 132507192107217) (lf 108864268189756) (lf 132507192107217) (lf 132507192107217)) (lf 3195229))) (node (node (node (lf 9740205152082650513412) (lf 1116976279800709144) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 516135) (lf 1144050657881211000) (lf 516135) (lf 516135)) (node (lf 9076798001593970114710) (lf 693632410759413774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68726792364093)) (node (node (lf 14429642887) (lf 900812293779554344) (lf 14429642887) (lf 14429642887)) (node (lf 35738221977629) (lf 1144050653250650208) (lf 35738221977629) (lf 35738221977629)) (node (lf 1144036915530088606) (lf 103364025614356) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70926889394241)) (node (node (lf 12819095707) (lf 1144013270727770164) (lf 12819095707) (lf 12819095707)) (node (lf 11953940565910847266882) (lf 6936642379230459625480) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 68726792478821) (lf 13288128548) (lf 68726792478821) (lf 68726792478821)) (lf 3424565)) (node (node (lf 2885984269) (lf 1026937272601968724) (lf 2885984269) (lf 2885984269)) (node (lf 7449747535) (lf 5682263784414951669772) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 8781650085962545086532) (lf 2056439) (lf 2056439)) (lf 3408231)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 4228243471) (lf 1117010364661170262) (lf 4228243471) (lf 4228243471)) (node (lf 12396716473473078771784) (lf 1071933684510392332) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16712114357) (lf 8781650092559614853200) (lf 16712114357) (lf 16712114357))) (node (node (lf 9961593105863866925062) (lf 107212853477404) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362543157) (lf 9298275991627431346204) (lf 4362543157) (lf 4362543157)) (node (lf 8255152219) (lf 8117414147233648443406) (lf 8255152219) (lf 8255152219)) (lf 139104664395965)) (node (node (lf 85232590957988797898440714) (lf 878300895061114926) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9298023808194401697948) (lf 135804584968228) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8634112179769926238370) (lf 936833390257405978) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162371)) (node (node (lf 2885984291) (lf 1135009370007896122) (lf 2885984291) (lf 2885984291)) (node (lf 8486466157489704943750) (lf 1152996279987765256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438324327) (lf 936856480001851434) (lf 69826438324327) (lf 69826438324327)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 7583834159) (lf 139647305891936) (lf 7583834159) (lf 7583834159)) (node (lf 64327672045637) (lf 8191237151226128269324) (lf 64327672045637) (lf 64327672045637)) (lf 1693423836756623476)) (node (node (lf 14161191059) (lf 878304192522305566) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 8855274920576303972398) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057749) (lf 130851414065166) (lf 68725987057749) (lf 68725987057749)) (lf 141304358985967)) (node (node (lf 51131384569877) (lf 1080959575597277230) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953575599) (lf 13289021510) (lf 12953575599) (lf 12953575599)) (node (lf 61029808365639) (lf 8707800036183045177370) (lf 61029808365639) (lf 61029808365639)) (lf 3326221)) (node (node (lf 6912598055) (lf 1080969473014235200) (lf 6912598055) (lf 6912598055)) (node (lf 12175328519692063621130) (lf 8707745983091911983112) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9372026984762365821102) (lf 1062970465587003434) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3260753))) (node (node (node (lf 2617319431) (lf 900827138058944536) (lf 2617319431) (lf 2617319431)) (node (lf 93089501971846011145191444) (lf 1135033563021803622) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 129751768203276) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114833147)) (node (node (lf 7822122132367603810436) (lf 1116999920575774750) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548349) (lf 9298239982621621616704) (lf 1548349) (lf 1548349)) (node (lf 53332690001999) (lf 1062930883167944724) (lf 53332690001999) (lf 53332690001999)) (lf 70927023841345)) (node (node (lf 14832345229) (lf 98962489376779) (lf 14832345229) (lf 14832345229)) (node (lf 17248559293) (lf 76974940848136) (lf 17248559293) (lf 17248559293)) (node (lf 7449960547) (lf 990895278289027108) (lf 7449960547) (lf 7449960547)) (lf 3195163)) (node (node (lf 101166412513416) (lf 1080973871060746312) (lf 101166412513416) (lf 101166412513416)) (node (lf 14027432133) (lf 122054918258696) (lf 14027432133) (lf 14027432133)) (node (lf 140753663541456) (lf 122058407919676) (lf 140753663541456) (lf 140753663541456)) (lf 3318163))) (node (node (node (lf 13490135177) (lf 1143997877564981272) (lf 13490135177) (lf 13490135177)) (node (lf 1515699) (lf 8855464059666025971736) (lf 1515699) (lf 1515699)) (node (lf 16711868617) (lf 9445426598155821203470) (lf 16711868617) (lf 16711868617)) (lf 114852675792889672121417788)) (node (node (lf 10330428896601853558792) (lf 963862688562855976) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311901) (lf 9372081028500401651824) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010329693) (lf 7674737328758622568468) (lf 70925010329693) (lf 70925010329693)) (lf 70926084087873)) (node (node (lf 14966579343) (lf 900822189384204346) (lf 14966579343) (lf 14966579343)) (node (lf 8412670172896167502018) (lf 8191020976244990836744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8389533805) (lf 13959299108) (lf 8389533805) (lf 8389533805)) (lf 3359031)) (node (node (lf 7315218445) (lf 1080980468130512980) (lf 7315218445) (lf 7315218445)) (node (lf 5302181903) (lf 8117234002149041668108) (lf 5302181903) (lf 5302181903)) (node (lf 1859795) (lf 9445804930211334963268) (lf 1859795) (lf 1859795)) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 131403384938639) (lf 1144031962425442390) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271053890756680) (lf 936825693676060684) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16443547861) (lf 122060555403356) (lf 16443547861) (lf 16443547861))) (node (node (lf 1171597) (lf 1080971123422527516) (lf 1171597) (lf 1171597)) (node (lf 4362543145) (lf 783718700582027304) (lf 4362543145) (lf 4362543145)) (node (lf 14967087323) (lf 107761669537806) (lf 14967087323) (lf 14967087323)) (lf 9445872513900345000124)) (node (node (lf 8043492070650799079562) (lf 900815592314437678) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 2023460) (lf 1564735) (lf 1564735)) (node (lf 59930162274341) (lf 882790193923702810) (lf 59930162274341) (lf 59930162274341)) (lf 3416479)) (node (node (lf 15235080355) (lf 900825487919087680) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 990866690986557448) (lf 44535120453641) (lf 44535120453641)) (node (lf 110620845065368920025317422) (lf 1062957271447273514) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3260741))) (node (node (node (lf 1409392645) (lf 878288798956634136) (lf 1409392645) (lf 1409392645)) (node (lf 7583834153) (lf 1080989267981631588) (lf 7583834153) (lf 7583834153)) (node (lf 12544308434414017740820) (lf 7674737324360576057356) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1693423836756623416)) (node (node (lf 46730922074131) (lf 900827138461597726) (lf 46730922074131) (lf 46730922074131)) (node (lf 9150449853405299277976) (lf 9372026949020989390894) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441861204) (lf 6936669407425293664276) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304358756543)) (node (node (lf 10537361557) (lf 1135014320159031342) (lf 10537361557) (lf 10537361557)) (node (lf 12819325087) (lf 14764703795) (lf 12819325087) (lf 12819325087)) (node (lf 131407143526599) (lf 140747824168986) (lf 131407143526599) (lf 131407143526599)) (lf 3260687)) (node (node (lf 15503515811) (lf 1135012668542779456) (lf 15503515811) (lf 15503515811)) (node (lf 1925325) (lf 108860778528776) (lf 1925325) (lf 1925325)) (node (lf 62129856946257) (lf 1062971565098647594) (lf 62129856946257) (lf 62129856946257)) (lf 3391829))) (node (node (node (lf 13355786375) (lf 83572212629528) (lf 13355786375) (lf 13355786375)) (node (lf 134702859460757) (lf 1117024662070427760) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104419007622332438) (lf 666610812995141646) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114816747)) (node (node (lf 7822230220957885309060) (lf 1144021518340046878) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 68723839311931) (lf 8855464086054305038408) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364418591) (lf 882786895388819476) (lf 69825364418591) (lf 69825364418591)) (lf 70927023743073)) (node (node (lf 121508719730829) (lf 1026927929504596020) (lf 121508719730829) (lf 121508719730829)) (node (lf 565315) (lf 639585916695986184) (lf 565315) (lf 565315)) (node (lf 109412288176133265261609002) (lf 936856480001851428) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3490079)) (node (node (lf 7181131819) (lf 1135017066589290568) (lf 7181131819) (lf 7181131819)) (node (lf 15906480325) (lf 129751499767816) (lf 15906480325) (lf 15906480325)) (node (lf 1007715) (lf 108864805060676) (lf 1007715) (lf 1007715)) (lf 3490145))) (node (node (node (lf 106507) (lf 810733704162213916) (lf 106507) (lf 106507)) (node (lf 2023609) (lf 9297915703657241051164) (lf 2023609) (lf 2023609)) (node (lf 14295834777) (lf 999877188910350350) (lf 14295834777) (lf 14295834777)) (lf 141304224768189)) (node (node (lf 1261038683667218440) (lf 1026913083346157608) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8389107741) (lf 1112519958971924488) (lf 8389107741) (lf 8389107741)) (node (lf 1585337444088922192) (lf 120956211920916) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 141304358969585)) (node (node (lf 8191210140077751713934) (lf 963872584167505978) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 693629111821877256) (lf 1630279) (lf 1630279)) (node (lf 139104396091621) (lf 1071977664975962148) (lf 139104396091621) (lf 139104396091621)) (lf 3506487)) (node (node (lf 499725) (lf 1135023663659057236) (lf 499725) (lf 499725)) (node (lf 14027448519) (lf 7674539165976971395084) (lf 14027448519) (lf 14027448519)) (node (lf 8121131109) (lf 8781587036667273412678) (lf 8121131109) (lf 8121131109)) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 130854635823246) (lf 126453166162016) (lf 130854635823246) (lf 130854635823246)) (node (lf 14430150867) (lf 1071933684510441484) (lf 14430150867) (lf 14430150867)) (node (lf 1040503) (lf 130856648556636) (lf 1040503) (lf 1040503))) (node (node (lf 1155209) (lf 1135014318951071772) (lf 1155209) (lf 1155209)) (node (lf 8120639529) (lf 9298113868637915480104) (lf 8120639529) (lf 8120639529)) (node (lf 14967070931) (lf 120955809267726) (lf 14967070931) (lf 14967070931)) (lf 2089087)) (node (node (lf 15944730714125) (lf 963865987097739310) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523358271) (lf 135804584968234) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079493) (lf 1153006175592464410) (lf 134706081079493) (lf 134706081079493)) (lf 3178761)) (node (node (lf 3557105701) (lf 963875882702389312) (lf 3557105701) (lf 3557105701)) (node (lf 13490512009) (lf 1071931485487185928) (lf 13490512009) (lf 13490512009)) (node (lf 140203907735783) (lf 13288128554) (lf 140203907735783) (lf 140203907735783)) (lf 3227975))) (node (node (node (lf 4630814725) (lf 878297595049787416) (lf 4630814725) (lf 4630814725)) (node (lf 417827) (lf 1135032463510175844) (lf 417827) (lf 417827)) (node (lf 121510330785989) (lf 9445624755439914237964) (lf 121510330785989) (lf 121510330785989)) (lf 1153058410315284664)) (node (node (lf 46732801187861) (lf 86870747512862) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665770) (lf 8855464075059188760628) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103053717661) (lf 84672327663636) (lf 139103053717661) (lf 139103053717661)) (lf 9445881521099734106302)) (node (node (lf 86322065875085) (lf 878304193998700596) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325151) (lf 1112519964743286878) (lf 17114325151) (lf 17114325151)) (node (lf 1108012517094375590) (lf 114354578341924) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3195157)) (node (node (lf 22542605918217) (lf 954873081494143048) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925327) (lf 8707800026287440527368) (lf 1925327) (lf 1925327)) (node (lf 7584211025) (lf 17180917802) (lf 7584211025) (lf 7584211025)) (lf 3424599))) (node (node (node (lf 1122313) (lf 1035911486507892760) (lf 1122313) (lf 1122313)) (node (lf 1098979476296319124) (lf 1144046259834699888) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14967038151) (lf 81373390077966) (lf 14967038151) (lf 14967038151)) (lf 9372081034554964132026)) (node (node (lf 5838725143) (lf 837761898996252712) (lf 5838725143) (lf 5838725143)) (node (lf 4094124061) (lf 1117024657037197408) (lf 4094124061) (lf 4094124061)) (node (lf 122610245099679) (lf 1062930883167993876) (lf 122610245099679) (lf 122610245099679)) (lf 70926889590881)) (node (node (lf 52228882882575) (lf 1116991672963498036) (lf 52228882882575) (lf 52228882882575)) (node (lf 1728707) (lf 8707502788712033533960) (lf 1728707) (lf 1728707)) (node (lf 16040943843) (lf 1062957271447273508) (lf 16040943843) (lf 16040943843)) (lf 3195179)) (node (node (lf 499755) (lf 963886877818667092) (lf 499755) (lf 499755)) (node (lf 15906480269) (lf 9445804897225986129928) (lf 15906480269) (lf 15906480269)) (node (lf 2056437) (lf 8191345268403510935620) (lf 2056437) (lf 2056437)) (lf 3391845))) (node (node (node (lf 1155211) (lf 864776899690758172) (lf 1155211) (lf 1155211)) (node (lf 1564839) (lf 6862999529118679597084) (lf 1564839) (lf 1564839)) (node (lf 117661972889752) (lf 846754799298101262) (lf 117661972889752) (lf 117661972889752)) (lf 141304224719085)) (node (node (lf 1253525) (lf 1080971124227833896) (lf 1253525) (lf 1253525)) (node (lf 139100906021045) (lf 98416223141908) (lf 139100906021045) (lf 139100906021045)) (node (lf 7181492323) (lf 129752305074196) (lf 7181492323) (lf 7181492323)) (lf 141304224751809)) (node (node (lf 12953313433) (lf 1026922978950807610) (lf 12953313433) (lf 12953313433)) (node (lf 98531217785703672605851654) (lf 84671522357256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135039063399416012) (lf 15838576676) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3440955)) (node (node (lf 7315169293) (lf 117657073090646) (lf 7315169293) (lf 7315169293)) (node (lf 16040714439) (lf 76968632811532) (lf 16040714439) (lf 16040714439)) (node (lf 8389566549) (lf 8781641079862801956934) (lf 8389566549) (lf 8389566549)) (lf 3391859))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 548869) (lf 548869)) (node (lf 7449468971) (lf 1035945575126450262) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 990868890009763852) (lf 1712209) (lf 1712209)) (node (lf 16980582645) (lf 120960238452816) (lf 16980582645) (lf 16980582645))) (node (node (lf 918820095354028164) (lf 963877533110681628) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 2023575) (lf 1080949679992864796) (lf 2023575) (lf 2023575)) (node (lf 1794139) (lf 9529802766) (lf 1794139) (lf 1794139)) (lf 141304224522429)) (node (node (lf 32437673631771) (lf 1144006673658003496) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100905971869) (lf 114354578415652) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772475619) (lf 84665214205978) (lf 15772475619) (lf 15772475619)) (lf 1157564759124345024)) (node (node (lf 1581209) (lf 1080971125435793466) (lf 1581209) (lf 1581209)) (node (lf 7896134315035445444742) (lf 999873890375467016) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826572574823) (lf 12616957994) (lf 69826572574823) (lf 69826572574823)) (lf 3440961))) (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 925743) (lf 136352529055840) (lf 925743) (lf 925743)) (node (lf 8043744303020015894674) (lf 8781496932788888633356) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023655) (lf 130857722298476) (lf 2023655) (lf 2023655))) (node (node (lf 82814444134824463330082835) (lf 878297595452440606) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16711622837) (lf 9372026945722454507560) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 8781650056275731136526) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 115457138711704186634747966)) (node (node (lf 51131384569883) (lf 1026927929101942830) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341871) (lf 1071960073394044988) (lf 8523341871) (lf 8523341871)) (node (lf 1099008066820260036) (lf 7674737332057157451802) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195149)) (node (node (lf 3154452519) (lf 1026927930309902400) (lf 3154452519) (lf 3154452519)) (node (lf 647235) (lf 8117450172732132589576) (lf 647235) (lf 647235)) (node (lf 9372026984762366017742) (lf 1062963868517138474) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3178833))) (node (node (node (lf 13221666949) (lf 864774700667502616) (lf 13221666949) (lf 13221666949)) (node (lf 1466515) (lf 1117019160754192486) (lf 1466515) (lf 1466515)) (node (lf 16443416773) (lf 120955675049996) (lf 16443416773) (lf 16443416773)) (lf 8389615675)) (node (node (lf 117110136316053) (lf 1035935127282958366) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227824150620029082) (lf 1135012667535917120) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298154428528259072156) (lf 936830091722522644) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023841401)) (node (node (lf 12684861589) (lf 954862086377865268) (lf 12684861589) (lf 12684861589)) (node (lf 12953575613) (lf 630578717038575624) (lf 12953575613) (lf 12953575613)) (node (lf 7315742819) (lf 130849266024484) (lf 7315742819) (lf 7315742819)) (lf 3490073)) (node (node (lf 10920724715757726105608) (lf 1026930675532202056) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1794187) (lf 8707854069482969071624) (lf 1794187) (lf 1794187)) (node (lf 141303419363537) (lf 114361826410556) (lf 141303419363537) (lf 141303419363537)) (lf 3277149))) (node (node (node (lf 9740205152083657170950) (lf 1116999920173121560) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 516119) (lf 1144052853146370172) (lf 516119) (lf 516119)) (node (lf 14430150857) (lf 8117261024846317568014) (lf 14430150857) (lf 14430150857)) (lf 114852675792889672658419804)) (node (node (lf 7895918115861830975622) (lf 900827139132686376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311925) (lf 9298240002412830916708) (lf 68723839311925) (lf 68723839311925)) (node (lf 1144036915530023070) (lf 7674728321559367811092) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 70926621089889)) (node (node (lf 14966579355) (lf 1144021519816441908) (lf 14966579355) (lf 14966579355)) (node (lf 11953868501719538221060) (lf 7231790284410349322248) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8389501035) (lf 1071965570347876388) (lf 8389501035) (lf 8389501035)) (lf 3473717)) (node (node (lf 7315218469) (lf 1026937276360065108) (lf 7315218469) (lf 7315218469)) (node (lf 5436465167) (lf 666609713080860684) (lf 5436465167) (lf 5436465167)) (node (lf 2023651) (lf 129755526299716) (lf 2023651) (lf 2023651)) (lf 3424615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449468943) (lf 1117010368419266646) (lf 7449468943) (lf 7449468943)) (node (lf 1513262256791076936) (lf 846753699786473484) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980549861) (lf 129756331606096) (lf 16980549861) (lf 16980549861))) (node (node (lf 9961593105864873598986) (lf 1026906486276390940) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825639465) (lf 8855220868584682405918) (lf 3825639465) (lf 3825639465)) (node (lf 6241869851) (lf 103363622961166) (lf 6241869851) (lf 6241869851)) (lf 139104127525053)) (node (node (lf 102815008792731) (lf 837765197531136046) (lf 102815008792731) (lf 102815008792731)) (node (lf 1135012671898730652) (lf 417828) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876069) (lf 10335059994) (lf 1876069) (lf 1876069)) (lf 3195139)) (node (node (lf 6644080675) (lf 1135014320964337722) (lf 6644080675) (lf 6644080675)) (node (lf 1646665) (lf 846751500763217928) (lf 1646665) (lf 1646665)) (node (lf 61030076833839) (lf 990899676335603754) (lf 61030076833839) (lf 61030076833839)) (lf 3178821))) (node (node (node (lf 1409359877) (lf 107214463729675) (lf 1409359877) (lf 1409359877)) (node (lf 532521) (lf 139651063988320) (lf 532521) (lf 532521)) (node (lf 51132995510293) (lf 107761535320076) (lf 51132995510293) (lf 51132995510293)) (lf 13872528070710259515448)) (node (node (lf 7748434236364146507923) (lf 864777999202385950) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416524441) (lf 8855301942174068244526) (lf 12416524441) (lf 12416524441)) (node (lf 53332555767837) (lf 140747018862606) (lf 53332555767837) (lf 53332555767837)) (lf 141304358985951)) (node (node (lf 51131384569869) (lf 1116988374428614702) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575583) (lf 16577511494) (lf 12953575583) (lf 12953575583)) (node (lf 13208400242012121219110) (lf 8191345245313766752282) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3162383)) (node (node (lf 11342766243) (lf 1080971125838446656) (lf 11342766243) (lf 11342766243)) (node (lf 1695949) (lf 8781532959386884407304) (lf 1695949) (lf 1695949)) (node (lf 9372026984762097385646) (lf 1071977664975962154) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3293521))) (node (node (node (lf 4764803079) (lf 954846693215076376) (lf 4764803079) (lf 4764803079)) (node (lf 93091568025198314593337380) (lf 1144040758518464614) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 130851279847436) (lf 1761367) (lf 1761367)) (lf 16980599019)) (node (node (lf 7822230220957885309074) (lf 1134993976845107230) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35738222026805) (lf 9372026958916594040896) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701911) (lf 1071938082556903444) (lf 69825498701911) (lf 69825498701911)) (lf 70927023808625)) (node (node (lf 14832607389) (lf 98965375418420) (lf 14832607389) (lf 14832607389)) (node (lf 17248559289) (lf 5460875831733246869512) (lf 17248559289) (lf 17248559289)) (node (lf 8255299691) (lf 999902477677985828) (lf 8255299691) (lf 8255299691)) (lf 3391773)) (node (node (lf 12349415560) (lf 1080973874818842696) (lf 12349415560) (lf 12349415560)) (node (lf 15906513101) (lf 8707863076682223829000) (lf 15906513101) (lf 15906513101)) (node (lf 140753663525072) (lf 129754989428796) (lf 140753663525072) (lf 140753663525072)) (lf 3342687))) (node (node (node (lf 13490266249) (lf 1144021517937393688) (lf 13490266249) (lf 13490266249)) (node (lf 1564857) (lf 9372026936926361485336) (lf 1564857) (lf 1564857)) (node (lf 14430052505) (lf 78068144439310) (lf 14430052505) (lf 14430052505)) (lf 114852675792886373586534460)) (node (node (lf 1261021641035644936) (lf 963877533915988008) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4094074909) (lf 12013600776) (lf 4094074909) (lf 4094074909)) (node (lf 70925010329681) (lf 8191291198819703324692) (lf 70925010329681) (lf 70925010329681)) (lf 141304359002361)) (node (node (lf 14966841503) (lf 900827140340645946) (lf 14966841503) (lf 14966841503)) (node (lf 7822338331541218279556) (lf 81372987424776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8389501029) (lf 999920069864292388) (lf 8389501029) (lf 8389501029)) (lf 3408183)) (node (node (lf 499749) (lf 1080980471888609364) (lf 499749) (lf 499749)) (node (lf 7449862223) (lf 81373255860236) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 8117504250012521594950) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3441003)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 104465350049934) (lf 1144031966183538774) (lf 104465350049934) (lf 104465350049934)) (node (lf 16174948553) (lf 990868890009813004) (lf 16174948553) (lf 16174948553)) (node (lf 16443547829) (lf 8707863122861712195676) (lf 16443547829) (lf 16443547829))) (node (node (lf 1171593) (lf 1116978478823964700) (lf 1171593) (lf 1171593)) (node (lf 4362543129) (lf 864783493874843688) (lf 4362543129) (lf 4362543129)) (node (lf 14832853203) (lf 8707745986390446866446) (lf 14832853203) (lf 14832853203)) (lf 9445872513899808129212)) (node (node (lf 8043618172539944263818) (lf 900827139535339566) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362592315) (lf 135805524607012) (lf 4362592315) (lf 4362592315)) (node (lf 64328208785445) (lf 936833390257455130) (lf 64328208785445) (lf 64328208785445)) (lf 3514795)) (node (node (lf 124256760676515) (lf 900827140743299136) (lf 124256760676515) (lf 124256760676515)) (node (lf 44535120437257) (lf 999873890375516168) (lf 44535120437257) (lf 44535120437257)) (node (lf 110621361578709332567638062) (lf 1071964470836232234) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3342661))) (node (node (node (lf 4630618117) (lf 756688309610414104) (lf 4630618117) (lf 4630618117)) (node (lf 1369155863667130408) (lf 1117018061242564708) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 14832804051) (lf 8191246158425383026700) (lf 14832804051) (lf 14832804051)) (lf 17249018101)) (node (node (lf 29139004497941) (lf 954849991749959710) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 7084387492795500675124) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406669852) (lf 7674539170375017906196) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 140204578824415)) (node (node (lf 10537361549) (lf 1144009972192886830) (lf 10537361549) (lf 10537361549)) (node (lf 17114325179) (lf 14765416540) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 103358119886884) (lf 131407143297191) (lf 131407143297191)) (lf 3293455)) (node (node (lf 15503581351) (lf 1135014321366990912) (lf 15503581351) (lf 15503581351)) (node (lf 1679499) (lf 9445624753240890982408) (lf 1679499) (lf 1679499)) (node (lf 7584211053) (lf 1071978764487606314) (lf 7584211053) (lf 7584211053)) (lf 3490133))) (node (node (node (lf 13355835527) (lf 107212585041944) (lf 13355835527) (lf 13355835527)) (node (lf 846777897163571348) (lf 1135039056821846128) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12618104422856248573974) (lf 6936642382528994508814) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17114816731)) (node (node (lf 1237015) (lf 783718703467708456) (lf 1237015) (lf 1237015)) (node (lf 4094124085) (lf 1080981565830070358) (lf 4094124085) (lf 4094124085)) (node (lf 105785658228184424664186958) (lf 936830091722571796) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023743041)) (node (node (lf 8117414155484147122316) (lf 1035926879670681652) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 6936615357632695353352) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 990899676335603748) (lf 16040960235) (lf 16040960235)) (lf 3457315)) (node (node (lf 58827831861283) (lf 1135017070347386952) (lf 58827831861283) (lf 58827831861283)) (node (lf 13758931085) (lf 130851011411976) (lf 13758931085) (lf 13758931085)) (node (lf 1007699) (lf 8117504248913009967172) (lf 1007699) (lf 1007699)) (lf 3514795))) (node (node (node (lf 122891) (lf 878300893853155356) (lf 122891) (lf 122891)) (node (lf 1564851) (lf 6641611578635998052380) (lf 1564851) (lf 1564851)) (node (lf 16711852185) (lf 9529753614) (lf 16711852185) (lf 16711852185)) (lf 139105067180253)) (node (node (lf 1261038683667202056) (lf 1026927928699289640) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 106115557187765) (lf 12013633548) (lf 106115557187765) (lf 106115557187765)) (node (lf 1585337444088905808) (lf 8707854076080038838292) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 141304358969537)) (node (node (lf 1302685) (lf 963877535123947578) (lf 1302685) (lf 1302685)) (node (lf 56630687899719) (lf 693629112224530440) (lf 56630687899719) (lf 56630687899719)) (node (lf 9298240007368016167116) (lf 1153042459476590628) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3522871)) (node (node (lf 892989) (lf 1135023667417153620) (lf 892989) (lf 892989)) (node (lf 14966989007) (lf 8117261023746805940236) (lf 14966989007) (lf 14966989007)) (node (lf 8121131093) (lf 9445669823322025230406) (lf 8121131093) (lf 8121131093)) (lf 3309935)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 1071961176664227982) (lf 126456924258400) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698586323) (lf 1152998479011069964) (lf 14698586323) (lf 14698586323)) (node (lf 974951) (lf 140752253354076) (lf 974951) (lf 974951))) (node (node (lf 1712269) (lf 1144000076588236828) (lf 1712269) (lf 1712269)) (node (lf 8120639513) (lf 1080956277062631464) (lf 8120639513) (lf 8120639513)) (node (lf 16846151899) (lf 8707854072781503954958) (lf 16846151899) (lf 16846151899)) (lf 70927023824991)) (node (node (lf 33537051025429) (lf 963877534318641198) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341807) (lf 417834) (lf 4228341807) (lf 4228341807)) (node (lf 1099008066820260036) (lf 8191201130125690634266) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3211529)) (node (node (lf 6778331173) (lf 963877535526600768) (lf 6778331173) (lf 6778331173)) (node (lf 14027399365) (lf 1152996279987814408) (lf 14027399365) (lf 14027399365)) (node (lf 132507192058031) (lf 1071965570347876394) (lf 132507192058031) (lf 132507192058031)) (lf 3162443))) (node (node (node (lf 10000343173) (lf 810731505138958360) (lf 10000343173) (lf 10000343173)) (node (lf 417811) (lf 1144039659006836836) (lf 417811) (lf 417811)) (node (lf 121510330785941) (lf 8117504218126684389388) (lf 121510330785941) (lf 121510330785941)) (lf 2056315)) (node (node (lf 83418980732527781374738436) (lf 107212987695134) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665754) (lf 9372026952319524274228) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135028616763703500) (lf 81366679322644) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 9445881521099733975230)) (node (node (lf 121506572230805) (lf 864790093830291508) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 15838576691) (lf 1581121) (lf 1581121)) (node (lf 1108016365720617126) (lf 120952453414948) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3277077)) (node (node (lf 2751782921) (lf 954873085252239432) (lf 2751782921) (lf 2751782921)) (node (lf 1695883) (lf 8781587002582412951560) (lf 1695883) (lf 1695883)) (node (lf 7584194641) (lf 1071986461069115434) (lf 7584194641) (lf 7584194641)) (lf 3473751))) (node (node (node (lf 40134926082057) (lf 1035935126880305176) (lf 40134926082057) (lf 40134926082057)) (node (lf 1098981675319574676) (lf 1135043454868357240) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14967038103) (lf 8707529813608332689422) (lf 14967038103) (lf 14967038103)) (lf 2072701)) (node (node (lf 14429659287) (lf 878304193193394216) (lf 14429659287) (lf 14429659287)) (node (lf 8389107771) (lf 1135039055815114848) (lf 8389107771) (lf 8389107771)) (node (lf 140202699579551) (lf 1071938082556952596) (lf 140202699579551) (lf 140202699579551)) (lf 70926889590849)) (node (node (lf 52231030431759) (lf 1116999922052169780) (lf 52231030431759) (lf 52231030431759)) (node (lf 1859779) (lf 5682263782215928414216) (lf 1859779) (lf 1859779)) (node (lf 16846282987) (lf 1071964470836232228) (lf 16846282987) (lf 16846282987)) (lf 3309873)) (node (node (lf 352269) (lf 963886881576763476) (lf 352269) (lf 352269)) (node (lf 1695823) (lf 639588115316588556) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 120959433146436) (lf 2007267) (lf 2007267)) (lf 3457381))) (node (node (node (lf 1171595) (lf 878307490923020316) (lf 1171595) (lf 1171595)) (node (lf 1564823) (lf 7084360458003596869660) (lf 1564823) (lf 1564823)) (node (lf 136353804877976) (lf 882783596853936142) (lf 136353804877976) (lf 136353804877976)) (lf 141304224719069)) (node (node (lf 10268876937) (lf 1116985075893731368) (lf 10268876937) (lf 10268876937)) (node (lf 139100906021021) (lf 12013699092) (lf 139100906021021) (lf 139100906021021)) (node (lf 6913024035) (lf 130851816718356) (lf 6913024035) (lf 6913024035)) (lf 141304224686273)) (node (node (lf 1581215) (lf 1026927929907249210) (lf 1581215) (lf 1581215)) (node (lf 98531217821735768159698950) (lf 74769609555976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135037413930598604) (lf 15972810788) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3506491)) (node (node (lf 7315365901) (lf 117660831187030) (lf 7315365901) (lf 7315365901)) (node (lf 13893165199) (lf 846753699786424332) (lf 13893165199) (lf 13893165199)) (node (lf 8389566517) (lf 122059079008326) (lf 8389566517) (lf 8389566517)) (lf 3424627))))) (node (node (node (node (node (lf 155655) (lf 3408249) (lf 155655) (lf 155655)) (node (lf 3154436111) (lf 1080981567642140758) (lf 3154436111) (lf 3154436111)) (node (lf 53331750412361) (lf 999876089398722572) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712114405) (lf 122059750096976) (lf 16712114405) (lf 16712114405))) (node (node (lf 1171471) (lf 85768349646859) (lf 1171471) (lf 1171471)) (node (lf 9076653869361316282518) (lf 8855464061865049227292) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376104027) (lf 1062927584633110542) (lf 6376104027) (lf 6376104027)) (lf 139104664527069)) (node (node (lf 85232590831888008332066826) (lf 1144021519011135528) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864795044787683484) (lf 135803645329444) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 15504007331) (lf 846761396367818778) (lf 15504007331) (lf 15504007331)) (lf 1157564758855909568)) (node (node (lf 105563720745112) (lf 1116994971498381370) (lf 105563720745112) (lf 105563720745112)) (node (lf 8486430125394151096454) (lf 9127100424) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856897071) (lf 1062952873400696874) (lf 62129856897071) (lf 62129856897071)) (lf 3506497))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362461225) (lf 138547794247776) (lf 4362461225) (lf 4362461225)) (node (lf 1744981) (lf 7305793435686459179020) (lf 1744981) (lf 1744981)) (node (lf 2023639) (lf 140753327095916) (lf 2023639) (lf 2023639))) (node (node (lf 10134659219) (lf 810734803673841694) (lf 10134659219) (lf 10134659219)) (node (lf 12953526441) (lf 9298275998224501112872) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 9445732842930482954254) (lf 1810525) (lf 1810525)) (lf 115457138711704186634616894)) (node (node (lf 33537050976269) (lf 1035923581135798318) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341855) (lf 13154803780) (lf 8523341855) (lf 8523341855)) (node (lf 134156258156740) (lf 8117504225823265783834) (lf 134156258156740) (lf 134156258156740)) (lf 3244301)) (node (node (lf 6912548903) (lf 1035933476740448320) (lf 6912548903) (lf 6912548903)) (node (lf 745551) (lf 8191237149027105013768) (lf 745551) (lf 745551)) (node (lf 9372026984762366017710) (lf 1071971067906097194) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3211601))) (node (node (node (lf 1105927) (lf 878307490654584856) (lf 1105927) (lf 1105927)) (node (lf 1482805) (lf 1117019164512288870) (lf 1482805) (lf 1482805)) (node (lf 14295802005) (lf 8781641047976964751372) (lf 14295802005) (lf 14295802005)) (lf 8523833403)) (node (node (lf 117110136348821) (lf 1080971123556745246) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126003273486450842) (lf 1144019866924875840) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135028616360984732) (lf 990873288056274964) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 70927023841393)) (node (node (lf 14832345237) (lf 954870335466537012) (lf 14832345237) (lf 14832345237)) (node (lf 17248559295) (lf 630578717441228808) (lf 17248559295) (lf 17248559295)) (node (lf 8255283307) (lf 882808885621522468) (lf 8255283307) (lf 8255283307)) (lf 3522841)) (node (node (lf 12349415590) (lf 1035937874786959432) (lf 12349415590) (lf 12349415590)) (node (lf 1925259) (lf 8781641045777941495816) (lf 1925259) (lf 1925259)) (node (lf 141303419347153) (lf 120958896275516) (lf 141303419347153) (lf 141303419347153)) (lf 3162463))) (node (node (node (lf 9740205152083657170948) (lf 1134990678310223896) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 319511) (lf 1144052856904466556) (lf 319511) (lf 319511)) (node (lf 16711868629) (lf 84671925010446) (lf 16711868629) (lf 16711868629)) (lf 114852675792889672658419772)) (node (node (lf 1253401) (lf 954855489308098600) (lf 1253401) (lf 1253401)) (node (lf 4362575901) (lf 9298276037806919712880) (lf 4362575901) (lf 4362575901)) (node (lf 1144036915261587614) (lf 107762072190996) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 70926621089857)) (node (node (lf 14966579351) (lf 864793392365174842) (lf 14966579351) (lf 14966579351)) (node (lf 11953940559313576148996) (lf 7674512142180183867400) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68727060930661) (lf 990906273405468708) (lf 68727060930661) (lf 68727060930661)) (lf 3506485)) (node (node (lf 4093992973) (lf 1035944471856726100) (lf 4093992973) (lf 4093992973)) (node (lf 6375989319) (lf 6936642381429482881036) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 130855037943876) (lf 2056419) (lf 2056419)) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 61026049810447) (lf 1135024763170685014) (lf 61026049810447) (lf 61026049810447)) (node (lf 1513271052884099144) (lf 882782497342308364) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16980549845) (lf 130855843250256) (lf 16980549845) (lf 16980549845))) (node (node (lf 11745353871) (lf 1026927927893983260) (lf 11745353871) (lf 11745353871)) (node (lf 3825639449) (lf 1080950779504492574) (lf 3825639449) (lf 3825639449)) (node (lf 6376087579) (lf 8781496933888400261134) (lf 6376087579) (lf 6376087579)) (lf 9445872513900345131228)) (node (node (lf 120409073901723) (lf 864786795295408174) (lf 120409073901723) (lf 120409073901723)) (node (lf 1135011022429913244) (lf 1466404) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 59930162520133) (lf 1071941381091786778) (lf 59930162520133) (lf 59930162520133)) (lf 3227907)) (node (node (lf 2886000675) (lf 1144016569262653498) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 882780298319052808) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438291503) (lf 999906875724562474) (lf 69826438291503) (lf 69826438291503)) (lf 3195205))) (node (node (node (lf 2483101701) (lf 125353654517827) (lf 2483101701) (lf 2483101701)) (node (lf 925737) (lf 1035953271707844708) (lf 925737) (lf 925737)) (node (lf 64327135043605) (lf 8707745985290935238668) (lf 64327135043605) (lf 64327135043605)) (lf 13872528070710259515448)) (node (node (lf 1220629) (lf 878307491057238046) (lf 1220629) (lf 1220629)) (node (lf 16711622825) (lf 1080959575597514798) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057693) (lf 693635708891643924) (lf 68725987057693) (lf 68725987057693)) (lf 141304358887647)) (node (node (lf 10478164998020038606868) (lf 1116999921649516590) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114341567) (lf 13960110160) (lf 17114341567) (lf 17114341567)) (node (lf 13208400238163494748198) (lf 120956614574106) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3211535)) (node (node (lf 11745435815) (lf 1116998270033264704) (lf 11745435815) (lf 11745435815)) (node (lf 1679555) (lf 9445615746041636225032) (lf 1679555) (lf 1679555)) (node (lf 9372022478413690945710) (lf 1153042459476590634) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3342673))) (node (node (node (lf 2617368583) (lf 954870333587488792) (lf 2617368583) (lf 2617368583)) (node (lf 93091568025198314593337364) (lf 1144040762276560998) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232641470535) (lf 140746884644876) (lf 52232641470535) (lf 52232641470535)) (lf 16980599003)) (node (node (lf 7822230218758660702340) (lf 1135014319085289502) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575931) (lf 9298276011418640646208) (lf 4362575931) (lf 4362575931)) (node (lf 53332690001951) (lf 1153002877057531924) (lf 53332690001951) (lf 53332690001951)) (lf 70927023808609)) (node (node (lf 103914386137229) (lf 107214464090164) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151800) (lf 5682236760618164142088) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449960491) (lf 12616957988) (lf 7449960491) (lf 7449960491)) (lf 3490077)) (node (node (lf 3959808043) (lf 1117002668079775816) (lf 3959808043) (lf 3959808043)) (node (lf 14027432077) (lf 8781650052977196253192) (lf 14027432077) (lf 14027432077)) (node (lf 1007733) (lf 130854501072956) (lf 1007733) (lf 1007733)) (lf 3375457))) (node (node (node (lf 7379454317793297612932) (lf 878288799225069596) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1515687) (lf 7822176177757792567324) (lf 1515687) (lf 1515687)) (node (lf 16711868569) (lf 882783596853886990) (lf 16711868569) (lf 16711868569)) (lf 141304224768237)) (node (node (lf 1261038683667218452) (lf 92368305651752) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8389107765) (lf 16577003528) (lf 8389107765) (lf 8389107765)) (node (lf 70925010313297) (lf 8707800032884510294036) (lf 70925010313297) (lf 70925010313297)) (lf 141304359002353)) (node (node (lf 122606218076303) (lf 954865384912748602) (lf 122606218076303) (lf 122606218076303)) (node (lf 8412634141899923931268) (lf 8707529810309797806088) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104396091627) (lf 14764703780) (lf 139104396091627) (lf 139104396091627)) (lf 3424567)) (node (node (lf 303117) (lf 1117009265149542484) (lf 303117) (lf 303117)) (node (lf 6375989263) (lf 8781316788803793485836) (lf 6375989263) (lf 6375989263)) (node (lf 2007157) (lf 8191291226307494019142) (lf 2007157) (lf 2007157)) (lf 3539307)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 130854635823270) (lf 125353654517856) (lf 130854635823270) (lf 130854635823270)) (node (lf 1080978823360118984) (lf 999876089398771724) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16443416757) (lf 8781650099156684619868) (lf 16443416757) (lf 16443416757))) (node (node (lf 14026924169) (lf 1116999920441557020) (lf 14026924169) (lf 14026924169)) (node (lf 8120705081) (lf 9298023796645367906344) (lf 8120705081) (lf 8120705081)) (node (lf 16846135515) (lf 8117459183229922230286) (lf 16846135515) (lf 16846135515)) (lf 9335178535360133824700)) (node (node (lf 8043618171440365453450) (lf 954858787842981934) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592303) (lf 130849870561316) (lf 4362592303) (lf 4362592303)) (node (lf 13134604257418382426148) (lf 990876586591207450) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3547567)) (node (node (lf 55528088969251) (lf 954868683447631936) (lf 55528088969251) (lf 55528088969251)) (node (lf 13490512069) (lf 9127149576) (lf 13490512069) (lf 13490512069)) (node (lf 110621361578709332299202606) (lf 1153029265336860714) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3162439))) (node (node (node (lf 2483200005) (lf 878294296514854936) (lf 2483200005) (lf 2483200005)) (node (lf 434227) (lf 1117018065000661092) (lf 434227) (lf 434227)) (node (lf 14295916741) (lf 108861046964236) (lf 14295916741) (lf 14295916741)) (lf 16712114361)) (node (node (lf 46731190542357) (lf 954870333990141982) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064422427) (lf 1080962874132398132) (lf 33539064422427) (lf 33539064422427)) (node (lf 12839492374438441861148) (lf 8117261028144852451348) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 140203773386943)) (node (node (lf 12684861595) (lf 1144021519413788718) (lf 12684861595) (lf 12684861595)) (node (lf 12819226783) (lf 14899142750) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365720846534) (lf 107756703268900) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3326223)) (node (node (lf 8486285992611741450374) (lf 1144019867797536832) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695939) (lf 8117504215927661133832) (lf 1695939) (lf 1695939)) (node (lf 70926084202577) (lf 15838576682) (lf 70926084202577) (lf 70926084202577)) (lf 3359063))) (node (node (node (lf 13355901063) (lf 1026904287253135384) (lf 13355901063) (lf 13355901063)) (node (lf 1098981675520925874) (lf 1135039060579942512) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967038163) (lf 7231790287708884205582) (lf 14967038163) (lf 14967038163)) (lf 17114816699)) (node (node (lf 2080579607) (lf 810740301231980584) (lf 2080579607) (lf 2080579607)) (node (lf 33539064504349) (lf 1080989262411497568) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424664121374) (lf 999880487445282836) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023611969)) (node (node (lf 1302559) (lf 1080962875944468532) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 7231763262812585050120) (lf 1614019) (lf 1614019)) (node (lf 15906726115) (lf 999906875724562468) (lf 15906726115) (lf 15906726115)) (lf 3522851)) (node (node (lf 90068884532267569981440010) (lf 1144024265844047944) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906611405) (lf 140746616209416) (lf 15906611405) (lf 15906611405)) (node (lf 111830139851395718072385586) (lf 114362363281476) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3539297))) (node (node (node (lf 221195) (lf 837755301926486044) (lf 221195) (lf 221195)) (node (lf 1466535) (lf 7822203199355556839452) (lf 1466535) (lf 1466535)) (node (lf 16711753881) (lf 1062927584633061390) (lf 16711753881) (lf 16711753881)) (lf 139105067180221)) (node (node (lf 1253527) (lf 1035920282600914984) (lf 1253527) (lf 1253527)) (node (lf 139101174472891) (lf 1152999578523328526) (lf 139101174472891) (lf 139101174472891)) (node (lf 1859683) (lf 122055723565076) (lf 1859683) (lf 1859683)) (lf 141304358904001)) (node (node (lf 12953313437) (lf 102263910301754) (lf 12953313437) (lf 12953313437)) (node (lf 56630687948871) (lf 7231817306008113594376) (lf 56630687948871) (lf 56630687948871)) (node (lf 1135039063399416036) (lf 14898937892) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359035)) (node (node (lf 892941) (lf 1144030862913814612) (lf 892941) (lf 892941)) (node (lf 16040730831) (lf 8191048000041778364428) (lf 16040730831) (lf 16040730831)) (node (lf 8121131061) (lf 8191345269503022563398) (lf 8121131061) (lf 8121131061)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 1071961176664227982) (lf 131950724382816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698602707) (lf 7231970430594467725324) (lf 14698602707) (lf 14698602707)) (node (lf 974935) (lf 129757271130206) (lf 974935) (lf 974935))) (node (node (lf 1712265) (lf 1144021518205829148) (lf 1712265) (lf 1712265)) (node (lf 12953526453) (lf 1134999473396383784) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 8781641049076476379150) (lf 14967070875) (lf 14967070875)) (lf 70927023726687)) (node (node (lf 51129237069845) (lf 95666840535086) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341791) (lf 1466410) (lf 4228341791) (lf 4228341791)) (node (lf 134156258156770) (lf 103364428267546) (lf 134156258156770) (lf 134156258156770)) (lf 3227913)) (node (node (lf 55528894308389) (lf 105562445185088) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490495625) (lf 7231970428395444469768) (lf 13490495625) (lf 13490495625)) (node (lf 140203907735727) (lf 990906273405468714) (lf 140203907735727) (lf 140203907735727)) (lf 3195211))) (node (node (node (lf 13221568645) (lf 878300893584719896) (lf 13221568645) (lf 13221568645)) (node (lf 1482931) (lf 1144039662764933220) (lf 1482931) (lf 1482931)) (node (lf 14832804037) (lf 114358605185036) (lf 14832804037) (lf 14832804037)) (lf 8523849851)) (node (node (lf 83418980840616371454885892) (lf 1026907585788018718) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001394393243) (lf 1080966172667281466) (lf 138001394393243) (lf 138001394393243)) (node (lf 995415378645057692) (lf 846758097832935444) (lf 995415378645057692) (lf 995415378645057692)) (lf 9445881518900173848766)) (node (node (lf 121506572230797) (lf 878307492533633076) (lf 121506572230797) (lf 121506572230797)) (node (lf 8657575997) (lf 15838666860) (lf 8657575997) (lf 8657575997)) (node (lf 9076870067985174806694) (lf 122052099260452) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375385)) (node (node (lf 2751766537) (lf 963880284506996808) (lf 2751766537) (lf 2751766537)) (node (lf 1794243) (lf 9445669789237164769288) (lf 1794243) (lf 1794243)) (node (lf 8657969233) (lf 1153052355081388074) (lf 8657969233) (lf 8657969233)) (lf 3490135))) (node (node (node (lf 9740061028098481635332) (lf 1080947482781679640) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 466967) (lf 1135043458626453624) (lf 466967) (lf 466967)) (node (lf 14430036119) (lf 9445399576558056931342) (lf 14430036119) (lf 14430036119)) (lf 68727731888189)) (node (node (lf 14429642899) (lf 864783496760524840) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 1144046255204073568) (lf 68723570860061) (lf 68723570860061)) (node (lf 1144036915530088654) (lf 1153002877057581076) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 70926889525345)) (node (node (lf 10551960982613777399830) (lf 1135006071473012788) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 666607514057605128) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 1153029265336860708) (lf 1941613) (lf 1941613)) (lf 3375413)) (node (node (lf 892971) (lf 116557561462868) (lf 892971) (lf 892971)) (node (lf 5436465223) (lf 639588115719241740) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 8781641078763290329156) (lf 2007251) (lf 2007251)) (lf 3539301))) (node (node (node (lf 1269899) (lf 900805696709787676) (lf 1269899) (lf 1269899)) (node (lf 2023615) (lf 7084387479601361141788) (lf 2023615) (lf 2023615)) (node (lf 1117010369560772760) (lf 936826793187688462) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141304224719037)) (node (node (lf 1253513) (lf 1116999921246863400) (lf 1253513) (lf 1253513)) (node (lf 106115557138589) (lf 9933086740) (lf 106115557138589) (lf 106115557138589)) (node (lf 7181459491) (lf 140747421515796) (lf 7181459491) (lf 7181459491)) (lf 141303956250817)) (node (node (lf 1286297) (lf 1035930178205564986) (lf 1286297) (lf 1286297)) (node (lf 127008023060679) (lf 846751500763168776) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135039063399366860) (lf 17180917796) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3350935)) (node (node (lf 1433647) (lf 1026938372113596502) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 882782497342259212) (lf 16040845519) (lf 16040845519)) (node (lf 7852564565) (lf 8781650087062056714310) (lf 7852564565) (lf 7852564565)) (lf 3473779))))))
set_option maxRecDepth 524288 in
private def p25000 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21ac32586bb0b3e089c41c47e190461f82458c0d7017222c447589d69163192c35e84dd11d622c2466c01d0022033c1e283b500fe01f474084bd01ae213447b80b911fa26cc46686d702e6137453248fd8dc612ac494899291ef27cc3718996909b257c371893c843711541e283b5002e004430286090c16086c4a2894912be11ac237806f1282253425e883d00ba12ac5e1421b8c16004430386090c0a11541e283b5003a005c47e846b08de01bc25e80cf043623dc42689e31376067c02e8b8691ef23dc0cf88571472271405c84ab125301745b448f79252219e47b8866925302e46638b5f095601744e9491b803e005c35d86bd0b3e166c22e8e9491fb181c304860508aa0f141da89db13fe283c0cf89fb097a23de2558d6e8513188422a826d05560a24473c46710b7266c4fd86eb0dc61b5c5038a0f1426192c35d859f044e246a144c45505120aac136862110b6265c4ef86eb0dc61b5c4f589f313ee192c35d859f044e245a144c2a505620aac144826d04d6188403f883d127a25242358941129a017437586e30dae255c4af896301e6192c39f82c90d761c6449c859f0b361dac11c8315121225540d288c38c3a09a242dc01d00220a9415880cf1186187442d80b915fd230e155826f04da115403e88c311ee266c4b988e7034a246c10f859d0b46281c36a8a1291ef115447e885b0172007400882a50562033c155801708d601bc47b8011002e0ac4235806f08aa230c47e885b0172180c00e82a5019e0a24138826f04da18841de807f00fa008449485e70a7614e4734817314061bac37189830c96166c52a4a0393822d7445d49838dc61b5c38a865114c9230e47e801d00220a9415880cf04e209b403f807d1d0605cc461492984da09ac03f82c908aa23f442d80b90c060a24137807d12521c5451589770daa239c50f81a5123e167410f4715846e1b5c4c780ef059a1d1412787150ecd24a6136826b00fe0b240088017056211ac03782a50c6e188422a86bb0d7a166c2d184570bda140410d86eb130624a40d288e690b70ac4155826d0c42211442d89c790a63a0437586d710be21ac325859b0d7523f600e8011054a0ac406782ab04da09ac03f81a711fa239c725897384da09ac03f89730592195c3288a130d96283a461c0170022216c50188c3017211ac03789c716bb01745ae4e83803a004415282b1019e005c741885b140602e4235806f11d6271a741c01d00220a9415880cf055609b4135807f034e23f44738e831c97392c4208e810ca20b22725c0b91c953a0e136826b078a0ef403f89730592195c26f4e4b856209b4135807f002e0044235806f11d627044b586d70592195c4eb48fd85620aac00b80111336211423580b900de23de4c988eb80ba2db2473c603046e0a2418a82cd04d21dac38c875f0336093222ac07f11fa188475288f911de3aa446f8e830dae1814482863b0c9609ac136828905620a9435e86bb059220d446b84c90b3e166c46d823711aa23dc18a861d03561154475846709ba239c45080b901ae238e077877384d2392c39f44558c3a036413487730e2a1efc71c845511ce0dd423888e29d5323bc75288f90c4201fc00f8017055618ec2ed85e10bde181c30286090c1623cc48088e711ae1b2411b8905065e1af435d82c90992167c2cd88db11ee06dc322861d09f20a1c06a845d11d61ee620c87b91c713a9e3a1880b0f093a9647786210dd61b7c46f890105563a8e302863a926b3a7c35e48d180fe22744688935131e3a8608282db1a23073c68841679c561c5c3f540e5803a005c22e816701c93a7e1e283bd02f6138274ec61504b52d7603f807d169a2dac0ac8b5c9d3703fc037421b876a0044010836f10a6277c50b894d13820d840cf821a9d330f141de817908de138274bc9af0dd6288a74ac1b7050d3a4e38a87449d23297416389869d1f13740b94e8d94460f141de89af1cbe1b8c3118e8c9c6f090471b4e8d94ba192c35c86bb06761382745c2410c46195c2f64e89833a066c4a84e87833a268a742c23f04ad096e11f825a9d07240446f86e311dd3a0642988670dc6211273fc0fd00dd39f60e78e7b8c8a0aee11c82ba9c6f195c71b4e7980fa01ec07f80a09cef1f84411873e9ceb208c3db4e738c961aea10dc05d1701086610c827b04351cf63f9873c8d3312640894255847e095234ac6990bb61a52163c2410ca20b1a738c241058139be30786968a4f18940d985070a71148629085dd0a4d39b65638adf0dce2b8a573cac915ce1b2c5744e6b8c261472156c2ad039539a622d83848f23200c3c84e67854e072c732c27b069d398e30f84549c67010c7194e6190161dba1c3c359070d397e5308a230dae26ba0e4c1c904de073272ec1b50a0214e272dc7291cb31fcc3e24e5786a6144c01d83669c830834045475b9c821d6a72ac49f0791394e01d81bf072239460268062811701d40454e4f88a21ee62eb87b910361fea3cbc8130f2d3936134875f1c97208c3b54e4980a2022a723c8130e59391640987489c871d2c720c8150e5d38fe12f8265068538f625585fb0cd11f4e3ea87d29c770c5411c81cf059e0aea71cc41908a138de19a82c89c6b0cd432b82c49c670f541b7453f836a14fa718c46301ba120a717c4f90a2d38b6145823703420b841264e2b89f214b2315c6190c55) (q (ReplayFast.packedGroup 6 0x1dac35a86bf0b36167c522892d0c3a0c7235ac657130e20f4464831f0472179c313845b08ba1ad429b8287148a068c461483d80fe01f40708e8e84af0a7c30b823f04ad14f60b387e714a2288c11f83c5077a01fc226853d04fe178c31182c909be298472f89870d92133452e8b1b16020c0415b8b208fcf288c30b823f0dbe1b4c74b8a5d14c20a7c180864b04b2110c349453d82ce288c30b823f08aa14f414f87e714c21b2452e82578602095a3f3c61f0c2e01f419787e710c6036442f86bb0cae261c18e821912590c7611c8299053e08fc0d2831d04d21dac3b687190e261cfc3bc883d04b202bc077485f8b3e0884496483d863a0b2c1808e7d14b91f9e197829f089a185c11f83bd0042005c06284731d3e09644e783850d7e0bd42cd859f130e291449681cf06ea366a29ec44d135e397c74682b18b3e086e113892c82cf11541de8021002e0044310821b089a059c15c82b108e211d43048385128220f4037863b129a017413782ab116a24f44aa86eb0dae14f44ab859b12c50ac615c81670436188422a894d0562181c31d82ab127a213437586d712ae258c2b9864b0d1e23f434842b1857225344a2844d004200741e284250c420f1c00f8951056211dc41e80d90fce18ec135826d055624f442686eb0dae255c4b1864b0bda1aec2cd850a8fcf187c31085db0c0a21344af86df0d92255c4b1832f0d761af42c0859b0992255471c81a71c561da63de86378fee1f9a158c2b912a200841da801106e225344a28621078a11ec4a082b106c218ec302895f097a12ac6ee42b98c42182c152863a82cf188415c863b0c0e182430285ef0bc2176c22a828d046e086c30f807f0c6e217c43389f313c61b7c364819f13d627dc19782c90d7625bc2c0859b05b2279c12681a702ce1da2433c4550436188415c863b0bde181c3028609003e004442f8637076a00841b885e10bb6113400b886714721b7c3648a31147a0cbc35d86bd0b36167c74f81b701ca0a1a433c3b5078a12f42268621033e22c4433847713a61b244eb832f1269219e0cf828d048e007400880cf10ce08dc30f80d901720944663875f09d61c64493485f876a00840088371048e00744ef8a17033e22c44e08477019e217c429463780420ed40088371048e007431b89df142e067c45889c108ee033c740885f8172332231bc63700420ed40088371051a1b8c47b8a39033e217c740847713a622c61b08d5890bf08dc06c80b904a220e647380ee8e2b206c3a04637876a0f1425e802100220dc4123801d132e267c4d189b3033e12ac6aa8361132611dc0678e810172331a15cc455051a091c10d861f0c420074008826d055618dc158883908e2033c15c8997133e211405c80d90e2a26dc42f864b0d7a132471c87b78f6e1c6439f80ee90bf265c4cf83c5076a12f44d984ab19e51c5622683c5077a1a6c26684df19ed0ae62268021003a0f142128011048e033c138826d04d6187c42f80d90e2a277c20c860301720ae42f388b112ee19447458a270d9628aa458c603051a08dc30f807f00fa0b341278c5b19761d7c38c87b71c7213240ac817311750ae6146823700fe0b242f6897709ee0b341278cd919761d7c15c87f98e321fe42eb471581b209bc136826b051a187c226807f0dd61b5c46688eb05921c544f589f70b3622c238ac0d90c3e180c05c80ef0e2a1cfc35e87190992249e3db8e3891d7036430f85e7124e14ec20c80b906e603bc2298e750e7d233636b8021003a0f14212828d119a179c4938603017223ac7458982924f23dc32589f691d71b8c14682370c0602e407787150e7e192c38c8a4913161dac0d388ea919b0ef436b83c5051a01fc164892709c21af446649278dc6091c493898b11ee0b3405c81750616338a493c3c5076a249c3498175097d249e0ba830691fb0f141da88fc90bf008400e83c5084a0f1c1da801f1d02214c4e386eb0dae217c435864b0bda142c2b9868f0d2223f60a684be91d70c5413448e7914e1d02466c9f70c0602e438a48b184de09b435d85e70a7120e615882ab04de09b410d861f089a188422a83bd0042005c008806f070a20e406c88b100ba22d446689a7124e239c4d148cd80ba0ef400b8021070a09c4137826d078a01fc03e88eb119a137c0b988fd124e286c36b8a4c924f140429d48fd80fe01f45ac8b7b17962e1c0ac819f117d23ae1de83b50042004420b88eb0dd6286c5d98bb90a760e3c280836f175123ae520853b0a0228c4473c19f170d2336137826d04d60a3411b807f119a286c37180f314921cfc325871905921aec3b5897f0b3e0c5449381a504d123362cd853c916b0dd45d948b19326270437186eb0dae274c4e589d70c961aec2cf8227122520e64228e8110a61bac36b8838914f206c3b0485b8cae1af2144c7190ed609a210dc621043618ec155826d08aa0a24235885a8513188410d863b05120ac4155826d08aa005c008806f11ce188431d82a50562007400880cf114e25344ef8853116a2702453c6210c760ac423d82a5055609c4136807f00fa2334458893d107a1b5c06b89631d1e229a458c011003a188431d82a50562033c15588b1132e21144c988b5817223aa458c011003a188431d82a50562033c138826d00fe01f436b88fd01ae22c445a8e8f13ed23f636b86eb056209b4310883990be) (ReplayFast.packedGroup 6 0x1fdc3ac484580fe1dae120865705911c66134876b0e32201431847db817605562568105196d03960b380e5123605543b0c9b70dd228aa0aac0e50ec2055447544f78f0a095e405880882ab059c10d807f0dca1ba44d588df02aa24f415882cb05aa0b1c4b341558536192c3118619078a0ef411f86110d1e157c2b98e87134617cc31888070e261f6c28b84f709f217b44d3859b0d761ae419d845709c103960b380e502aa095a41ec0d901ae27ec41e88ba84af095c51586c5144d095e36d86cf14c905560aa885f04ae1b6c1a4822112610d2603e887284af01f41108873123d05560aa8a1f0db629520aac6d90dca289a072c1670ec205541658303060203941a48011003a032422a88450d9e214c12b894c908b21ac4b18257816a066c12b445591121b3c44e43498c460cbc32586bb0562253437289570b3e0884484425780fe01ec6638caf02462f92072c011003a059c3b0815506060c0406482f711de1b943678905065e192c1a480e482ab01fc03d8257108a1b9436d86cf124e115448088db120a1a5432589350ae61a4c0aa88f30c2221c446b82db0342251222ac8450dca1b6c367892704ae11544c58955131d115642286e50db61b3c493818312920cbc4aa889905b60d3c14f84550336251603f807b1289255603d86950c9615cc34986111d12353c0f98c08929301fc03d889d14ca0b6c34a8573147a06744a2cd4b1a0e048c5fe4935803a004432586930c1e18440674927878e0ed452c8a550d2a192c2bc88fd8c1a1a4a422c183108923e650f86cd1455211612b897700fe222416d8845053e239e1a7832d065622ec48f81051a21211644488ef003a00444a680c9033624a23b0c3c5076a1d8425f814702ce1d841da83c5097e21140c1891a908b0ed41e284bd11fa12fc42288ef11ce0ed41e28183097d22c607988679d26203a422c6e50dd221143258183136d211603f82c710ce1a1c0c189ab0ae6211412ec23f04b9219e03f82c70d2218443068183108b265c46f884512ce24f474380b905aa32fa3b0c167088611043b0814d10ce19e434688b1030e23e448dc6cf0da2267a47cc1670c52246c4cf8a2b0dce20f447c8a1e9237059c31486e50dd226ac4db883d11f31204461c4150b9922c6165830105ee0d141a4816711f2230c36788b111dd23e611786e511dd230e03e80e504420ac44ab8963121221ce2cf821881cb007c00b883511b6235c47c890510e2188c35e80b50d7603942cd859f036e235414381cf15f51d8648d88cd04ae249c37286db0d9e1d8448088d711f2241425d88730c9621c434889290ae60684479476180f61d8446188731a6a07745fe4761928a1d8212bc07f0482095a439c07f09760b1c43b893510e5251603f895f14ca0b541978e71131524d616d89389187066c74489571186258a494c07f00f632fc683811b17f9249e477885312ee25340cd82d5197e1d8405a84bb1111246e10d84bb11d601fc16386e50d9e1ba44db88df1356259c43d864b05b61a442b98e871a9d23ae47788e7845a267a466c23f053e0962461c64b0ae61a4243bc2ed05aa21da458c2b11299219e16583c5076a130c10d885f05fe1d8242fc8ef0db624023b0c2b108ab253436d895e85630a6c30c82370bee066c146c631049a092e45388068437086c51386dd133d086e36d86e91365059e22a81670436256c158824b02fe288c431828d017227bc25d8760851b288c146876194ba1b8c0c189ae851b218c0a6828d046e01fc25d82c713de11f44c3860310ce232406b80ef0e821c4c3b082d5049d092e158845502ce086c4ad828d078a0ed444a8743097e130c42f8863016a22c412587610e261d0407780f501b201744618a0a9163256c05a807f058e261c16b8ce290bf0ac41da83c5097e059c51183bd0042005c234847314160e144e7818502f23a5c7468e5f11921384528859b099e29141ba8dfc8e870074008844301a10ac610d816708aa0ed401080111446217c07d82b108d211b44f789cf06da22c43a188cd14a2061474b474394ba1b8c4d781810e85233630685730a3a179c34748b192b628d40cf88b08563217c0b38455030a26bc74b8e5f1d1a0ac4528485f82ce115410d885f112a060c11689ae918711944e7486782ee219a42fc86312b60a3408c80b510be092c3b087130e8203bc06c80d7141623240be88679cbe20f619d883c84970b2c14682370336092a42fc89512b601fc42f82f105ae3a4242fc89512b601fc03d801d0022218c06480b517ce1f9e659812319c1086e0b3807f00f61f9c44a885f0436055418282ff14ba26bc3718a228437217c0b387e7112a086c11f83c5076a053425e861104b9217e0b387e7112a051c0b387e7112a05140c18a23135e397c3718a5d0c22192c34947178e2e1e223f3c21b003a004408c87e701f6032a3f3c11904360f141da84bf02ce086c3f389ee8d6b12fc25686b48fcf1ad42568a228e8722541da89ef078a297426284b10d6b01fc03d8cf31a5e046c622453d9d4e03ca18ec80b0e85095e19482c08437059c22a8a230fce294429e8a0b04ae26bc72f86e314ba192c18e833904350c7631382b10d75095e22a81670a7a282c2348863053211944e7805d0c4e1f9c5288a230c2e08fc14f825714ba1b24530832f1236195c4c3883d1192035c079873f0e32))) (q (ReplayFast.packedGroup 6 0x41415e478f84720af23c4c82310411dde2478159020d1d8e40a878e8c7718ec0414745888612fa31dc36508af1cac3bf8794855b1e6c401873084371f1c40987a48403086c0728349055a211422b8201045a2352319c4050141080603e822711b608e416986450c7622843a2810510e205fc41a829506861e143c0880b10461dbc3bb82bb0402080c57b863304d11d1603f807d18d6080c68d463b878a0ed403e8175098621c447784af1942080c6d7463381ae041441a817f10e10ab64808227126109ee3c4878b103d086e10d807b00fa105403680a0843709ec010821b0c460abc31d8609076a00443038371057201f4196801d055a39e406786330e8a244c42489410172317c1018cde8e8b37a41b0885712a202e467f463380fa245c65682031b750b5e405876284f7086c31984150042188c157863b0c120ed4008860706e2176c15c833d003a027c0e5827b0d7a3a640678e81101227044ef894d05ae285a319c21b0c460abc31d86070c1217bc15c884500fa01ec008801d1cf20284067805b00da18cc1678745108118ce00e8011019e0cf47408633101300841da801106e20cf4371884d11ee274c16b8a388e8b00841da801106e225ac49c896f05ae25ea319c295107a03cc3a287d50ece277c4a685e38172093a10dc21b0bc518be41187768bc701f419682231259086e14b8619108a01f419684570436178c4c582cf06861e1440588090c65178e14b86190be218bc404880b0f0a0ba41a14457862a0c5c48644558c3218ca10dc33d0435114e19b8214836306c429d44398656232216bc3610172339a0e7c0db0832114a0e6c24b049d059e41c824e803f039400f81670ec2178a0b3c01f01ca0a9c0e383c7077a09ec14181af036216a473988771d46294453086d31445007e07281cf054e007c2e5809f0399007e0b381cf01ca0a9c1e383c5077a008400f82d70cee1a242b981c704ee09ec14181af036216bc28586bd0bda115c0be84e085af03942e682ad813e0722146c2370bee0a320e7c1cf01ca1d840b382d7087209ec19d82ad08a9218e22d84e0855b0c140c382ad0d1f03fc0c3443981ca1d8416b864b0c46073c0b383c7078a0ed4010801f003a1aec2cd888908aa0a84347842508721ad222ac76105ae211422a82390c96218a444c0e50ec20b5c32586230d76166c35e884508aa08e40e78167078e0f141da8021003e115c3478863860e0b2c0a6886311111a3e3258623047e184434785ed0ae6142a347c64b0c4608fc30883050bda1a3c28584bf087e1482444c8bb0dd2268c444893c9177253450b88898bee06844444895886a17b20e7c0e50ec2073c03e82d7065a24b411189ae90c718342b9868e839f03943b0816705ee0c0c1808987039e06144ad8895003a004443180c9016a05f445d48c9835e085245dca6114460f141de807f09ca232426881051971073e3b0895b112a01fc03e832d125a073c45d818510c602d4658810502fa2322444c889051b1864148828c91770074008887a865b0ce42cf821f835e087a0b3c167057203940b3823f0542184412c83c5076a0cb432588f90d2511564c389670dd225da196c16701ca08fc150861104b201fc16383c5077a0b5c1a780fb04fa09fc196832b09ca11540638147121217a43494455877a0f14272807f11a2246c46b84550d9e22ec750891e9237261c367897691af01fc51188c9112a0b6c46b4909890611f4231839b1ccd23e622188df828e12fa0b3c0e502ce1d8631082af1d451d0e19c85a88bc7178c50f8a510dd226aa2f1ce970bc61b944cf45e38dce1ba450f416781ca059c0e480ff00da120a16bc7611cbd059e072860f02ce12ec34986950bc6192c3a182d70ec20a9c1a7827b038d21de47c86e50d9e29623a1c90901c90b5e03f82c7078a0ef4511898712b6298472f86d302ee294446484e50ae6134451a81a105aa35320b3c60f00fe0b1c072887711be192c34986910e86246c4c3895b112a0b5c493857302ce28d2493ca51115a3a5a48dc6231211237e07288df1cbe243e3108909855e18ea46fc0e5054e237c473c6210c75237e15383c5077a01fc511898712b6225453082d7069e0cb446484e511af13440828d1c90ef0074008887710f703ec064487781ca183c43b82a700fe0b1c43d864b08aa237c46b897705ae239a46bc2a70d9e0d3c196832b11a121ee30788770d22235c22a887b11bf2534367896290f701fc163887b0dca1b3c52c898f0ae60b5c0b38a3c90f701fc163897714560b5c366887a91af0394456c2a7065e0d3a43bc7610c961a4c3a1887711132534374893c90ef1d84325869100fe0b1c43b89771112267c16686e710f7287c2b98167142d21de03f82c70dca1ba44d5887b10ee15cc4d18167834224a2072c16712121d8407288ef133e1b9c50f82270692247a35ac61104b503960b386e91212039446b8761115a11a44cb80fb02fe1ad443d48ad91be0a6c32586230c320f141de899b02fe05e443d88ad09c2133c06d86bd06260cd419c8967121e08e408281a502be09a473087508d6b0f141da81190d691d8648d8760921306140724905825a338a475c12b17e9235e0728167030a086a422c3351089093e11b824e913b188c32586b89133206c3d9486b90ce03c242fc05d1169214e41188048e271c4c3bc82ba8eb3) (q (ReplayFast.packedGroup 6 0x32be199878a994301240304bf597ea020a635c1af0662087262fc5551271115e22b89c098870fbc0ac808c97ef032430b80ca97eb115c1b34be78ab2155c2f64b698c2e3a125aec61504b92c861bd81ff0a5216a258dc54f07552bde1ab83d30791234602288d080bf276c396805e855b0fbc57b40d386f60ab44dd40cd81a6004c0664b0182c2024257fc4a10bd925de3438675122e25dc2f64afb82c2274a31dc129085a18ea57bc15901112a9e7238a4894cb0dbc1b683c90a32146c20e849d0bd9298633d85ec94bb10b41b24a5982ea024252ac3350cae1b02528c3670b622912526c5010a711dc628b87dd0ee1292610189ba8c6f1bb434942698c6e09a24edc3f113b52916286857894830d4c02683910e221e541b24a2b933e0d92513c5590aae288e21b84450bd9287e0ce836693df00fc22389ee9437183c3494a13872e269a507c6af09bd282e051811f020d281e72380889003058c40081169407184c22549fb8f1a12343ab49f787fe39524f9c6130a3d27be1cf836c93d7116c1c149e78e221e8a4efc99f06cd276e0248e4093af1f1c3f149d38266256a4e7c4870f45205609988149397127c3fb49c782b61dd24e0c42d06d1263e3e5859292df1234051810a92b702a408949278056020a477c0490111236e1fd838491130124045481b84f619a240cc3fd00aa024240ac0a90195204e32b83350585202e10689ba900705643bb800701112006120895a8c7701cc31d47ff8c4e38c23fec3df131d1fee0fa896e8fef0ffc46d47f5880623ba0e7c61f039d1dde03b87768fdf187444447ed87f239a23eac61d1c5514be30e852e8a631874298452d8c3a14b21b2c35306c9075e03c81d686d30d4c1b4436386a60d8a1b3c35306cd114630f84508f67187c71c462d8c3218b2318c6190c611a9e30d86a68d53186c35446a38c361a8a352c61b0d490df61aa837c821701dc085410980ee04221bdc35506f5041e03b8106811b01d4046424d846e0932128c23704a1022603a808886f30d541bc408380e6020a3cec1330fe91e2e120892687cf0f9c1ef87b28e1b1e2c38647478f161d1a3bfc80b0f391d5640587548e231dfc38847378efe1cda1d5c8150755003640a800c8f7f1f543df47b58faa1ed23a7c7d50e9d06463fb81908fbb1fdc3ee47c790361fea052c81b01491e8640d88188ef3206c3bc474d90361d32387c8030e1d1e6e401879a8eaf204c3ab470b90261c2a3cfc8130f8d175e40085d68f3b1ff42eb47718ffe175a2a9c7ef0aa51dbe3f6855287571e7c1d5476d8f420eaa3abc79d075509a63b882688eab1dbc13447398eda09a20c8c75503211c363ab8190814b1ce4052400d8e1a0032388c71100191c3e387800c8e171c2c00649bb87d601d472449b7807e0dba273c07b09cd06c631281b0915b1bdc456469980fe1a624d9c6251cb9045603f8114822301fc088411780fe045a1c5c35907150e0e1ac8382812301f404846b98c461ae2164c24105911b0631186c08d77188c35d411380fe044a212c35b0849021603d808486db0d5c1b646bf8c461afa056c2450159096611f82588a77189429d453f8c4a14fa29bc6250a6d26be3008e2c8a73189429c438986b20e221c2c3590709142e1ae850a86d70d5c1b5437186ae0dc21b7c35706dd0656121819488c7189c23149ab8df21d82072c6c301c9269e1ab8e328fe7109c25f47c98fe61f224cfc7630e3924e61fd83c8922f125c49c490d87a2245a431c3f910c51fd603e890c8f971f2c3fa499b8d3e16524cbc03f07a20d5c21f839f06d9264e1ff849309c11c863bf8720931f0e4c207498b809a23e24c3c29f0552032249cc4950bd90f9e49c83e707d2382a3bac2690f161dd23a5c8150e95260e413897f84ae18aa4b7c1f712dd1c9640a872492ef0d6c1e4497383ba361a4b7c1df1819242603f890892d7090471a4823934226e436789b0874b00e41d383a5085a12e41b287c58f8a1fcc3c948219042208c3e784f292cf259c621812517ed259e090812d1a5924360b0890c92c7195435e495f954e2a7c3678aa892b7249c26142c584820ccc162495784820b123f2c80b0fc9255620d85ec8ff71fec2eb40d1808204ec05480d08ea71f543a9494d896a1cee3e187a680cf205439d406580ce000403247498e92204c3c647bb90161eea161c2410585252624984c2928b0f244a0c55d0ab617b249ec357007e0e7c1b749398f6637cc1f68dee8f670f8c1f08dfe8e2b1c543d9493580460f22498c0e7019524b635785aa925321bc0be887c924f1944161491f86ba17b248dc4eb096d1cae3bf872a922f10fc25f47c3902a1f0a489c185090524360548698921302a424f81129203189c31184de91f300ac03148f782fe120a477c16b11b71abc27248d78ce619fc2f648d5842a16ba468c447019523261a3834d050d22ee384859f0e051d763e5875c914305ac270463b806a18ea00ec01d00260f6c0424889834e38aa273c3d50109138e27383b909c521de1dd83c309c1216e311833510b51af631186bc90e30abc0e54853847e03041518258858301fc12082c08e5b1cb4409871a909b09c413681728f471e8c1d548498ec61e9a420c40d107b1cac3bf87ae85830ccc160483980fa10e238fc8030e3d20d610a81b50b4920264298820803f1b0c00f42bd8472) (ReplayFast.packedGroup 6 0x391c1f788029e071c94780c7a7081d3bfe2e08ea09d6b0a7405c8eb49dfb06fc5b64bf5806a2fd277dc0df004d3be6299838a9def185c12d497383e625ca77ac67d0c261302779c4cd0f653bc63c487ce811b0f940464eef87ca103a776c849081d3bae01c83649dcf103c01c8ece9c9317dc7244ed987be103a753c3c30772398631286230b49396e0178a838092018a3facc430eef390c3bb437f88c60dfc241456587ee171420b44c78a860f8c3ab4003800635641e98d7b07aa131a26cc157089a13621e7c15709c1000e0018d6b079e30241e685608797026463a41078246123408340038fea15946b780031aee3b941e54003800633242b28d6f085a1fd424384e90fee30241ed8d7b0b7a10443d3876314ba0e54443c09b170d1fde09485631cb612d23fac3e518ea024c2a4416f8b7a35ea003c76314b9000e0018395170e026c2a44003800615946b780070f4e1fd2003c003000e15946b783e11aee0f9463a816f1a1a1c9476680931811001e00180070f4e1fd40a38d6e8feb0ec43fb841307ca31d41f18d7d07c235dc1d887f50b7e35fa3fbc3e31afa0f846bb83e518ea13bc3fa8d7e800f1c94775400380063b9c6bb40038fee3b6400384870f4e1e94001854993a63022001c7251dd6221c3b187c306a60f6c0208d7b000612cc21380fb019602a468680770a920eaa001c4b106ca000c75348878f861c941af83531d9612dc60483db1af6148454188871cc13bae08c81431d963022773cee71dcb0e541c78ee49dd3121c1f083aa9cbf01e472f4ee78aca35bc1e5ced90f4a391c00383cb02ae05ac63a808900a20124772cd631dc7392c5c34ee18b7a104276fc1fd1a9d3b7623383849db701441bd44c783d63022260c4c10762131a76cc00708193b5634f84d69da701441bc46638cc612e2505c48d14153b463e284b8941f0d943e284b4907b20f420848019002044a47cc0491112088447c49d383ba35021e5c3cb0fef35bc2b2c3d907ae30242b0c1f71af50f2e1d885611ab20f4c1e583d51af635ac604840d00e61e9c3d287250f86158c66489d31a1a12340918083096e00142b287568ac700cc09480828ac30ec41a985611a1a274c664863b14ba30243c883cf0f5210346b5456186a601dc24685610f4e10346b583cf079a30246bd8123006a3b3439187270e521d5c3c88e5906ce158c25b4561891a01dc1a9872507563b3460483db1af615262a48d40800f0d4c1d884e909de35dc6bf8561081e1e9c3d287250e961d8c7238a5d1992001c4e987f71a1a35f403b848d1d9a1d5c60485431da1001e0ab816b02ca31d46868089091a00040038365095a041a2b0c4ef1afe13a46bb835307623b546868077091a15845c38e4b012a358c63a80511da6055c044872f0e620eac3cd837906f611342c18a0f1af93b4e3fb85bb1af9158603b83b1075a00c42b08ed30f3231d40b584e1089a116c6b18ed7809a0de276ac4ef1afe13a46bb8353076205944e589d31afa33242d9863b1af60f6c6044ed3809201d401885610e3a1cbc03182290115158624683530e4a1d8c1d58ecd06ce30242b08ed187b635ea767c84906c93b360918ecb806a020a0f5c1eb1a813b260d381c48aff17cc31545778aee0ecc2bf4ec78b3a06d429c4ec58e8e1f5a761c0d9051e03bc39f87411cea229c22885d1049d193e06b80f28c9b193432783c89a3b01141cb8d1c9d830c943524ebf871e103275ec3d9029612fa75dc5f70c613ae6323878e9d6f17ec14a82e50bc53ad62fa80ef10ce18b2759c6cb06360d0a758c59b0d7d3abe18c834290a70c144294ead8c22214a755c0b901dd0b1608682c484370f84205821b09a93aa618c84f78dba0a5c31684f706853a9e1b183530ac61d5a752c5bd0ff93a8e1f2840f1d0e022a750c5550af53a7e1e684169237121c48d4e9989260ffc1e44e97922e19d425e498f931e1ff2360c33b0d8121de1dd887709be0cec35d448b809a121c24547658eb21d9274ac3c30af10546020815101093a4621a844117cd3a3e740840c8203126408b40f7820203dc1434a0f87fe283a503ca070e35256e099816512b5112634084c3078615d221dc5590aae112421d85ec9d1b062c0064e89940e1e92743c7370f5d3a0e3ab87a49d031c843d740a5801a029439c4cd18d5e138a65fccd103c632fa73fc6810979263e3cd87a8928b12341d5490986b225120b7c16f12111db64c7876c9ce70e440188e729cfb143473cc65d0af9255e328895696370fa458d4e739ca6144c4ef4e69893a126c7154e618ac60eaa727c05107d60222498c03106ca24c4030448b89161224018839106f2018406c8e4e9263109c4984d2d8ff234b2727c36506ce0de41bd842b09f2393a3a2c49302a21d1272fc5490755397635785a49bff111c6ff494587f6251272ac20d011932be08b8caf0225392e029835907361fb2720c3f11c813926148862c9c730a0410b4e339c6602f271ac4c3097e183c32685ec9c67001c0304e318cae0cd435d4a5d80722972716c7a10ccd128625184a11c57146428d85ec9c1710fc6ffc39706d936be0d985070329361e1f687569a9b0a8c12c4d4b86c22692696c8170ccd34761e9844706d927de4a089f698bf0d6462f4d1b807a39fa688c059050d33860548cb9807a110c07e80ca996715544fbc07f13ed)))) (q (q (ReplayFast.packedGroup 6 0x116c23d43b5808202121b8c4871b0d0d262d683bb0b4d092e7bd824b1c910d1e1ed8084822302a408842db8d7e216c197830c858f18fc7be8eb285831914334401f8bf2007a12fc4cf01e9095e30b80c51a990806174856d0ccd03962f9829b0c59012e17781a10499007e2b6864505ba199a008c07f003e1b0c0088a3900960b2c163897b059e0b5416d89a312a2223437d80e503a63ab451a882713c6215c12b81d1853a3c52072c07f002228e402582cb058e03944bd40718f0a095c22a404b803e07444d186c300fa012c4bd831500e21e043178789040228f432382bb0d4a160410c8205124508060e889a3009625ec038878504ae004451c801f0d861bb451a829708a9074600f801114721bc451e81d112f60c8407288250ef23ae40be81831eee22fa0e8c07f05ee0b1a072c01f002228e43788a3d0dfa28c436183210c8e0d1c35282010b12248a038c315002228e400f86c306860a5c51a86f9046228c2025c011147201fc32882c90662088c4914011803e1b0c072801113461bd451a85f100e2012c4bf881c80e3039442282dd12f5012e072801f0022268c37a8a350be21bdc518884512f61914361856b0ccd0046072884512f6191400f86c305a60c5400889230096215c14a83430f0218bc71d404b81ca21144bd831505a6012c27b8a348097285c072865d003e0f141da83bd0de611d423b8a3113c612f44e28417095610247024011942e039432e801f078a0ed40088017077a097c3798a310096215c23a846f08ee03fc1b889e3097a0e144e28417095610246ea8ded07222eda025ca1701ca007c12f86f3146221144bd831505a6191411c86c3105e01c414a83430f0a1e043c18787063a18bc3d087d305761e3c71e89e308ce11c44ff89c50c3e0364204828901de03cc27a84f3009600b405184870996074212fc0e5067a197400f83490e11039607289a305d2007c072865d0e06285c4d18a3d0c7e1b0c160825f052a215c23a846f13c627fc71e8ef31cea205a160c2c101ca268c7598a3c8583007c072865d0e06285c51e89a306361e04160878913c63dcc23384cd13fd0b0651e80e513460c6c31f801f0d861e043c187890f423dcc71e84d105960b4c45f82c112f503961e380e512450f1e51e863f003e1b0c03f807d10720cac47983c70dfe28d410c82150be20a6c2c082810c5a20143c486a50d460c9c2648f6e878f0cac100c3c7077a01f441a821881cb28f407282251461039631f865d003e1bfc51a85f1003e1bfc51a86c301ca260c76040e5878e0ed403d807d040a08345ef857d03ee321a00fcf85003e28e40728a3d0d92285a072cf85003e039403e884512f6080421c892314720f141da807f00fa060c0be888d117e285c2618105095e31941018d1684033e1400f8a3913461b841008a308a7b035c14a853d1d5d3e2606c80ee9f0f18bc3af4f859b7601ec0ee8c4e9f0717f412688a70f060d0a7c0c5fd049d3dfe1a18f7d84f6199a7bdc5f704993de614f8e858c223a127bbc10511193dd619c86be9ee71b2c7b8c63f0d4d3dbe0b988be9edb18b433487a1100d149e1f885269ed73a1c62144f78be213da7b4c68509853d9e32386a69ecb0a8474e4f638a1a2fd27b0c2a504b12c8615289e78c163a12466c3eb1641074e30b80c7119907460e881d313cd3d7e346857a8013002404547cd8e6e1f32345c68b0bd93c6e02a80269e0b117c29a82869d07391c78247fd87de3c6a2c8c3c10b5d0ade0268393056e1ff226bc0550f5a135c3e583a90b2127ae1fc89ea8a4f149c045473b8e7612da503ce830815165650380608a4f1cd43e585948033006429383869ebb140429b4f5b87ca012420782b79d02018a085c2b7024a042a7acc20301153d5e41e856289af0ff43d687a50f961e7c26b84d502ae1134048838b03fe14a42cb4f5582d6116c048838b09c607fc294869b0b2d3d4e27483e108213d461f183e11bc53a561d88e949e9f0a4412846a9864e1aa2201c40300aa14cc1c3493587c616cc20842bf80fe128c15f8934879f0fac1e7477187c6103a2a6c5430a9a1dc2590c0511c8e1e5c590808a9e9b00c41ca83649da700d41b249d789f2151c4eb87d4879f1e5c72380511da6022422683ce8adf0f5c1e1856f09893d2e026837a9e9304643f94f479c9a3ada4d9c9b306d51fb61ac83970fd93d161ac87ec9e87124c73fc3d71cfd3aae1478eaa81eb036c3d940ed81ea097c0764f418c7e1a8a799c02b1e65344602b8d109e7f0f541b64f3d8502072a79dc8030e450fd61f983f508c53c0e2d88f029e7338341c78e009e6f0e5402483e50e461c9c723871f011602240318f0b01ae0c8c0d2829911c53cd602183709e6701241f28e8f9d1e0182798c7ff08f13cbe026839100c13cb620c84309e571d9412847ab8f561032420c84101053ca62df841292730d6449c4719837a1c62793c05507fa0e1249ac935022d3c961cb836a9e470e542064f2187c616ec2074ebd89323af278fc3eb1da53c761f2840c9e3705644774f19824e020a78bc3d106d53c562fa862c9e2731d4649851319513c461ec815301092ad630c829d01ae1d52176c2e705da0b6c55a4f0f8092281c0314f0d96620e3c5964ef7818a3bda785c39500620182784c3e501153c1e0a68685098125ce0fb89729e0b1e9420748039c8a) (q (ReplayFast.packedGroup 6 0x10be2178e2e848701f4121824506b23c6a7f8c55507ae3a6258fcb1f03b22c3a41cc4e910713fbe403862c9fdb01247ac4feb8b7a0ada7f4c44714612bb601f836c9083010c2c4427584ee09d4135827915d900ce01988409e2f04fc78b4fe78bfa0b0278bc4991e91141628285388837177c2f5841b0a3e3c5a7b3c6150bd9131e26387a49d231a041eb8f671d2215d2446c49511193f962db8410985b0e4c6eb41fb985a07ec6ac4f8b9e0a35aa776c69b09bd395e7768e568bcb17942914f3f8a9e306265bcf8b187d078e0f18d4103ce353a3f3c62708f91a2e3f38121025a32da2b7c0350e4a1d8c041836706ca04642b746798d1a3cfa21ec6790d1502ae21e80ab01953f8e0a2868d1f71078e0f181f91b093f861b383650adf1434213856e9fbf0f7c75f4cbf997e079c0fc8cbc9ec70f5c2bb8f7b1ec6130a6fac5ff0852152a650c0490f1a1e54723872119412f46029839b00de243c24143f387e637d2471c2990092222404481a511c52f265e88bc109da2f2246fc49311bd3f7679680d90e293f6e3a380ee9237198448d44c5878613127ecc3e31949238e06b832311c51c5638a80ee9ec704647b14fc19fa6097a424c84906cd328665083e50112039c7e04fd78d1a0f5c2be4fd59c8e22223b8c5b70ee11da6346856e869314a41a4425f9a2e3c7c72789bb03561f543b4825e9fa726ec2c38d169beb0e6420b4bbf8f121a9a5dacbb51bea0e445df4bb5871e0e545da4b2b965e0e3c5954fd1894a0f227e7c16510c51ad65d083911b850c1e18686b5060d3f361f787568713014c1c449fb93f62972576caef15da0a1a7e5c1271b8d24164828cf28b2b01242ca4fc9890e12ca7d2c0fb028e110c7d28fb89e0b0e3c6b14d118c42188c383463987f61c2438286390d6234441c28f05070d3f1e23887089f8b109c7e1cecf081d3f060ab81868f5f1c943b187ae912b110444a4fbf96e210b45e34fbd8236020a776c5b307c63bb27ddc1af10e13ee622184c09f6f0ca417b878a832306a40c84fb581f6051c2608187146a03327bbc13909323dda7d5c0fb08863eaa059c0b300c1149630685249de31a9c77884f09f630e3c1ca8bb29f5b3eb40fb8fb09f6705342604fb19f5a3ebe0f781dd1a853d3e1f68f4e8f8b29743e2848d085a047c25a440b9cbe102a7d6c0931f311fc61d587f081230154048427b84f60d0a1e3c7c10e8e0f1a7d5c14701953ea60b58fa89cef1fbc73b83c69eab077c60a45a387fa3d522a6c04d0a99024622d816b09c60e2c2d180909f333e44625454d8062018c76b837b10b603647cc454b8a9615327d4c6af08b6138a7d3c62109013e9674280cc9f470cac10b43e98a860fa41d54fa1865e1afa1a4c1ff06913e7e7408f229f3b12f423387009f3714d41c54f998f661da43f74d8780f2361a263c077098d3e5e02a845b071502ce059870a9f2b17fc717ce2f0faa1f843ec4f938b6a383a263c48d098d38e613e8e3884970b941254f9183be30627c7c5bb1c49164e2a785929f1b13743814f7987fa3de27c5c38f186d3d3e03b8f4e8b2708142c94f859be20e445dc493987b224e233ecf7d0cfa245a7bec4c30982110448b4f7b87620f0c2bd4f798c4a189c02a838a9eef058408a456f87ae15dc2b7857c9b1336246a881e71a891d2652e874914152f4627484ef17a136260fc81e31b113dce6b7842d19913dbe26e847c9ecf0f5c2ba83c309793d7e1f48ed69e9f123c3ab4d87890e153c6c34d29891a121c6944f49848a090408b4f35871e103a76cc38f1db105060a0868d07ae3cd279fc1411e6b12642614aff89462bfa78cc1f31b893be61b288499092104a77bc3b1078615f276dc38d1e893b563d38f52907b20f40414ebb8bb6179c2914eb98c4e03841434ead87ae1a340a6894893370fb44cd4ea98c1a148a71dc367109220ba163c6cb058d29060188a4085b7227416d42018bf20802224c3d70891382e2f88ea8963701e458d424b8522092a025c5f90095042e246810a9bff00e478c4ded8be618c231dc3530c751c3611d870c832308ec0c849c1807227026eac2911ef5353618d8f729a2f0fac76d4ce186423d9a632c5f71e9d2c761fd8ef8947b0a4475d474587b21d1251cc0451bfd272e0b289ca92df047c4b74171880205c419c809082a30f640a841d385fe074a51ac3011ef128c60218f3e942f0f5479a49ff85463bda429c61110a5278e303890e938b077458e497b92f6103a4d1c3d71ebd25fe385871b00c524e624c893892f721241b3495b827a33824a8c4990272130a422c32b043906b6346884481f3014c1cd8d1b06b200f403f80a9004e06b407c49238e1e1cc248fc4eb1da9058e099816302220ca40c342a18c2a147207cc03d015203e4099806f01920a840e348f3807a03e440a47438e86169222bc03508ae158a45fc4ef08211ebe7698f491d951c461f2835300ea08f411d8049072a00c420787110f5d139e02184e6911b125c715485b809a3c2a42bc3df07263d2a422c4990282131241cc4870fed102e3d3840a906b08343fa482f87c213a4206481d86b6247a40bc8cd0e351eae02a87ec8f0f0f8c2d9840e8b5b127c4ad45a7896a0f8472c87aa8b130f4470544cb8f1a1e543c88e470e421ea404580630452103a21cc1bf1eb50f1e52e80ee877b010c21f8f3e8777) (ReplayFast.packedGroup 6 0x2643d287971dae113c2268f4b009a0d541ee8003161a2c44165891b0cbe35fc20d84330f621fe42958eff1af9106e0028d7709d205bc3d4871f0f4e02bc016825d00c2039c05c8ab708fa252c2e086f31dd235f42c58ab887bb05bc3d4871f0f4a1e5c3d387c3000a35dc04c800316262c345888b0f0b6216ec2df8d7d1afe0e646a7841b1ab2010c1ee8d6f090e13a421d8a31071a0e5c6b18355009a3d2c76b844f06fe12dc25a85fb0cbe350403c8ee90aa21f1c2eb87e30f6a14b421981a9016700b4059437f825604941bf8cc8887700146bb8487084e111c25a812b1991106e00185bb1afa16fc6bf83991a9e15542d8816f0f4e1d8c3e180051aee0e54018836706ca10ec28684271ade3dcc2ba848709d2010432e84b7024a0dfe68680fb102905be0028d77013205bc6bf84ed0b7e10420f5ce2b134d05be0b783951ab20e4c6b180051aee07ac60484451af6140c6be83fb06fe35bc2de8f5286ff0e546ac80030726358c1c68005087e16241b5800f070a0e1c22f841b0a02147c31a8ef502fe0dfa281c0051aee16cc7a98d6f087e3c1c76f444583d630240b783931ac60e546ac838d00062c4c58784451afa140c6b7843f0d0212f4446836a8a0700146bb85bb1ea511160028d7716262c3c2e083dd1ade13a422243dd887e0f7474844458b820fec0018a39199200146bb8b13161e158c243883902521ca42138e5906da12dc007865d070a0e1c22f8535119218e20f5c16f072a3564001838d000a35dc5898b0f077a28c44d38d6f088a10dc24384e91ea616c40f58d7b144e38ac337857a83d70e4c6b1838d000a35dc04c855f126a147c6be85010a06100c1fd85a90b4a0e0c63a81ff0d361134024808b0f9a13520b7c0051aee0264417840d081e35bc2768d7f03d630240b7814b0b62000c2bb41eb800a35dc04c840d09da35fc20785b1105e35bc0018549124e04640f58d7b0aef1a042b8cf7b0985152601580051aee026420684ed1afe103c2d8882f1ade1c9c3c8816f08772c4c5878e910a1a0d9c6ac843f07bb146c28c89171cfd001600283cb87ba35ea0f1c3ff0b5e16a435785cc821714045114107812a31d2041cfad0141001600283cb0a9200163438d0d00ee020c39287a70e4e1e4439180991ad61d142a085551afa00146ac83530eae12346b78ee50ee235fc7a1842703c60d92005c50d0aed00163a283c300062c4c587875b000a35bc21d836b0ae212f2002c745078615043438d0d00ee020c3918e450e56026424687a3000a0d54005810b1ac63024083815710c51d6e1c687450aaa35f46b580830e4a1e9c79047459ad61d146ac875b1ac60e5c3ad8d6307f2000c5898b0f0fda237e1ab800f002e29923adc6871a1a020c3948e590e4639140018b13161e1d6c1c68393170e00fc4db89ef132e0db4734851b0a3233246b78427086e17b408f896f091a12e425a82b50cba13bc32d86ad1afd1d6e04187250f4e1c8c04c875b18ea237c207475b81061c943d3809900062c4c587807d08022bdc734840f0b6215e23a2cd6b01061c943d387270e3e1c8c04c8745015e1d6c6b18f8b1e6a237c63a809501262e1c604822f1315237e2d887971c8e26ec68b8fd303fe14a46be83ff0b511f1622188de8eb7000c1ac83f90eb60f2403e807b18ea302401a8083161a2c447258f37170d1d6e1a986871a1a01dc04187250f4e1c9c3c8872b01322c34588848509261e8c6b78e4b170e00c47918f4d072a13bc215842906ce3cdc6bf854b18ea3ea46be47459ad6020c3938791000633243a2835907f21d6c1e484931ee63d34771475b80f601f472580a08e8b00e46b580830e4a1e9c39387910132000c6b18f8b14a23cd2343cd41200a077460445499a82020c3918e470132027c7f68b8683af1d6c0eb40838a92020c0148003010a026c0a18b87005a332233ac09318e9078e01a803918121d14664408380062c4c58790011ad6020c6b7849303c6302403d80930296026c4a48c75170e12fc33a8687084e207474c8d7d13b61cbc3b18f4d09ce3562041d001021630245718082821735ac25380030126026c63a8b87200a3434085814909ce02146ac80411ee60e546648f4d0f8a3284277834b1afd042e802809b170e024c63a80030216332402081430109042e6a78d0d009202640518d411eb2390c0855005893e059409a9003803a044a800c1e318cb027460441e3810604640f18ae31add078e001849309861a340f14421806a0d4c039848d0eae1c8c2104ae3824604a468685ad19910f760ef8d4087331a0c77f409995c63024001809918ea0f946b583f11afa0e641ee84170b861582571c09918ea0f9404e8d6a8733026463a83eb1ac60f941cc8d6a813302646b583dd07be0f841f18d631aee02446be45078b760f8c20841b38366141c29d4ad1849e04bc3a7876694ff1bfc4734a7d816a3192125c6dd04951d961268765038929ee0f981ef1a8d0bb61768a7f14f60b3c53e4a7f85c20b5453f4ac7958e2b4456186d515c52b4636986eb15a12b1e37386e50d9a2b1a76ec4711db93ffe2778f289ffb16ec7208e8708251086091808281bf108406f80ac931f263c42b4ffb80aa0ff41c34ff9828e03ec7fc4245847e091443d4ff98886033274cc5551d313fde3468fb29feb05ac40c4ff3872a3c8478dce8713b5))) (q (ReplayFast.packedGroup 6 0xe5402484330e623c22589c3ef041a1a7c2cb49df8062277c541453580b214d41c34b119e4238bc42b4b0f80922a0c3968e40941f00d4091848d141d24b61ff85c112592c3603a8fcc93a712ac36489d295db02d407788671c912bae14e8ae78be23db2571c2ab11cd206e257881b1d652ae62668d4d1572398a126c5fd05ca09322eac31b0dae03bc35387890e7d173e2e785d508612b3e06c80f29597134c19389091ee22ae63df8828953701740754a99852a1d043c18e3f01d5255e3058f6084b7182c152825a81c7038c77d41c58c02067c79581c485fb0bf44ab4a8b8ffa22742bd4a7f8a860fc43d14765834e1d92539c3951eb501c6038834284eb1a1c13a490d891e281a26ec48512190cee26e833b01c21af42f4846294e30c8c06b828894df1b6c22a4a6586ae0d742914a3986b60d5c1d784c30895289e1ab83af1119131626289a2943f287c0f781dd1a7916561f283950b2912c651384b1095e12ac5374a2795362a7c2568a72896312c45384a1f980a285e0ec8c1493df0ebc1e0857c93af13444b349d38c7e13441938ef0857b0c7c15e488189a20c9c7b8480990f2220c44f888b112e17d44044011911e0044013487f90fe22040134591876e1642404c6cf101126de2fa85fb1515262e3c48ce0901318ac4048ce092ff0f6c2ba44b1953212c454f496792ce372a4a5c05907f63e6a49cc35906ae0e8a49ac7e50a5904b61d783bf097d0486090812d1a5d1a2e345891799c6308c0948dc6898b0ecc262490989a603d246fc5af11be30b46e948f986ae23ae2b9851c8d171a2c4758be3024a2faa475c11d11d51a2e093868a91e712c425789e091bf16bc5d448d18956386a446c57b0a39221e2c38e2e8e7311b41c384628e2706bc047813c878f1c4c39c42178b3e085a1bfc3df00620e440268fdf06fe1e9c3d287a90ec61e5c38f83651dae018c21480d905320f1c228440d87ca1e343c88e470f2e1ea47278f1f099e10323fec6530d7114161fc87ed072e237c02c850513d51fe61a98d868fef10b43fb47f58b863a7a3e6c5f71c921f1e71688068bd706fc5e145098bd6179c2524195804a06542f585e70a123f421dac19f0005053e0a783b48f6b056478747b19c9e3a1c7ef47af8aaa0ffc57b4771893e3f3a3adc3c311991d162318480876b0f6c1da472b833e092a055c1af015519ae33585cf0cd91ca618f8e7a8e4f1bcc10e41078bee073472440cd820e2b9c0668acc8e470d54026839312fd1c6601781bf1ca11b1e5d08687837e000a33cc5130005041e34d8106800b0f5c002467585b23f9a048c3f90121197e2de8f928c33110c7da45d78b7a3e3a2d7cfb11f09168603f89388b170d5458d4577855629fa1ccc3db0731064627e8190828f051c7dc45638c321c62288c51113ad135e1f684d68ac300b47194551878638d22a4c653079114ae051811f0fe9011602280fb088e205212fce470f2e097a28fc0fb0a07010440a444f87ca01247448f2281a7014435783ff0b5616940ff852901a5111601781bf00c510ee0df8e5a886700c438f8791143e2a0a1e5c1bf1fd50dfe1ef83931d1d0d163a18214866f171c74f433187222332183c3f11ca9094e0fb8fae843b167c19c86ba820f087457380cd020d087636686d50d8e2b3a09ec3370439033637386d10199041e36686c51595033636e8aea81570cdc75c40a784da0d1419883068007000c6b589d318c902660ac8a0b1c86393a01ec499027a12fa019c5a1036a1412002c6810985000e0668b870066265c6ac803d1a1a126403f80051aee02640018b13161e026c09c8c09098612fc2138441088610d466480a70e4e1c943c887a71dd63c144848d7d03ee35ec3408d7f09da3f92053c003093204e425f84431992265c6ac809b181237fc6a786790ac100ce01e8d0d019a2e1c20280051aee02640018d6f09d200cc4f78d5906fe302401a88f301f2109c6b18f8b1d9e3afa019c0cd170e00cc04d8c08806733240028d771ade13a404c8003107204a401984271ee60e345768d58807b03345c380051aee000c1bf8c09007a35bc053803f073e27bc1b68cc9084e20e2053c0051aee00f46b7837f1812048c0668b871ab2041c766403d86fe30240668b87000a03fc1e58119023604846648d4f007a3eac2218ff91e0e02ac053825305722f44231847c879703345c389971ab20dfc60480051aee3b2c083c7231006041a1bfc887019b0f2c0b787a70e4a0dfc604802b124e033468681231f7a04846b78cc91fc6353a066c16f0f4e1c941bf8c09124e046401580730f521c7c3d28e470ec600146bb8099000610cc6b78563025a33246a780fb015223446ac8353072a3b4c1b38ee911f2109c286854118ea03342be816105f60442219c16f0f4e1c941bf8c09124e04640018499121a35641ca87ae86ff05bc3d28e470f4e1d8c1bf8d59072a00c41b284270866129c7b98041000a35dc04980fb102a31d43fe8d0c88670dfc6ac8395006205bc3d3876306ca109c3d28e47000a35dc6b78ebd1a1a1ff433a437f86fe35bc1eec14b09cd0dfe0b787a70f8600146bb848709d20dfc21384b50232139a1bfc0051aee13a4243804306be05bc3d387c31462285c1c683970a36358c20d8d4f06fe0f7425a441b8292139a1eec0051aee121c0b787a70f8613a425b85fb0cba) (q (ReplayFast.packedGroup 6 0x59c06b80d911960cec5064167843a26c44ae818302ce225a0bbc7ef0d3639940bb872708ee11c4434846b14520ae44fa8a1112c2133406c80b9051e1dce3db87b28e4f38a40bb89e313a905de71487ef0d9228643f786c90e4e1a6c1df83af002a0edc011877308ee11c442a846b0572278425e89fd09be253c06780b919ee33cc26988f3117a05dc44547738fde1b2439387731ac627823b9c7ef0d9239541b089c28e4f1a6c71f87ee843b1fbc19e821d0d3638fa375c9f506c228ea10ecebd1c521fbc375821d14ce166c525861d0572258411b828b13c6275423889f51cde243c23584770bb62844434872701b224cc755831703561dca4f1c2b9147639541b089f50c12243c737421d8fde1b8c75e89e31a8e1bac10e85db121e3ada4f1cebd13c63932779c9d9147e0d844fc49e38fde1b8c72a835d06b2351c490833b062e27f430f8eb713c60ae448781b11432253c3048a1d046e0a2c4f081ab06c2270c23b885501b23d1a726cebd0fde1b8c49088bd1c9a3ade75b8e2914313ade47882b9076a253a726c3170fde1b8c72a835d06b2278c15c890f036228644a78609143a08dc14589e10c3a06ac1b089c308ee215475b80d71c993bc61ab835911bd3b964608361116d3b8e1ae8359139206c44724edf86c22862769ca3306c227b2767c35706b6185c22540bb8176251c05a884e9c7f351c71f4ec58daa26e436989ac9bff37fc71a4ebf895a28a2375cec514ae1bac5144ebd8dba1fba411cebf10450a861ae835705411b5675e86eb0daa28b2762c6e10dc62882620cec518822882762c6eb0dd2294a75fcebf145a1b445124ebf8dd21b5c5314ebd94b61b5c5104eb994321ba451b451d86ba0d5c28e4e99877e0ebc26140ef918e218452989ed12b2035c14880b901dd3a463678a529d1f0efc3048a389d13005400d818500dd396e1d780151cb539ee44d88970db6222a2cdc35d06b2166a737c90314760ed44b04e69946615b452b4e659cca39a451686c5145139a636786db14cd399652f8a630d922892433c8bd111625e443388549cb7060c042419d86ba0d642ce853e8337066c0ce89529a97352c4ea4d479a8e299c36b8a288dbb1b7472d4e6387820ebc2bd4d478dc61b2c5164b9f973e06fc6a34ded853a37b272dca5f0dd228a236ec6dd0dc6289272ac3571ca3000c725c1d91b21390e4d689b10dca268271fc9b9136a1b244d0459b8b3614da137c26f1cc938ee1ae8359145e06c447a4e358c46192c40e424d85160932456c9b1115a298a719c4ab111538b64568183061d307e1ab835900da0e8a53dca7b183e07b45ff4e2986ba0d5c30385229bcf379c6c8820f192537fe13585e111cd374e6e98a2514521b645104dd39ba6295c3728a5e9ba71b7c36d8a529b77253c36b89649a9701744344c418dce28925dac61704b92cd649f82d912d12a6e6a5899885bb0b3c16e89b491df0b3c16a893e91ab0b54177898c9163189413f82830c4623523f7c359153622c459a88ef0fdd271e59a8c4e91df2ed404d8c41071e30ea3f7cb351b76313a2a6c1bd038600c4265836506ce01441f285bd1d4a1c444c78ea30f4a1ea430e87ef0416391c3cb871f0a9a1fac4e388ee9b77026c54d835706b22f5c1d18687039223926bfc5bb1e692cd60ee8dba964f062c57ec1bf0e452bd62dd8e289537301404e8c4e91630d5c6f4486b81b20a74435862c87a30f4421f8f248feb13c476280ec8fab03fc1d147a393b631323bfc031072a38ea3b3c7f918311096007801308b210941dc83848d2f188423c469183e63742336c3f70fe9199659a8afd15ea18ec59346018f5e0f4c1b745cf86a61e8a130c4f90fca1dfc13087d484cf192c30286ed0d21099626687891cea3dc41328ef28403201c3d088990d8616c42b387090cda199414f82cb0b9e02bc12a40e5833a15b42fc80e5101a201c3ee87a10a2e174c10042518ca21a5a0e2c5f109ee18b413288b0833f0a3c300819f04a207143b382671d262a6a6bec0d706320a226bdc2991bd9059e14780b50bfa0bc40b348878356221a6bbc6fb15c5043608682c89adf185c2414d6b897639ba17ec10d06660bf22bbc6070aed1d3e3a7877c9a83035c1478d409ac718245714d598c8a2baa097c74f025e046c0984d4f853a18c23a9c1050ea53506538873f01e51d960cf805d0ec934361478f8090cf041443340bb817602dc41f4a718c3a29c2670c6090aed29c60d58a7095d71b6c2578aea90cf035c3a94631916218c2077ca3d10ce03ba664c03b1f852b4605a85fd05e22b4229dc5a5036a16aa1b6c3d306d906ce0d9853b06ba009a650c72d150531d61018db69317262c3e7425384a63e621fac46307ea1392632c6271f4d30b67b58f5298132b6c56e86dd1581046e08d81dd1a3130160f780028707189c312838297d702ec12746758db612ac33a44c58d1a13123d7ce690f5d041e148810697c719bc33d881c97a319dc344881c94a30e542658a511eb52e1e3088258963706fc0178b0e8f1f054c3b4473987b2021206ec0dd0e711d4e18f878f02be1d4c3be478b8f16204c3814597862e13da1c4c69f1336165c1d4852909aa11341c4475b89d2121c50345a789d2121c2d343cf87fe1e343ad83ce899701241f28031072a132a439c6450579023e0478872879f0e3c1e7878c8867) (ReplayFast.packedGroup 6 0x21dc23c42e393860d6c1ac84f109923cc2061c483132a270c4e886e90fde1bbc4ea835d06b6030c17282d3128625b430b8e8a8187270c4e889950dd21fbc37789d51c16165c459808f122901c64ca89c313b21b5c18d87ef064a2744381829700e2270c4ec832513a20a5c36b8b1f077e0d6c1db8359064e030c4de8f15100a39d4171885312860b344b682fd09ca22cc3ff8909137d0b8e01280150036008c173887e81870b2c01280150036008c061825710fe0b8c4a1432786ba009400a835b0036008c241860f18ca17b4328896d059a0b444a184bb10fd0c9636b87ef0df2275417486d70fde1be44ea832510561c5c41287a10c7e38f44de8eb3052a11d442543259a9a1d9426484cd116603844df42318156265411889cc815702ac1928185163e38d4307860509050c9605589c313b20c9437e87ef0d9e1c9c4e8432593b22734192822512290c964e6832701560c944e1432786ba0d642c085850a7e2722192c6d30fde1bec4e88185109605f414e84551166201426887890d5102ae4ea848b01561bd44e885f10d860c940c2884b1076201431783bf004a005400d802302fa060c459887f02261d7c4b5896c864b27541a5848a854f061424040ab93aa122c36183bf076e276405588e511a2137c4df8325130627442f8862b100a1e2419382a6930727244ec89c3099a0f041db86ff139a16942c28e20864b23444ea848b130627644e189bf099a275431f848b0d862744380829b033a29bc48a8805064a2efa468c9d513b218fc24586c3138623444e4898313a21c0414d819d14de245440283250f121a9c3b284c901c222ca4c1c6ff1a8d23464ec89d50916270c1e083bf075e0edc29489830dfe119c4e68f9d0b4a26f42c288d0930727544ec848b0d86270c4e885f10c5620143c48765054f05f445940ab93aa276431f848b0d86270c0dc82a71d82273458f86ff1dc627442f889831d7a20143c489e30eca245405588b29d7b20ec75e498393a217c424586c3137e13344c1863f09161b0c4f183271e82245445985810e253b064ea848b07820ebc1db85b1082e1c042cf856b0b4a15d432f4ebd830a212a193c32709a63dc275bc9f11d6327441b08a369d57212c1b088589d231834308895291f30d7447c4e43847e18442f647e78c421f9a31bc64b0c0a18da4c8c4cd14110b3e16789908977031c25d4c419882390a36acec50daa26824b2c965018e27e2737c97912ea13344c84e69933a13344dc48a39146241a732c0150046220c065868a930f0054011898690f70d5c00a835b004621ec22546cd9cca1b4c3668a249ccb3a445104e4d8c0a38d2061c0c30c1e12ea71fc60f1c6912ee1ab835b0976112a3d9ce750f6535de36686e51459351e1ae8359166a14da475c60d11d5306e60581e11835228e6a384d111450a0e141827717c5197e2eb865f1c19351e26484cd01c223b2686c4c9099a03845024c7f8992134426688cf01c228425f5c56700220b7c4be47cd8abe1f3259ac3c1002a008400d83b700460d6429d81b30b49004601280150036008c00885671125289e1e0835d0ad218545134ab586ba0d6c11f8f6690cf219c59a4747841a081463f45d181b21cfc3a38e75102211442e8883a93df09c479e40e186b60d64070846282cb0efc1db816509c904f642e886d10aa04f4432483b853a18b2419c29d052a26c22fec5fd0be225723e7c48b0d8626844cc84ab04ca1f3c278413d8be2122c36189830c7e122c36187651066278c41d813d0156160442884cd0d45278e2c78ec0921f26c44c488818c8a0c5416982ba827b06bc09e4877843a0d6c1ac80e11f1a118a10ec21d091626d20bbc48b02ee299a2b5c3c1075e0d741ab8607111915a6734856b0ad228ea439c4cf1429219e17282d312750ce61e18876842f0ce410b46c980623cba132c6c904c91ede0a68f688c07180c5f545e3851e178a3b5c29d1f111d9636488808ebf0b7c43947278c0a35da29ac3fb0a69122e32e82f2874f0e9c24546399a2218e22b1c1c30ac5168e02a85a281a70fac069467d876219f2288c5430a2115461d9855087d30d541f4459f86ba0d640d8419b833623d40d088d886773b7c4f042f3843a0efc1d7816705e62684393833b09860ae42cf433b82ce0ae410e816705e62684393893f0676167a393ce29134a395423a899906c211dc4ca459f927e005401188470b3e266406784ab017233ca2cfce29134a0d5c1ad860908e2112c4878995015e23840cfc05d033d0cee10e82f302ce1fbc4d086df135a38a44d285f902ee26e42cd89a9077e0ebc25e814d027211d4304847112d6211c487899512d20a3c47082d90ec90bfe05c8ec285eb0d5c1ad860908950bce0b38e2913de396c12941678fde059c36d821d13421fbc0b386db077e008c17881191cca374c197817d030a22f4089885505e605ec4bc82390c8a0c7c43988670ef6132455a8fa11d62167c50e81ab12410bc60c1888a83030ca414f82f5069d059e0bb821d1362298c1978167053e0d3c72d82ff112e0efc1d78a25098612bc50f416792ba08744d8816705e20cea0b3c21d136225740b3818110ca343405a833b8306225a0c0c21d030a26c20bdc32f0ed5059e10e89b102ee298c19783bf00461d7c317816710ca05ec0c088cb0226225c439876b1311059e0bb8a6306b2))))) (q (q (q (ReplayFast.packedGroup 6 0x38fc7698a9b0de21fbc372833a825f01c41ac8b2a8097012c118810d803e01c41d783b706b2105c595404b8096007c6e987ef0e12091c00a8023011f06140c180c9011e120a061c34b0e11023e1df82628097007c038808f09161b0c061804b12b217f44a7895d081218ac40787d309161b0c086818310e9043625784f48097007c02540c3803e023c384848a818317c414b87c70c59023e00f8961009718541e083af06ba0d5c446401f8c460f041d783b7163e007c19786f7030a1fbc245804b046221a452f808f12c20a7c0c08ab5069e263431e817d03060b2c15f8a29119e226c06b8105057a1d4c3be84eb025d023e37b818509162c7c118886906ba0d6c2fb8a3d100e229c0478e8b0c2627d440982cb0bc5023e12386f70916235471682b11205012e00f86f70916061403883c1075e012c2be886914be28ec6f68361100e27d4453808f12c2068453e80b98306226a047c3af002a074c04282528097007c0c28b1f00e238d471f85ef0c223adc7db825900960d847558e91147a0a7405c82d50399012e4a389e503420b54146401f8096007c174804b00e22c7c00f82e30fde1bbc06085fd0186023c14b82571116253c08688f304963fbc1df88a70f42093412786670a2602bc50c82638c2628e2125c8f3163e188c1ae835b0c7a17b43098a190342092a086ce49100e229c0864257803e01c402580c10186023c14b83bf075e2c7c17187ef0dde130c2fe85b106a20d6422a8805100e203c3f087a10fa6095c4168875095e13dc2cb84f50cd2098c485838f080e174c3208643117614bc3b68dfa84af01c458f801f05c6012c06080c3011e0a5c22a8807114e0efc3f786ef0bfa093412780af04ae12bc25588831472184c4d7888e84af115440387a10649023e58f82e3144a225c4ae84af0516095c757834311960c5c047892e84af1e143c182d7021b1e84192824c8187012c06085fd00e22c7c00f82e30c460d741ad88f701862574145825713123a2c3098a37021a0d0c3c282d7135d043619a8657003e0c6408688ca84af0a2c18a864504ae28dc13d86670a263e0a13dc28b04f5095e58f835d06ae0d6c12b40c3809603042fe8071163e007c17182970c5a23dc58f862306ba0d5c1ad80c304af184c75d85ec8187204438b88070f4220343ee801f052e012c06085fd00e22c7c17187ef0dde030c4a9856d0cce174c28b819b0446242c45d87131d5e22a2061c807114e093406187ef0dde0f041d7857d0336088c4928fad0659030e40388a7135d03060258071163e007c17180c10186095c19d82dd13e20a5c2f8862d100a201c408862f0f421c5c14882590cae0b0216ec0711d6217d414b862d100a201c408862f0f421c5c1488e3d04b218f4160c2f9058a3abc77242918c8a22040ef866684b325c41b0897c84af188c1ae835b0c2e031c74585ed1d9e18f42538257052e2b9a12bc0c71d9e129c4c48a37062a17e4334881f0e2e09644ff8864818703040258071163e007c17187ef0dde0efc1d784c304ae289444b80c313123ac451b84af062a27c42fc82c1018a207c432871704b320cc1a1425780e22c7c00f82e30fde1bbc060804b052e17c431688110e2e09646b78b1f0c460d741ad8e8b0bda18f412b4259852e0efc1d784c300e2031475782e681bb220c1b0888e8183012c0388b1f003e0b8c3f786ef0c460efc1d7859b156a18f435686570182130c12b80dc818b0314767425784b2095c4bc42598be20a5c22a88070f4219a4257887904af0c5427b40dd944a225c4c484af062a0374432883306861e043c1862f0f42243c0ef866a81bb291c1ad801b076e0d6406e8a0d06ea37dc0bc84cf119503060388b1f003e0b8c3f78623156a1aac32b86ad0c7a012c12b825901823d94116c22d11fd09664c48315144a0d6c1ac886510660d0c3c187a11c7a27c40638f65090223fc23182271c7224ba12bc623156a18f40388b1f05c60a5c2f8862d100e1e84333855f0541012e0388b1f003e0b8c3f786ef14be0a5c22a88071022229c38b825704b2012c148898c80970a5c3f786ef0c460d741ad86571d162ad42f7861312c227d430185e30096226a12cc6ef05960b744c683350f15095e0388b1f05c61fbc3778a5f052e11544088717100e229c311835d06b60d6451d836113ea26bc4b086171d1617b44c686ad05220b2c16882571136031c12c82710e890a4618a8342809705fc434401f963e01c400f89b51c7e08c454d401f934201c44d886db05fa26942bf8807114e1e84025801f12d1012e4d2836113320d741ad8e8b0c2e24fc148804a85fb268436d85f10cba188c1ae835b0c56201c45387a105fa195c7458335156a184c49f899909560c9c16582c2864f3754192c1f10cd50bf64da85f1043a1b0c4b482fd05ba191471e82c11332129c2578ecf018e21f217ec9690c8a24fc43387cd127e25a41ae83570cea39ac4cc42e785ce3b92171c6dd1c6a38fc3068eb906c2278437489f08463183471a40c38c460d741ad86571d162ad430b8eb681572c7c171407184622c7c055807101860b8e3798e4d0439030e055823100e226544e189d10dd20a5c3f786ef13aa030c1718a6f10221c5c17e88b31d5e0b2c172825712850bf6055823100e205e406142e393a227544ca829713861ba44de84ab1e2a203c3e982e285cf) (q (ReplayFast.packedGroup 6 0x24e403581871f5a2c7c1df835d06b60edc011824d03ce235c13f890102e6045c17d887b0fcd09361df8023019208c411b8251022e1be437e812f002a061c12680e108ca1324065868b1011093611886f908fa0efc09783b709be08c437e8187019208dc128887b077e008c08b8fad109a2da211bc6f9163e0d5c1ac86830cf62f8c1d1862704e63a14035887b08f908c609783c1077e0edc11b82310cde1a0c12680fd02fa139458f8be30c4e189473081cd12ce2cec44f88930b0a2242126cb1f035d08de1df80231e92045c089865102fa06bc07e4231825e08c4064808300d6016c361812f071a0d741ab835b166a197c11b860f08e2112c2328e6b14a602bc5048a330be621ac430423786ba0d5c00a835b00461f9c065868b0cca235a118c893166a197a0fcc24f1f0e0af20e3c60d14c906be310860510390686477896905c224ea0bfc35d06ae14920bcca1f085a32fc5f2412f8c46192c0e980c9183e2c7c1188246820f18143768dfe819301c41ac85af025e01a400a801b013603fc03782af00d21814310881d00e20d644738cb70ce62f8c083408f8676023c54d40bb80d202ec06480dd9642051412d40c9817605e410e81a101360d640388cb700d2188431a835d06b62cac2f6863d002a006c0bf806f055e167c0ba805b0d8638a47c581c7035e03740648319062e2292064c0c9052a07e446788c1115217e433c82e51efd032642c8869107e032433c851505163dfa0fcc1f90a7907f66be873e81bb211c49f8911135222bc11b8d40819321a4172883e817701a405d825b02f208740d0806901761a3c310860b06ba0d6c11f85ed07820efc06e865b0666005400d80ff00de025401180cb08ce032412641079e7207f4083424d8c42182c1ae835b047e17b415283c1075e0edc59081c7057e0a040b940dd82f20874038835900d202ec1e083af0de615ac2ba8a271e7103261df83b70d5a137a05dc1a101fe05e410e81a100b61b0c0348071002a008c0648e9905ea11ec0c380e1099238a406e86eb00960cec05d88f30fe905e6034807106ae00540118359030a060c0bc86ff0696093406488df030601a474783bf004605f408983af098601c404d856b0d160372126c34b00d20aac4f34179877e008c0c1817d02260614034848b02ee233c15c8a2911360efc1d784c300d20d7400a835b004603244b08e8f02f227d474587db131905e603480710c0a181c37540c5818a26d4177893e818b0ba41708960811f1b5c779406986ba0d5c062825911d604f4062801f076e01a419b82a1002a008c047870280d301a4038801500360d6474d85ae80d3096409e80c500e20d5c1ac81790b8e3c340348ebb156901a60388259018a0d6409e81790b8e3c342d78069163e007c13c8483075e0d741ab835b0c260934225427986b216bc03480150046033c131c61314c905e61ab80c506ba04f400f8e6b02f1096609e801f0e020d5c1ae8ea90189092e4748999044e24620f3c35d06b609e414288d6827b007c3f781b9018a007c0bb810d8c1a23e2062c0c5013e007c08687ef104605dc0f3807106b2092c09e82a6821b2c7c0f38071021a007c1d7835d06b2092c44a8671049b1c0c0c18f7c84972cb41c88aee83cf0314038810d003e0d741ad835904b20e441318b1f15de079c2e38bd304961c0c46b824c8497171c5e983590696027435a81fd1695079e5778b1f06ba0d6c1ac87ef02ee208c30785ed049619dc35a8e5b172e079c5a54263818a0ebc1db841684b30314086801f075e0edc20b82590b8e1fbc0bb88230c1e060c51a887a84b30d64700825783e2000a126c1f50d69092e3f781771046183c34a8303060221ea123c19b000506e63668a631aee296a09ec3bf06ba0d6c1db8359163e10f40be84e508c609c413e834e81fb310438387ee818b0434062860f00e2007c1ae835706b6006c1ac85af1656016c78685ed0c7a194409e897d147e28dc1908247089602bc68d80fd0372216471d824b0d9e2862125c29d08aa201440787891d261a944f180f10b02249406b87131181091e3388a190d9e1fba09ec071018a0d64786813d020e07b47c5413d86b22cac5e88246818b04f400f810d00e203141e083af06b215f4123c6791e71041e6e2838f1b8503160bb86c3147e28dc51d85f10c5618fc40387a10cd2129c08389531d9e03140638859111e2bac50c410786b216bc0838457013632da0e6c1cd145a21cc46941cd839a22f426688b8839b134426989fc827b007c0bb8071077e0ebc1ad83b706b21c04381817d030a060c27284c30902118c06a813d145221a452f8a3b14ce31fc14e85f30c620e541c88dee827b0efc1db801f02fa13940c1802302260cf416581a11d12026c09e88ad144a232c4eb8896827b0d3458f835d06b2016c04a8e89036217c41ac835b077e0edc00f817d09ca0614240846301aa353c09e417992261c0a086c01f06b60d6479883bf076e13940bc848280973aac427401f8096007c08683c1075e15d41db841700e20d642b48f3883433bc4038410d83420cf4025801f0c4601c41d7835d06b60edc20b8c410fde07340868e3f11ae3b4c19d84091b8a0b344098258839b188c32581d3009601c41ac895306c2251c5958e3e834306840e641d386ba0d6c72141cd80963adc58f8e3e8343012c00f8071021a) (ReplayFast.packedGroup 6 0x25f45f58d58820f11c404740b9811e007c05c8a5f020e11c4086c01f075e0edc20b80ba820f338404740b9803e023c31480690172105460f8473120621a414d8263147635ec4078e9308e621a41ab83590746119402d8acf142102e63148069011e007c1df83af1ba611cc434829d08aa02e40c184c28173007c047862900d211cc43484651422203c74980b912c203f676780af0ed502e600f862900d2023c2328a1108e621a406c8dd301720a7457640f190c2159c42c40e188fa3dbc07040ef81de27d475f889a81df23cc7198882819316d470d408f803e0efc1d78015004606140c184bd0196023c1a5848b13ea21a444d8a29016e12b4679408f83060efc011817d022600540c280cb003e0ebc25e80c9011e0cf4078806901fa1a2c7328e7b05e224a444d8831112e26dc25587ef01ae074437b80ef11260804150888e81e3060c1df802302fa044c4b58015030a032c37a895705e603c2064c08f003e032207ec35706b202740b240f1877e008c08983af097a27d444d898d1452233c3ed89608193060c1df802302fa044c00a818501960ebc25e83c10af615f437b817b0aee1fbc0b38e7b13ea21a44c68a29119e02dc0aa408f803e05dc1d783b7011e01a405d86ff082d023e1ab835901921f54064801f077e0ebc25e8357002a008c1ac81830196023c1d140ef912e20c44418eb510e9023e0bb833d077e008c04d834b030605f4089868b1cca0bc404789288193007c1df83af097a05dc1df8015004602740c2834b030605f406581130d163994437888b011f227c4e9889a803f03240478069082a007c308823f1c6a28d407e401f8192023c034801f074205fc0e48246811f1c9c083810d0fde1b5408687ef01de079c31080c906ba00541ad801b163e10544d58e29087a01c4047847508ce0bd403780af01e226e451f886d120e067c15c8dba81e30efc1db84df0c3604b44bc89a113fa215447882390642017414a80d901e21cfc14481a5034e24840ce8a1c825b1b5c47088471cd201745e5408f811e01c2086c0ef03ce1884064835d06b61be446b827704d60ebc1db84170d8610141df846b0742351c59a81cb09be04b413a88fb120e228c09e40ef83ce181400f80c9080a0ebc1db826701de1b0c37c84170a3a11c42358477021a04bc16789b8825f2cd46a3861b025e05e44bc89e1143227f450e83210c8e10642ff858504c2209c3524179877e0edc26f813d039a39bc2668e6905a205d4442413d9c4216144c0898b09e504be30d8a21130a28cc4f688611412290c11c86470bfe13e406c84cd0f7104361df83b709be2cd46e68dcb021a16d46e7412d9442268411988f0821b28844c88a5a81df007c3f7826703ce032436a89ab1c52043404e897301dd043600f8695002a008c7d5895681df066c0d08bfc8043343450e401f821a041c09687ef021a192c31181d301920f041df83af06ba00841db8023003e1054620832f163e38fc4bb8bd1013a060c0c2817d069e261c08980ef0d16222c3728896825b0434325862303a60d741ad86f10cf61a0c5f18e8b03422c8a086c0c9075e0edc08685c70cde105c141812d0c421bec0f381af03a60e84238846b08ee21c413a88f111ba23b447088d911d220dc45182cd05fd04b6064810d0b8e03f41d783b7082e0e343408357002a04b45f1809d03060914332412d81fa0edc1df862712022ce40be81cc821b03243f7810d027a10540dc410d8fde03241db812d1d3e15cc4d5810c825b10540bc40c9825e071c06487ef10461b544d58e29021b0ae412340c9838e043468880c9163e2f8a064c12f038e043407e81e7019224e4036812d02fe2c840d0819b1a6a06840d941e7848219440d741b383be3732096c1c7021a34441ae835b163e235a086c12d01920e341df835d06a20d6c1db85b1163e307c08681b3060a1a0c34288d70336240458a8b0916162c1c581848707c213a420541b381920d5c1ac83a3025a04bc1df83b7036605d427241b3819204b408c81e71f5a04bc00a835b0042006c011835904620934231827d050206cc2e482150b210936096812f046f05d40e64231819204b408c81e70df2372c064806b021a071c096835b06b208c423e846304e2032460f8e85048d08c630784bb1ad619440d041e7983e2c7c1c683bf06ae0edc1ac868117c615cc1d18273120201ac74287e70336109c5848b0b0b4e2c1a0e3c183025905e639386d482e7153415b412d86ae0d64064812d02cb026c1d1412d81920594096847102ca05cc064812f077e0ebc58f81790fde1edc064812f00da04b430780231972079c13981c7170e091a0bcc1791045079e1e083af06ba00841db8977103a19c43f788c3037105e636181b9163e230c1e083af06ba00841db89770d1a09cc13f834e82e724e40644165825e03240b287ef02e6061423b882282e703241ab835907460324097816502f205cc0c387ef00da1c9c0dc88f9146a091a0b9c7ef077e0d5c1db802306b205f44118b1f11ce06bc23583a304e209b432884df012a045c0b94179825e05943f783bf076e1814411817d09ca04bc3f786050372208c307835b06b211f4231827104fa0d3c34485cc82cb04bc0648015004608c437e86f9183e24e4035818703ce183c30686110cfe2fdc0cd847d01c205940bc8e6483cf08c437e80c9046e))) (q (ReplayFast.packedGroup 6 0x1744fc89e511d227d44cc88830bf20a4c072405d8022012c03580970046039c00a80cb003e087403480ef163e188402e80bb0c6a207431e83bf01560edc23584df075e12f436180e10bf603544ce8a15110a0a54072c2eb10350386533889b18fe02dc67840d5812e01ac58f80690c42007c008821d00ba02ec1ab83590c6a207431e83a300b611ac02580ab0d8603544dc8e690f9d035614a8acf0e7e1d0413287a1113e0bac71e4097803e004410e806900d603bc1ab835900ba02ec1d1805b08d6012c36189a113c228a44fe888b0bf6106417580b70862226454c406b803e004403480ab043a017405d846b0d8605d403580d5145a28a44fe8acb117901ae00f801106ba01a4055817500d6025c76380210495035600f8011043a0d741ac80690156012c02e835701760e8c2358b1f0c4218d440e817500d6025c29b85811d8e073431e805b00421b0c06a86a31372241c113893681ab209c414831d0fa603b421684f0812f23145258a4f13d2274c50e406b803e004403483bf01560edc02e80bb08d6137c1d784bd012e01ac11b8e12812f007c00880690156087402e80bb08d61b0c51689e1145227f45658175117901ae008801f00d6266425589b480d72c7c0348621003e004410e805d017618d440e863d08d6012c055829500d612ac2168a67142231fc06c85d480d7012c14a8b1f00d2188400f8011043a017405d8635103a18f41df80ab076e11ac26f838d0b6227e44fa89dd01b2133455c85d51c0e0ddc773405d803e004410e83bf075e12f4010804b01ce009400a801b06b210542e3807100de1bac19d808f09562794474805d0cf22f4a010c04b01ce007c008806901560efc1d78359004212f403580710176023c077847b077e0d6c1ac809f02ea27bc1fa408f9bf2027c1c88bc280d7105460f4021803e004410e806901560edc233847101760cdc038835d06b206c4012802114ce28fc5278a1506ea15b47004021803e01a423880bb080a2c7c3108609103a18f4233835d06b206c4008821d0d8600844d48a1d140a0c6c26688210d4d008600f8011043a01a41df80ab076e119c26f83c1163e1884304881d0cb60ebc23880bb0aca01c41ac806b039a1c4c0108e030b1e247426689208043004403480ab07220dd448e809f004101ae1ac8e211bfa163c1c883751796247404b8c6a8097007c008821d00d202ac1df835d076e0d6403584150b8a01c429b804b08ea2154436885d08ce137c047885080430efc1db84df06ba0d6429b8bd51796163c01081cc80970d741ac801f0022087403585c50a6e10540388069015600941df83b71de6012c19d846f09be02e41b089dd011e27a205cc359140228bc047c375099a37f2035c01f002201a405583bf075e0edc05d847708d611c4434885510da137c42884bd109e12ac2668e1280d32c7c012801f00220874361835d06ae0d6c1ac8069082a307c1d1805b00d61c0c311859b01aa0384072884f10ca211c42c883710ba0a5c047872b101a20fc3ac86171d923a2c40e8513108618f405c40e580d2105460f835706b20e8c02d806b0022007c10e87030b360354070883301ca26c44cc808f08ca203c079899c81cb01a420a8c1f0022007c10e87030b36004441980d506ae0d6403483a300b6009400f80e510ee119445b89e513e2035c2f9863081cb0044419806906ae0d641d1805b00d60354070801f043a1c0c072822c81e73a4c56740e5803e004410e86c3011e071440782cb05a60bac7498acf0c9e25d444288b90cae0b12070c069004a004400f89b513ea240c52f88691476119414985f31422036431840d58022007c10e870300d20d5c1ac83a300d6016c012842708fa038407289b51206297c4348a3b1af60a4c06a880e81cb01a41ab8359074601ac008801f043a1c0c21380e108fa0efc1d784bd00b61b0c072883301aa203c0e889b111fe28944658a470956193c30e81a7166607f206ac7d31d26007c008821d0d860d6c1ac80f301da035406b842d08c622f426484f081cb01a41ab8359074601ac008801f043a00943618865108e2164072883681fb00c47e140c193da08cc4cc40b985a60302012c01f0022087471487091c5201a41c6835d06ae148c30a86130a42143400f8011043a005401183590b6210542e083a3018a01ac067802507ce02e41848a550e0502e66e280b919c50096012801b1c5201a420a8c1f06b2007c008821d06ae14842e08f5d06ba148c30983a300d611f422e85d90bc2185415987030d660a1c0db8095043102e601c897a811f007c008821d0d8617c441d862d052e211a008c1830172122c00886ff0dee023c034841508e60d5c1ac83a308ca0efc00f83af09860efc1db84df00b61b0c011817d0696026c0e6811312ce221444b8831053a174456740118306023c00f835d06ae00447318e6a80230efc00f83af0986023c086847308ca02e424581070e020f042ba80110696122c3618dcd025a221444b88310be220ec4078e93022e25ac43c82d901fa21d208bc3bf0046204c08b412d877e008c096817d022504b66e682df077e0edc4b5897512f205f425784e11156133c70a4011811e04342398465003e02e424581070e020efc01180f1002205f41a5811312d604b42b38a211412261446380d90c8a0b7c2678752825b004450c8a33146e) (q (ReplayFast.packedGroup 6 0xd5403a8231006208dc2e485d715023b647ad898f0e2225ec7e184a9034e187421484ad140e14440728226846f000c2c0807501da08ce7ef81ab8062132c0d5423197a608b60ef8b96845701040a18346844f00c403a87a70f4a03b43b18e470f2e031c7a683671376345c2158886843b15541ff80d3119a357c38d80208423356c0ec8d9284032d6c0108c7683fb07c45a841e99f5a2d4a065c3df081e1e943cb8ed7131e1ea438f87a70ec600c442d82b701b2070c065417383be05ca0e3c3ff038d035624e81648153024c1c98143015e079c06a8355072604bc3c387a90e3e1e9c3b1804d008206f46378931015231820f3c39307be1e1c3d287971dae1ea438f87a70ec616cc0f38c9100620d941b3885b056e17fc79680d903861c520f3c3931e361e1a0e9cb1b03b231f2067c031131e0adc0df80ce83a3077c6d441739b1a05cc5c941cd949234620e5ca4919b5071e24e855d02c9033e018839307be0adc0d380ce838b3eb465440c58062031415b41bd805e0f2a0dcc1d9190906860d08444836f1a34788815300523f820d9c3d90d1a054c4a441b1853e095206ec0dd0e3506be1ff8ea7120106ae7a683670042097c38d4173806216f40b941a59f5a07c464e41a39ae603cc63841a19d023ca20cfc003033b07b46e340d18a0603441518e848337076460c40ef8a8203ba0bfc1d916c105ee03b894481c7152c1d540d58a8616cc028807507be0d543c3812f1d461d6c3d387a504220fa472387970912393c06a8378802300440714179802232ca0bbc0111fe105d6008864c82cf00444fb416580220f22013c011004d057e3d28f5282ab23343c6413d9da20d8a08bc5bb022d04ce3bb82ac825f131c3c340f387ca03ca096cf7d0cfa19c444a84be822f08347514111885a0d4c3e18763075612e44e085411cf90436095842d0969041e1ef81059d062922069c5550b82034a025c159009503ce4058e871afd03c624384e9096d03be32e897e81db00bc02683550f4a01bc070c7a501c21e5c30e8856816700bc3d387a50f521d8c38f836706ca018c0cb80b281cb01d41ef83550f4e1e943d487631c8e1e5c38f89bb10ae0e9c2c6875681c301d4017804d07be0e4c1aa87a70f4a1ea472387970e3e26ec72788571dae018c0d5832301b607043aa87750ea21fac29684fb07563ba4246815e81bb013472387971e120d2442b40d581b6057c3a887bb08a1033e4bd8f951f85032e73b897a819306f458840c780620f7c1c98ed9056e25ec7e1898f0f4a1ea42ff842d09f21e5c38f85171dae1b243ef80d905323f6a062c3df07263b644bd8fc3131e1e943d485ff09f2069c3cb871f0a2e38bc7af86c90fb203643d940c187c21ed205dce81105d02e62ef84a4815719bc5304097890601a4240408f82660442038c54f040a1fc44cd406f847608f4385406d841e0232035c6811ec501a6309895480bb09bc4224025820a04c43a782bc804700444b185490d7900861c98718803f076c6c7401b9b8207a46c840158c4e1a5a008ce5500360054008806d0219004600d810d002a006c00f8011043a0f041db859f0e1211c4235805d1f76008c01285a909560082012c01b003e00444da8a57045624ca011c01b002227b44cc822b12310086010801f0022087400d870908e20efc1d784bd1c35008600a801b003e004410e87091f76167c49c847108d601741ae870506b618d4745840508ee0efc1d784bd004a1b0c034806f095601ac0788023052a21c406484f50346282401089850fae187c06c82390ee901be4f689e90b0e2462034c01b003e01a452b406b803e004410e801b0e1211c41df83af097a0f0401285751c3101a65258587126501761ae8011003e006c10e870506b61c2431a8e8b004a1b0c50c8a21134228a450e89e113fa25e42fc85670c3a13e420c82390c8a0b4c696404b89d21ec2011c01b004a00444d68567134900861ae835b06360c5452d8e8b1309005600a801f002208741df83af003600840388fc7097a0f04012857511f6240c47888f511d2159c0254015802a0084038801b003e004410e83bf075e3f1c25e83c1004a15d402e80230036004421680c080bb0ebc1e08025003e006c2ba856919f5008e2b48e18802b004400f801b043a1c24010807108ee3f1c00f8011043a006c01180150196033c06e8708809712ac70c402180360e34086401b803e004410e83af06ba005400d835900d2012c073802100ba11c42338071017615940378537011e01ac4fe88f110be2872047c015003601bc1ac89031a96284445a8a4a80d701ac047801f07820efc008806901562c7c310805d0c12207432d80210096039c10e83af06ba005400d835908e2119c03880bb0aca01bc29b80b9018a025c17c8956818b0d644838a1510be293a05cc05d00d201ac0478427004200440558025018e025c4838a3f076a259204bc021004a0d741ac801f00220874034805d08e202ec1d785650a6e0efc05583b708ce137c03880b9012e23841da893e812f19e42fc801f0022012c14a80c5058d023e58f80690c420174304881d0c7a012c00f801101563a3c43e889f08ce02bc14a888501b213342ea406b80d2017400f83bf075e0d6408c84af098611c4038808f01750176010801100d202ac3108b1f004a007c10e86c30c6a207431e806b012e) (ReplayFast.packedGroup 6 0x26c1ef8355019600b4642803716a231bc63c85bb0a9e35fc3d28f4f018900b606580ed014601dc025809b06aa014405b82031492063c39787310e3e1e6c78f812f1702357401680630b76153c0ed8ffd0a4e2e7c26681b31aad02de05b8d4501e634da05bc0b71b2a074c5c740cb81da012c04d807b0196321400180a300ee026c01bc037164e2d62065c17700060144051807706aa00dc0e8803707be02dc6c780cb171d02de02880a300ee129c1aa80b7172d03b604980618152018462d40cb837e1ed2030c09b0152032c03080ed028633040648b5e82870764076ccd301e63372030c04b013602a403d817700c22924398871f01da2db401080c880c301446698b61197a031c3968e52801b00b402680a300ee0f7c1aa8ea50b7a1e9c3d287a9131e00343cb871f1dae018406c816e8097012c0a18da882df13f40d4807706aa064438687bd0fd614b42a183e91e9e1244228413382920d1a04ccc61169e06f4634404b809602640498c6681eb16f472f8f008097012c04c809b01ea000c0518077006e062c57e809316b103d60498c8481a7348c5bb81bd1a11026604c81431a310266025809b01a602640ef8a490e621c7c07a4099813236da07acbd30876000a04cc11f01321234028811707be0d5407a40d38132028c028811700ea0f7c1aa813314921cbc723874b02f61e944b7840f03aa16fc006802d006e2e145c480d3171504ce1ef81330e5e1e9c4dd8225081d04ce2af809900a2045c1ef83550e9605ec4b7864902661c6c3d2840f000610ec5cd85bf172a034c5ce41339c8e1e5c4dd8d17040e13ec29687e50edd04be01b8e8c81eb16f42078ea30f4e1e94103820b0f861d2c0bd8797141625bc2a385451a2e3c7c29687e30fd21de43df82bb01ea198a076ccc100422d92025c09b009603b40548cbb015212340978f210f4e1ea42c5871f16c2008465e412f81520f7c5b68133081e16c42df812f01520f7c1aa871d0e3605ec3cb854110ae14a462d8cfd19fe100472e41338f521c7c097c021000503b60548cf7015220bc3d4871f01da01345b640ed81522db422280028097026c02540c799620ab466b404b8096031c070c1bd0005031e0548b5f03ca2d82025c04b01522c7c03780c70197332c0ec8cda818f0f7c06385bb1e36103a063c3df0196103c063802f0005032e03a80a90f4a03b47238a491979031e05485b1018e20bc78e84ef19fa02a467b807b019606bc3d7821c819715541ed8578818f1e943d48e470e3e26ec1148a8280df02a45b6404b809634bc025806f0152157c7d680c701c2032c0d28c7081c3157c7d685811cae068a065c05107be00e4051807706aa16f40f881df1db23a8c4bd8fc30f4e1e94103850f04be003472387970f621c341568f1f0f8203d2063c1f1198d012e03783df009600e421685bd1f85012e0548cbb00de012c1aa812f018d012e037855f01523eb4025809b1699012e037804b00a20d54097855f01520f7c20285bd03be3b6475187a70f4a07fc0bd87970a820dec2948cd703c63372063c5bd019501be0378d2f01c2013403780e906aa01dc05180c71f5a32746b880b7816e02cc0b740c781c201bc06380e90266024c6384133814601dc0268355016604cc0b7cfdf1db200c402683df1ca606fc79085bf0e361c8c2788797031a06243e8893506f504ce247835500ee01340598ed90b620f6c01883df1ca61c743b183ab06ce150452240c781d202dc04380c7034635b406285bf01a635d2063c0a300ee01341aa80b31fbe132c018804d06aa3d341b380c7001a065c58781aa816f028c0188133081a05647a680b70b2903a60548cf2818f1cbc3cc87a71f823b62037c0e100de00c402680c714ba1e54390868700c5031e0548cba80df00c402683df06aa01dc0638a5d085a028c08f874913f61e343c987951f862904722879700de1cf439084ff12de0dec1bc85610c920c7c0ea861d0b0606a406c80e90eea154a063c0c7012607a2063c04b06fe031c11381ab02dd04ce028813281c3024c070809b16b107a60548c5a83cf026c5bd40e1813603820c7c03901e6014403a835514921cbc3988763001a1e6c77583670316063c2178d1681c32f0c054800701c10746524818b1245032601884cb14923d341b387311c8e17fc38f879b0f4a0324541419f806201341ef85bd1d4a0adc7e1897b0f4a1ea40e185ff0f2e1c7c76b8fdd1e1505ce0f48b9916ea014407985bd17363b643d28e470f2e393c1568f1f02a3055c5ca844d132502a60a880a88287076400140e58f8a18644268fa4818f00c42dd82b7037e031a003ca4903b21cbc0038b5e81c30f7c0578b6116fa297421680f3199210345cd85b1079e2e52057c0af01bb132c52e40af997a2be407980e1046502a6054809b071a10141b98fe911bd02a605780a90286139c0498c92815f02bc06e81d11c3103760a7819e815f026c11580a9000601041ef80af0bae103c3d287a91c8e1c7c405843b17a902be1ef858101ca02bc78e840f09de16c42de8e2717a6387c35780dd004102be2c080750f4a03b405740e580a201d441787a501da391c5d482ad088e03ec40a8b7a815f2a9c5cb40a9813602a41158e1917860d7c0578fad03ce05cc64d40a984560d7c7d680e519522d642de80a9019503960a1822b080a0d7c1b983a307be)))) (q (q (ReplayFast.packedGroup 6 0x3c3c64640d187b63a82057c037163e02bc07883fb0aaa398403d83db18be127c4bf818f03222bfc33d860f01a2065c0cdcdc11bba04ac6734197805e0e540df813d01c6064e7ad8c9a827b0e5405d812b14ba132c64640bb98b602ec67b40f187f61554730803700f60f6c62f84a3093e121458f81730af23dec286860d0cba23f40e48aff0a021d0c2d485a503fe18dc378819301e204f4219819583da322a0c9c0550806084c58e846508da117c068828704ba0aca0c8c3fb0a66142c0c980f4831f024c01b40f18aaa398458f80f315fe14042d481ff19260f94024808b0e5e1f0c6f080f11bb904f6017839506ce1e4c72c865d027a03c4213842d01a233da0c6ca9f0d962a82057c39707a60fec2aa8e6100fe03cc57b857506de0dac007860f070e14cc57f402b83de30fa010c3e5009200ac27483950c763c8c0108f330f4a02bc7ad415d889a13520adc4ef0341005e3f68397001e005c3004125824a200a05dc0bb087502ce0ac84e9089d02961ca8353005e012403a84e9105e113c3d387a90166056c0ae87630e3e3d341b38a83085207040dd8197014906260c48d4903b634e20c4c1ed03b2360a0b9c09b006d041608284a5083e252a0b7c1231e763b3201bcc05006d02ae1fd83830a6a170446480ab0c71059e0f781f31a91057e2748487129a3d4a0aac03f073e10dc1b641518f4e1f0c06741438bb2179209fc13909322002097cd6903b23682094c1f31346371208bc161011d044e0038003020f07646d140fd9d7603f2082c4a5032a108c01340fd8a1212942ef852281eb0d142d440b982ea02e434940f380fe12840b240ad832a009c21180ac81db1a1c5dc40e98d0e2d2a072cbdf03b62f82071c5bf1c39038648281291f9503561eb81ac81a7186c30f821a819f13a47e440cb8ab20352064c1d9182d031e0ec8bde818b0f4c49e403d87ae110c01e80e4816f10a407140af9c8e238a054c1d9168d02667748ed4811301cc1b8815e810f077469b408583ba3512037c5bf117d01362aa892c800f301400380378336000a010c82f0f4a391c112808a801b021c0504007813600341c7839317520e341de8006801b026c0068021000e04fc24c83d90282130c00e8cae804300dc0498021000e003409f849907b202a402687f3010a16f40374085992a080401c8a2a80df0f7c0f881fd01fa31ba026cc5d169a06f46284021813600dc0378021000e003409f84990152001404285bf0b76340c5ed8d81009a37aa042c55f07be041404280f3019e2e6a042cd951a6e2c6c5c7406f80420034003813f0932026c0028037011216fc0548007001a04fc037849907b212fc0a084271ba2076c6cb808517390226003800d00a2026c1ec81790b02157c044809914921cc4723871f0f4a3b6405740999b1e033c5ca4089800e003409f8499000a026c028808914921cc4723871f0f4a3b6420984ed0131022602883df000e003409f8499000a026c2c0855f016e13b420987a51c8e02240ab9002816f365c0678b9c815f2e9c2228d5681332ebc2228d5e80df333c0ec8cde8043026c01b80a900de008404c8bab01e62f645788007001a3c5c09f849907b212fc213843508823bac0b3840d17990266003800d027e12641ec84bf084e0844042c4cb1dd500861ef8ccb19d22dbc0108b1b03563e7a037c5bd000e003409f849907be014420787a51c8e02240ab811300c3004c39c404b890e13a439d8f52800f026c0038393000607645cb4007800e024c64d809b0006024c02580070152316c6498b5914ba267c010404b800e095c0498043195204cc64681db1909001e02580e1000d012e003809b0459001e01b800701e63942003c04b000e014404d811717a9001e01b80070b02012e02580611aaa07646c6406181d201340648d3c809b014403a8355016d012e0548e51015e07640644007801a04d42738006806f0034016c13509cd001e006800707b60ecc1d680a91bca0f7c016840f0f4e1e943b18e471492072c52e8daa805b16c42df88cd0f1a1e940168a5d1c3100b667a8d01105e272c67c4007813601bc1ef8e510072001c2078fc30f4a10b47238a491725001e04d80a91ca2001c2df802d07322f5a016c02d002616c4054800d01363944003855500de00e409a8ea10af232bc28683b902aa0d9a016c00d026a0212003cbc5000e2e62006c04b07be0d540a5802d006e024c006804d18c6137407a404d805a0f7c2de840f001a1e9472381cc801b0184049802d0152003402681df18a501360168061001a0f7c2de840f0f4a1e5c76b844d009a391c02580a903be045c7278157018e264c66e4061809600b404d80c50126026c0fe83df0b7a103c3d287971c8e01440ef81171c9e3c7c1568151173500de016809b00c200dc02683df0b7a103c3d4871f0abe034c7d680310132018c08b854c818b077c5ba4061805a16f402584a7015200dc006819f0126334c0838c56801b06f40ef800c806f00b42af804b0136077c0b98b8e805b012c0a584e7012600dc016806118ce03140ec80c91a11031603a804d06aa344c68280f3016f02cc119403783ce00b602583dd012600b407680a300ee012c04d8211007200dc0628b27037e02dc5878c86818b350c0648c76816f013401c8355164e02cc1198c86806f05cc0c78b5a805b024c07680a300ee) (q (ReplayFast.packedGroup 6 0x4400580890b6e0f84276800117ba02841068411000e1eb43d28c010f961e7c089400183ba31b41f085b709da10443d2879f1c8e1eb43e5800707ae02841068e41133600042a089a30af229ec0b3850d01c60e344bd4089810e02160428c0a8017002c04481ef01910226603807f83ba34fa005c089001600860f780c68017022403f803b00421a7c2db83e109da08340f7800708221e9c3d687a50f861d8c3e58e470f3e0764068899b060e390427d83a9009e135429787e90f7e305400381cf019e0da432e800a811301fc01085b706a6023c5ee8c710112153c636408f80fe00842db83e109da0044050820d08221eb43d287cb1c8e1e7c4cd83071c82310c2a7800117f6055c27685b7041a1a7c1f086c3107a04640f98a1f022a2b7c52a82db011e341a08ac0070b6e0f842768f571986044e1cd80e2804300440108011010f07bc626403589da0e5402481a080432d0c1f084ed181635cc63c8b170b7e008401a8f571712001c41e8ccd1aca048c07c8d0e80ff01fc61581ef1aad01fe03f8011022616dc7a884110f5a1f2c04380111bce266c2a781ef181d021e0438bfe822730c40f78d5c821f0044707410995be2a3c2698ad480cb2b1c03281090dd21b5c574410980ca2b1c56686cf1591041e2df85b91c1d041609b811480ff13bc2768dda80af015c738807f02c903f635f86b904da176c47340f78d0e2f52078c4011141039e1ca89de81c70fb41c44017802e1412070c5f30ac5037e1478ad081a316e458940cd80ea29fa060c5dd0bce1a4a05cc0b9184207746c140bb8c4619542f6841f083a11fa05cc1db03e63042059cc3509da30ca029c05307363a6a057cadf15ba1b2c56040a583ba362a048c91701c22fb40958c44804f037c013408b9812022c57086e71589022e37086df0db22b0a034c1211a3e048c6e34065958e39b456d86d11581018e03182c900c609b41948e9d0621018e187830d053e3a72008c0030022041a011c04907de2a0c396808a8023000c089804d000605cc01b8b1f002201ec1ed8c5f092e15540bb806300460e6478889a30d1a3f5c0078029008616c4286814300ca2f2c5eb8ba909da2122011c17300c6008a032c3fb071a0e1c46d8fb30a6601a2031c55507f600dc58f8011031e01ec1ed8c5f1162125424b8063071a0e540f58e4a80c700dc03d8555002216840c7802f02ee06fc0ec8c851a3203046d840578cb20b0a008c00302e6044c02b8bb300ae00dc008839902e6044c2aa841b11be37e40a783db0126019202bc06302e62f0c0b980370022015c04880630732053c099800f00523b6c5b68bd7175210b427785bf1df1018e00880630123106c01b4063805e015c01b83db02e6018c2f585551bba29440488c9a80c700dc1ed855500ae00441cc814f02e6018c099800f1db601960328c931bd201240ad406580ca29743c887a909963ffc6564065805e316c77e8a5080c705cc01b801100ae072401783db0aaa01ec1ff8165093612140e38179029e2c7c02a8f791f2e14cc2f686890af63bdc2ce850d14061854303881902ae136c46d838d0d0e11f425880e7030a046403283090e3a0ad43a5876302120d9c690405782e6044c02b8bb302e6015c5e18173006e004402b841b073201ec1ed8c5f090a2f240a7855517ae16fc5e58f530f4e1f0c3b18ba916da2704216850d1cf212ca02bc0370022106c01b8011073205cc02b80e30bd6024c6ee802f072a064a02bc03700220e641ed814f0aaa024c725802f072a06fc52880570a1a1dfc06885bf194d015e2be865d1946316c216805680230044089804c80af0544417404d83b2366a023c0b3014900460b98011004707b45d04011831e00441fd8b1f0aaa22c400b803700f60f6c0c780230b8215541fd88b10022071c58f845b1296011c05c8692808f00dc0c78011009a008c2d885c100f60f6c62f868708b6252c2aa83fb1162126c0178b1f0afa280c05780f7077611f41c6860700ae148c58e804700c61c7c3d4841309de067205cca1b0c0a11f407b80af82da1adc271404d845600da011c03700f60f6c62f8555031e00440e3845b129602bc026845319a100460b9803701e200442e083db0046063c03d83fb18be02e428485551162072458f83971462288c32a84e703061a1c02b80ab09da02b60f68dca8157063454a405783da3742008c03707b6008c0c780f1008634742aa8b1f00f6317c28483fb1426146c008805700b203d41c08a31083a129432a85ab03fe0854136832b02ea02ac47380ad0b7e0332056ccad19fe388c699852b1c3900461fd80bb0caa0e5c2d2853b11b636bc00880ac81e3008c01b807b07b6317c1fd80f10b8202e407e8ef681e3008c01b807b07b6317c07e8e9481770fec08240af8af223f47bd4023806e00b401185c10b6200dc03d83db18be127c0b9818f015e02ec020819a817700bc1ca8041027a17ac7ad8194815f02bc0f68dc0815f16c424f802f072a01040578395005e03442868ef70cba02ec21683a51dcd0346424897b09d213bc1f28ca68083010409d8346815f17ac0c94023806e15541ed80af004618342bd4023831e00dc03d83db18be0fec2aa8e61163e02bc0788119093e00bc0b98aff0a021d0c2d2802301a21bc41a3800f00822c741c3825d08da0e340c38157021e0bb46e586c707c2) (ReplayFast.packedGroup 6 0xec04a8fad008e2d6c789877e808f000c5e98b3d167e011a04ac09b007e014c7d68257012a32a42748487189602943fb80f919f50296625816f1a61025e290867911be0e8c569400b86a6002c4ed405b83f600ee01d805b00a602560038e00807702540218589012a0e5c5188437134e184c02183d500f6016c58f8053007e025c2eb8b411c4e0fec29a8941007627cc28080f4812f0e5c51884271fd2106c6e68e1902be04ac67d409580b6312c02d8fae811f1a1c5e9408d800e366a043c00319e609246e3405b80b6106c0ef81f51b09016e01f8053010e07dc04a805b07c203fc0478ee10f4a391c0ef81f50b7a1fec60e8bdf06962b0453482230a7a0232047c99709d23d52043c087011707dc6274087807e014c043843f1e0e1fea043c5bd03ee07240748a9d09d23112038c12b02bd014e0298e0c80773de4121803a80cb2954185404b8136012a02ec685018500ee1fe80551e4e3fec76e84690a0200ec04b405383be368a025c1f703be304a01fce1f03be36c201dc1750e02194c05d8164803f355c1ca8b8480171cdc06640018022012c276801f0d3e0004008809b03920172000c01109da012c00f869f0d421a7430d80070d86002c44e8001010e00ec4cb86c300e2022c56d80650a3205f40c28e6715ae2a3c5348a9d01ae2d0c0708bd48077004400084ed0096002c361889d000e007c34e869f010e1a8430d80c10116016c04a8b4300762b6c032818302fa06141378845146a2a145478a690a722abc55b80b501ae0a7456c8a710e7e03aa01dc03f000e19743b0803b00a6059a045c6c300e22b6c032817d030a09bc7338a8f14d214e454e80d7053a2b640d38531168609a2043cb1f0d8619dc043862100e2055471580c4810f0b2c56d806506060c0417b817d030a2a1455b8abf151e29a405a828f0bee07e2038c76100bb03dc54e400b809613b4000801107a61b0c56e801f00161b1434d817d15b604246b18ae308d6146c1b5404b8022041a00fc6c3003d002e361800b015d00ee0038c47184a30e4025812b1a3a2fba01ac031072a25ea015c7fd0d7219540b2402187fa015434f83e109da1e9401d84d70f3e07fc294881909b20e2a00fcadf1f422274005c0fd01150006000801f0016024c624400b8016007e015805d003e16e4010869f00021b0c008813901261e747bb8e31151205046e2833f006a2b340c08329069e2af4154807114da02d45f440719b8a049c66a402b80560d4c00f80210002021c0498bf3182601dc2478070810f00840478f18806b081401a8f75159a09bc043408f80ba00843618011011e1ff4094408f8042017400f81dd029a16e434f8a8902363f8c66a405d80ba008400f8001012630f4614848706a6304c042c07900e1017600f80210002021402e8f18810f08147d18ab280bb16e434f86c3002201740b081dd1b3e13ac56f8a550d721954082405d810e0d4c039805d00e2367c4e283ed09d6345458c8d99024602545c8839103de283c5fa8df50841021e2dc869f0d86004402a83fd010e2c047ba81dd1b3e13ac56f408786a601cc2dc805d00e2367c2758d1502461fdc66a8145150901c62dc83ed00e1021601080a480bb34a42478d268057375c010c01f0d3e0004361801109da16dc01086bf14aa1ae47ba827d062605a42f4863d1032118c015404f98220764600403b87fa01542db84ed07da1a7c3d687a509ae1f2c3cf852913360e2c1d4815c80571b0c0478abf155e2a3c56a833f068208e410282090c3e036c1e34021803e16dc276869f15bd007e00080110126021c008800101260212000c001025e00043618011003e008434f85b9005602246e2833f04321d1c01a402b8b721a7c3a386c3002200ac6e2833f006a3dd402e8acc806b2acc7d08aac80571b0c008814f0292013c04d82db09d62acc5db8d67014e06fc10f8aa480430004087401f800200ac60181dd1a7500060088001006a008404d80891b9600ec00f81ed18e5007e00f8ff300df07b45c2403b9bc635e46528bcf0b7e00ec1ca8438804300d4037802118e501be0088001006a0324068809b07c603bc0378f21072a2f02077c7a51c8e276c071cb8503b22e52068cd5703b2363a064cde31af2385c65285bf09de0f9420887a901361c7c5e78395087502260a583db0d1a15c201ac0350d3e16dc27680010d860044027407f83b63202027c3db15162b7a01ac0010022013c01a8c7903b2322201ac0110136052c03f8089019216fc276803d006a2dc45d18249067e2adc0d88ac081932c7c00889a3098a00d42ac855715e62252044c1d91b2901fe1f084ed1aba2e241ca80491e521e947238f591a89013e0008011195616fc5a1804f00fe02240f68dc9164a011c04d8ba281130f8427684110f4e1d8c3e1835300ea053c04d803516e22f1c7df89c10132033c28680ee80ff16fc1f08ddf1ea61e94723809b175a01247ac8d94809f01d46ae8d7306a63d4c04c87a70f4a15043e18763009e354433081251236033c687812b084e147c666404f87b6053c2bc8ccd0a1a2702000c00118920004005402183b2320a005c1ef00fd00060058011011200040278020811f2b7c7d08ac0809f13b41f085b703de129c106800703da10443d687a50f96391c068899b1c82310c27d804f0a5e1f8c3a681311846053410c8a788003))) (q (ReplayFast.packedGroup 6 0x121c7a987a70f4a1f0c3fc8b61021a2e3200fc35f1b962dac00f8b95085a04ac124820514ee2ed453a40478b760d4c03b8047041a012c04c8c2d0a9e2dd2025c06f1b9500ee0498032801f00045e1803b006604cc014800f029e16ec1f180011e8a0e347e1842d02fe2d7a023cb5503b62d4a01fc5bb07c6103c3d38763000229745b181db16c100ee0008082806b00045ea403380022d2c000802183ba2e5a000c0330002008401d84050022001c701800700620e541f185bb006a3f0c28684270f1e062201dc00700620e54202801106a630e41f185bb1f86109c02580d51e0e3ab40538c3480430084000800700620e54049803f07c616ec7f9803b1f86325c0a7842d18b100fe0008007080a00446b281d91b3900ee010809300fd008600380010066013a000c395080a004403483d7007600840008153036e1a340448791129216c43d48025081d000620280110076011c0128021000201a41ca814b007e103c3d28e47012201aa01fc405002216fc03085b1080a0044224850d007e1a1c073406b98f23fb46a240619b0207646df4047804201a458f8405002200161eb807b07f2124c0b285570196052c00283391202018201dc093004300cc01d800180023fcc02340018b760f8c01a850d00d20e540188fc3084e00040a687688003024c02a83fd072a3c843d687cb0f4e16ec01883e31f86109c01a850d00d200cc202801106a6008403c81db0a9e164c1d58529090a0e2c73f845b0b960002010cf79163e1014008808f182e008460e86811dee39fa034c033080a0044034806b010200ec0458c9f012e35cc04d80728117053c2028011012a06fc0ec809b0116322204dc1d9080a00441128433191102060348ff3010231c40ec8c8081030f8c2dd839500623f0c7f9806b00d210b4040814f18a2076462940819fe601a401980c717b901ae034807f00d610140088091006602041158094812306fc0f68091191e08940454095872a31e406e8ccc812310cc0f68c8e80ff00cc018839507c616ec7f98fc3012210b403f8c8a812303941158c5503b6314a034c069012602440198c448123024c01983950b760f8c79087a50f5a1f2c2d18094810310140088c1b184901ce1ca84050abe103c3d28e471fda026a035c4050022386a034c033012600ee20280a4806700ec2028011006601ac034839503ba3c847f987a703e615bc3468c7a80d700cc58f840500223de403981dd011e36d41f08031072a1014008806b01023f0c2138ff71b11020620280110b7e2bd2039cf7900660e5458f8405002216ec79087a703e615bc34686810d2200840478dca806702042028033014101a60ee8c8900af00c41ca83e500ae3bbc04587a504423f5202bc225045e32844444033806607bc0ee840500223512019c1dd006636a41ca8f210f4e1c9449385bb07c600d40188fc303de271403984ad09520f8c03480d3166d00ce02b8055080a00440b5845b01e2138c019849d02e21a0c35d40698bfe0d4c25480b680af10140088d8901020e5479087a70e4a249c0348057012101a61ca8f210f4e1c94034892680ef01dc03c8b7480d701ac08c80ae80d700c41ca868100d613042d88fc4815f0e540358f031d95015e1fe80fb15f6045c0b183b10786015a019c4010022116c7fa88631f2e138c1d881b5042e00ca053c405182230ec0598bf100f2153c486406b872a01aa019ca4d006615d2052c0111899026e6d580111b59025e1f283e3193d02563b38c4880c311842a8401980c20062047c3d707fa01f424980cb02ca155c22d88951e860ce200ac43f0b120e5c1e884250a32146c21f83d3002a3a5c715408d8b92006a041cba1000607845cb40099c8e083c0048d8680c30e0c030406587a626ca030c3d30a36018202cc39700b21fb200bc3d3072e005a030cbe701e5005e1fc8383002d00062028dd10002372a02cc9eb00b2293202ec3971462269c1ea807b13d6071c085402587c2009202dcc85040a32aa025c0070171011e0dc8002807f16ec6554027897202fc16c8026807707740464027891a028c505896f097202f405f8729051e1dec18e864e80330e1400c8026804b0f947ec40238146047441a401b8076008c6f2804b012600fc2de80470096008c01d805b00360184165814b07b2020425387b70d0a0d2c02e84970e0a01946f382190d8229545588a7915562a34322802480cb0f643db849706961a140a586b105920c2c0a3825a803700ec011801a80b7011c02583d9004600ec24c805b0f6e01860f88d5e80b7011c24c804b02960f644a88061195d012e011805a807f00ec6eb802380ca07140258065010600fc0478bd300620e5463a8022811700c4539408380ca026c7d78c4a80cb00fc02585bd01160f840328679006a2f5a032c03b008e012c041808b0b7a07242908679012e2a8c13a814b012a3c1c1a5805d0d0a3f1c22186390e0a096c03240958cf216f40e48aa303ea1b1a045c09b0107012c023803b010602543fd808b029a1a141a587051c6e0c3204ac5bd0ff6022c02e86850272040c25380ff12b6148433c825b15ca29ac54380df1575012e706804b008e00ec7088fad0106072429080ed0cf20f640a58aa30cbe2ee45988b2f000639cc0968df10ab60642023c03b04ae011c6f2405393b63a1c283404784ae386401f805304ae) (q (ReplayFast.packedGroup 6 0x1f241f88159010a0232007c20d13b6310c0b9804a801308ac000c099002a002c017820d000201b402780090a5601ba000c149002a04cc014802509ce0f6c017854f001200bc10683f100ea0004007805500b601840418c42802b002c0b9801b200a0054016805b0032017200dc02f07e201d403880730012153c4ed806f0e6e025c20d8068802b0f6c0999005005a00a40078487002d003e0b9802f001e1cbc00a89db03b200f2007c02f07e201d43b1801700360064007803d006a01244ed805f06a6270439880b103321c3a00cc02f07e201d42a781d9002a020c00c401b82220192005c1730836002400d800b010d006e2438032801700bc005808880270024009800c8013004c008807f0036002422d83f90026010c1a9807507e208344ed872f0e6a1f2c00f838d13d614a400e83ab0a9e009200fc01b0086004c0088080803b0ea42428eed0b31006e009803e801305cc00980430022002402b801d00a2006c02c808b00ae007c0259005011201ca00fc74b00ce1f0c01c842d091a028c08f896f0b16009a00dc01302e600440218009003a014402b85ad00961234045858b007900261a9801b00fe0fc44ed872f00120e4400f85ad008e05ec2a7803a8013012403f83f113b61cc43cd807b0e5e1d8c018835316360d9c1b2842b0852002403c85ad0a9605ec026401b803600841f5839114ba008c3c6401b93b61cbc3b18a5d0722006c0ec803a810300c4040807e802702740508043002600c400884c9180a023c39787310ec61c7c3cd80a5186e024478f86c9161e0d9452e80d903861dca052c0110026023c39780a1180a0fc402183530ee22fe479f817a814330140088c4c8027027c00940438086026e04e8036811f30143d140439ca23014003808f001a01dc0218133013301f40ed8024810b121c48f407b8c3a187c1be807a805f01fc008c02f00220e74042809d04a502564af8aa9153e358c36b8a96811f106c04c40838e6e025a017cc050022027c04e83f7011e03a404a8c2f16922ffc2aa8083079a021401783f3071a2a0c40b8c26812b004404f809d01d20fdc04a855501060f3404283f3071a2d2c0188a830e360cc461b409580220274625808f811e0042019c1df006500460088094801b05cc006409983ea01f204bc353139d025612b807681230e4404e8c36811f02747c8403f82e600fa011ce471fda008a045c72f1c81005e00b81d9006502260ef803c810f077c01a40858cda0042041c5c3002100564ed801481031a1c587405f805e01240df805e80030004694407f8002383a03ec0011b8901ee0008b2880f30004582407780023832039c001177501c60008da480df0004704406d800233ba035c0011c0901a60008dd880cb00046eb40618002339202ec00119a9016e0008cec80b300045b3405780022ef202ac0011969014e0008d14809f0004695404d8002342a025c00116f1011e0008d24807f00045dc403d80022e4201dc0011b3100d60008d8a806700046d040258002368a011c0011b4d00860008df2803f0004675401d80022ec200dc0011ac100660008d52802f00046b4401580022e0a007c0011a7500260008cc4800f000461f4005993200060b9800503ee00047c8800480030014000800703be3642003c41b000e00140ef8d84800f07d4002c0050006001c0264005803a001400480151082006a004c015000a2c7c00b800917861014008800f008604cc1cb8d1d1462109c0118b95171a01c45b04009803210140088b1f000a005c012800116ae2eb45d28ba70b763d4c3d28009171d005e00b801a8033006400ec00517a5006600a8b1f080a004400c8005003700045d44015800a004e01080a91689003e2dd8bd4800b007401980430b1200740198013002a2c7c1cb8ca907ca00141fd838300ba003c6db8fed1c8e1e9470c8f531c3d001600e8015002600cc6548397134e101410c85c90bae016400d80050406386470f8e251256121c04240059b7a36ac0028db28027007400988410065004e00a8405003a00cc02181330022086458f868703920e5c68e8017134e2d74001801f1522021c0098a9280670054319401f80b608341018db8802b024c129801d163e101400880150033010c00c4015803a2c7c00f8015143d007e0e48687003e0074202801100aa0ff47bc8b1f072e34747fd8f2708b200cc213800303b236c466c8839183100661cb8f2708b234741e9805507fa01f400c836e80670f4c03e806506d6296471581750961007e3d5801d80023942009c4e9015900162748052800300040ef8005172d00060008bd3000b015c12b8004801f10142d885bf003500160e280018002001c5d98005080a004401a400580660004007801d1e22054c009803b000a1a640808157056a2e5c5ac80030a9e083c036818b03ad001601d800100ee007c002803d03b22dca01ec54f040a0f8c24781d90b9e2d4439b8c42803f00045cb401d8066003c0a583db000200ec002803d003e007409f401f803e008e0ed81d916fd007e5a98b61171a008c5ba40058066003c2028011163e001401f400f80022f0c019801f001e00ec2dd814f07b600041a9803f090e3d4c3d387a50f861d8c3fc8b5316c22c3421689c10a8239f4067403f8002038a00fc03b001e16ec0198001080a0044115803f0432011c09a801f09d2) (ReplayFast.packedGroup 3 0x9b004a000404981dd000d00060028257000202740044001980a312c0088c05189a002404f8c0516960834004809f0006072460280e9001600040a683cd0d1a130c1e283b91fee3ab40088b1b13b60e3439a8e9f066e1d742d889c7005608d404a833d0dc602aa000c0030002301450b400b800630140ec8c0d03da000a004c00d0006000403b806b02960f6c0f6807d0d1a053c0a084c3092e018c77b4001806e0274006800103ea002c03e4001801200040b98013002e010401783f100ea01c403980450a9e276c041806880130024009801680130024007804f03be014a007c01100121324017800f0e66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25000 : (runProg 6 (evenMask 217) (s25000,get4 s25000 0) p25000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h22 h24 h38 h52 h72 h80 h82 h85 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u86 := (R u22 Z1095 22)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25000 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3840,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1149 24),Z4628,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u101 Z1999 101),(R Z6950 u82 82),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2955 57),(R (R Z7791 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z247,Z4152,Z247,Z247⟩,⟨(R u91 Z1390 91),Z5153,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u108 Z2274 108) u112 112),(R Z7101 u85 85),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z3198⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4306,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1539,Z6276,Z1539,Z1539⟩,⟨(R u121 Z2516 121),Z7291,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3311 u112 112)⟩,⟨⟨(R u80 Z815 80),Z4496,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1801,(R Z6796 u82 82),Z1801,Z1801⟩,⟨Z2806,(R Z7566 u82 82),Z2806,Z2806⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R u22 Z1202 22) 24),(R Z4660 u112 112),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨(R u121 Z2106 121),Z6983,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7844 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4190,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u91 Z1422 91),(R Z5402 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),Z7162,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3221⟩,⟨⟨Z679,(R Z4396 u112 112),Z679,Z679⟩,⟨(R u27 Z1566 27),Z6516,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2590 u82 82) u116 116),(R (R Z7358 u52 52) u116 116),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3359⟩,⟨⟨(R u22 Z901 22),(R Z4528 u112 112),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R u108 Z1862 108),(R (R Z6835 u52 52) u116 116),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2845,(R Z7607 u85 85),Z2845,Z2845⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4074,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4694,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2155 108),Z7015,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z3110 57)⟩,⟨⟨Z497,Z4232,Z497,Z497⟩,⟨(R Z1494 u85 85),(R Z5734 u112 112),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2378 u112 112),(R Z7205 u82 82),(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3263⟩,⟨⟨Z707,Z4430,Z707,Z707⟩,⟨(R u24 Z1624 24),(R (R Z6692 u52 52) u116 116),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2700,(R (R (R (R Z7497 u52 52) u82 82) u85 85) u116 116),Z2700,Z2700⟩,Z3433⟩,⟨⟨Z1003,(R Z4562 u112 112),Z1003,Z1003⟩,⟨(R u101 Z1899 101),Z6869,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2887,(R (R Z7693 u52 52) u116 116),Z2887,Z2887⟩,Z3724⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4108,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u27 Z1368 27),Z4726,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2207,(R Z7054 u82 82),Z2207,Z2207⟩,Z3174⟩,⟨⟨(R u91 Z557 91),Z4272,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u22 Z1511 22),(R Z5850 u112 112),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R Z2430 u112 112),Z7242,(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3279⟩,⟨⟨(R u80 Z752 80),Z4464,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1726,(R Z6751 u85 85),Z1726,Z1726⟩,⟨Z2754,(R Z7531 u82 82),Z2754,Z2754⟩,Z3564⟩,⟨⟨(R u22 Z1100 22),(R Z4596 u112 112),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u37 Z1960 37),Z6890,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2934 121),(R (R Z7759 u52 52) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3860,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1155 24),Z4636,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2028,(R (R (R Z6955 u52 52) u82 82) u116 116),Z2028,Z2028⟩,⟨(R u121 Z2975 121),Z7809,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4162 u112 112),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1394,Z5189,Z1394,Z1394⟩,⟨(R u37 Z2281 37),(R Z7105 u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3202⟩,⟨⟨Z642,Z4370,Z642,Z642⟩,⟨(R Z1548 u86 86),(R Z6380 u82 82),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u121 Z2532 121),(R Z7310 u82 82),(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u1 Z833 1),Z4504,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1815,(R Z6804 u82 82),Z1815,Z1815⟩,⟨Z2815,(R Z7586 u85 85),Z2815,Z2815⟩,Z3619⟩⟩,⟨⟨⟨Z35,Z3885,Z35,Z35⟩,⟨(R u24 Z1208 24),(R Z4668 u112 112),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2122,Z6993,Z2122,Z2122⟩,⟨Z3052,(R (R Z7851 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z437 65),Z4204,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1426 91),Z5417,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2336,(R (R Z7167 u52 52) u116 116),Z2336,Z2336⟩,Z3236⟩,⟨⟨Z689,Z4406,Z689,Z689⟩,⟨(R u91 Z1580 91),Z6571,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,Z7372,Z2594,Z2594⟩,Z3376⟩,⟨⟨(R u27 Z951 27),Z4536,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 Z1885 37),(R (R Z6844 u52 52) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2855,(R (R (R Z7619 u52 52) u85 85) u116 116),Z2855,Z2855⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4082,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1324,Z4702,Z1324,Z1324⟩,⟨Z2160,(R (R Z7027 u52 52) u116 116),Z2160,Z2160⟩,(R u57 Z3123 57)⟩,⟨⟨Z506,Z4242,Z506,Z506⟩,⟨(R Z1499 u85 85),Z5747,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2382,(R (R (R Z7211 u52 52) u82 82) u116 116),Z2382,Z2382⟩,Z3267⟩,⟨⟨(R u80 Z711 80),Z4438,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u80 Z1644 80),Z6721,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u37 Z2710 37),(R Z7513 u82 82),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3441⟩,⟨⟨(R (R (R Z1038 u82 82) u88 88) u116 116),Z4572,(R (R (R Z1038 u82 82) u88 88) u116 116),(R (R (R Z1038 u82 82) u88 88) u116 116)⟩,⟨(R u101 Z1904 101),Z6873,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R (R Z2908 u88 88) u116 116),Z7721,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4116,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u27 Z1377 27),(R Z5038 u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2253 108),Z7065,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3181⟩,⟨⟨Z579,Z4280,Z579,Z579⟩,⟨(R u22 Z1515 22),Z5870,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2437,Z7254,Z2437,Z2437⟩,Z3283⟩,⟨⟨(R u80 Z758 80),Z4472,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1737 u38 38),Z6758,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u22 Z2766 22),(R Z7541 u82 82),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3570⟩,⟨⟨(R u22 Z1104 22),Z4604,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u37 Z1970 37),Z6909,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2940 121),(R (R Z7765 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1168,Z4644,Z1168,Z1168⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6962 u85 85),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2979 121),(R (R Z7814 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z352,Z4172,Z352,Z352⟩,⟨(R u27 Z1398 27),Z5327,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2294 37),Z7131,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3206⟩,⟨⟨Z665,Z4380,Z665,Z665⟩,⟨(R Z1552 u86 86),(R (R (R Z6387 u52 52) u82 82) u116 116),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2558,(R Z7321 u85 85),Z2558,Z2558⟩,Z3327⟩,⟨⟨Z852,Z4512,Z852,Z852⟩,⟨Z1822,(R Z6810 u85 85),Z1822,Z1822⟩,⟨Z2827,(R (R (R Z7593 u52 52) u85 85) u116 116),Z2827,Z2827⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4052,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u22 Z1216 22) 24),Z4678,(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,⟨(R Z2140 u44 44),Z6999,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z460,Z4214,Z460,Z460⟩,⟨(R u91 Z1430 91),Z5582,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2348,(R Z7175 u85 85),Z2348,Z2348⟩,Z3246⟩,⟨⟨(R Z695 u16 16),Z4414,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u91 Z1590 91),(R (R Z6616 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2619 u52 52),(R (R Z7392 u52 52) u116 116),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3385⟩,⟨⟨(R u91 Z971 91),Z4544,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1891 101),Z6848,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2859,(R (R (R Z7623 u52 52) u85 85) u116 116),Z2859,Z2859⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4092,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1331,Z4710,Z1331,Z1331⟩,⟨(R Z2193 u44 44),(R Z7039 u82 82),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z510,Z4250,Z510,Z510⟩,⟨Z1503,Z5751,Z1503,Z1503⟩,⟨Z2392,(R Z7216 u85 85),Z2392,Z2392⟩,Z3271⟩,⟨⟨Z715,Z4446,Z715,Z715⟩,⟨Z1659,(R Z6734 u82 82),Z1659,Z1659⟩,⟨(R u37 Z2719 37),(R Z7520 u82 82),(R u37 Z2719 37),(R u37 Z2719 37)⟩,Z3463⟩,⟨⟨(R u22 Z1047 22),Z4580,(R u22 Z1047 22),(R u22 Z1047 22)⟩,⟨(R u101 Z1936 101),Z6877,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2917 57),(R (R Z7729 u52 52) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3760⟩⟩,⟨⟨⟨Z194,Z4126,Z194,Z194⟩,⟨(R u91 Z1381 91),(R Z5081 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2263 108),(R Z7089 u82 82),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3187⟩,⟨⟨(R Z589 u44 44),(R Z4288 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1519,Z6020,Z1519,Z1519⟩,⟨(R (R Z2458 u16 16) u44 44),Z7278,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3294⟩,⟨⟨Z770,Z4480,Z770,Z770⟩,⟨Z1763,Z6762,Z1763,Z1763⟩,⟨Z2784,(R Z7554 u82 82),Z2784,Z2784⟩,Z3577⟩,⟨⟨(R u24 (R u22 Z1108 22) 24),Z4612,(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨(R u37 Z1974 37),Z6923,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2947 57),(R (R Z7772 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4652 u112 112),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u57 Z2067 57),(R (R (R Z6967 u52 52) u85 85) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7837 u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4182,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u27 Z1402 27),(R Z5383 u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2311 101),(R (R Z7148 u52 52) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3210⟩,⟨⟨Z671,Z4388,Z671,Z671⟩,⟨(R u27 Z1559 27),(R Z6419 u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2573,(R (R (R Z7328 u52 52) u85 85) u116 116),Z2573,Z2573⟩,Z3341⟩,⟨⟨(R u22 Z890 22),Z4520,(R u22 Z890 22),(R u22 Z890 22)⟩,⟨(R u108 Z1849 108),(R Z6815 u85 85),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2832,(R Z7597 u85 85),Z2832,Z2832⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4066,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4686,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2147 108),Z7007,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z475,Z4224,Z475,Z475⟩,⟨Z1467,(R Z5637 u112 112),Z1467,Z1467⟩,⟨(R Z2354 u38 38),Z7183,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3258⟩,⟨⟨(R u80 Z701 80),Z4422,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1597 91),(R (R Z6676 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2642 u116 116),(R (R Z7492 u82 82) u85 85),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3403⟩,⟨⟨Z989,Z4552,Z989,Z989⟩,⟨(R u101 Z1895 101),(R (R Z6859 u52 52) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u24 Z2868 24),(R (R (R Z7628 u52 52) u85 85) u116 116),(R u24 Z2868 24),(R u24 Z2868 24)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4100,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1356,Z4718,Z1356,Z1356⟩,⟨(R u108 Z2198 108),Z7044,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u27 Z522 27),Z4264,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1507,(R Z5843 u112 112),Z1507,Z1507⟩,⟨Z2407,(R (R (R Z7223 u52 52) u85 85) u116 116),Z2407,Z2407⟩,Z3275⟩,⟨⟨Z739,Z4456,Z739,Z739⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6744 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2734 101),(R (R (R Z7527 u52 52) u82 82) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3512⟩,⟨⟨(R u24 (R u22 Z1096 22) 24),Z4588,(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨(R u101 Z1940 101),Z6881,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2930 121),Z7745,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4144,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1385 91),Z5111,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z7093 u82 82),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,Z3194⟩,⟨⟨(R u80 Z602 80),Z4298,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1532,(R Z6181 u85 85),Z1532,Z1532⟩,⟨(R u57 Z2490 57),Z7284,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3301⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4488 u112 112),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1787,Z6771,Z1787,Z1787⟩,⟨(R Z2802 u86 86),(R Z7559 u82 82),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3591⟩,⟨⟨(R u22 Z1112 22),Z4620,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u101 Z1995 101),(R (R Z6928 u52 52) u116 116),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2951 57),(R (R Z7783 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1151 24),Z4630,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u101 Z2000 101),(R Z6951 u82 82),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2956 57),(R (R Z7792 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4156,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1391 91),(R Z5172 u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R u108 Z2275 108) u112 112),(R Z7102 u85 85),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,Z3199⟩,⟨⟨Z618,Z4308,Z618,Z618⟩,⟨Z1542,(R (R Z6352 u82 82) u85 85),Z1542,Z1542⟩,⟨(R u121 Z2519 121),Z7292,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R Z3313 u112 112)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4498,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1812,(R Z6798 u82 82),Z1812,Z1812⟩,⟨Z2807,(R Z7579 u85 85),Z2807,Z2807⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R u22 Z1203 22) 24),(R Z4662 u112 112),(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨(R u121 Z2109 121),(R (R Z6988 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7845 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4192,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1423 91),Z5404,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),(R (R Z7163 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3232⟩,⟨⟨Z680,Z4398,Z680,Z680⟩,⟨(R u27 Z1570 27),(R (R Z6518 u52 52) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2591 u82 82) u116 116),Z7359,(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3372⟩,⟨⟨Z936,Z4530,Z936,Z936⟩,⟨(R Z1867 u116 116),Z6837,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2850,(R (R (R Z7608 u52 52) u85 85) u116 116),Z2850,Z2850⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4076,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4696,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2156 108),Z7022,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u57 Z3111 57)⟩,⟨⟨Z498,Z4234,Z498,Z498⟩,⟨(R Z1495 u85 85),(R Z5735 u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2379 u112 112),(R Z7206 u82 82),(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3264⟩,⟨⟨(R u80 Z708 80),Z4432,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1629 u16 16),(R (R Z6693 u52 52) u116 116),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u37 Z2703 37),(R (R Z7498 u82 82) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3434⟩,⟨⟨(R u24 Z1006 24),(R Z4564 u112 112),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1901 101),(R (R Z6870 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2888,(R (R Z7701 u52 52) u116 116),Z2888,Z2888⟩,Z3743⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4110,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z1371 27),Z4728,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2222,(R Z7055 u85 85),Z2222,Z2222⟩,Z3178⟩,⟨⟨(R u91 Z558 91),Z4274,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1512,(R Z5851 u112 112),Z1512,Z1512⟩,⟨(R Z2431 u112 112),(R (R Z7244 u52 52) u116 116),(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3280⟩,⟨⟨(R u80 Z753 80),Z4466,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R Z1733 u38 38),Z6753,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2758,(R (R (R Z7535 u52 52) u82 82) u116 116),Z2758,Z2758⟩,Z3566⟩,⟨⟨(R u22 Z1101 22),Z4598,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u37 Z1961 37),Z6901,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2935 121),Z7761,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z1156 24),Z4638,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R Z2032 u38 38),(R Z6957 u82 82),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2976 121),Z7810,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4164 u112 112),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1395 27),Z5190,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2284 37),Z7122,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3203⟩,⟨⟨Z643,Z4372,Z643,Z643⟩,⟨Z1549,(R Z6384 u82 82),Z1549,Z1549⟩,⟨Z2537,(R Z7312 u82 82),Z2537,Z2537⟩,Z3317⟩,⟨⟨(R u1 Z836 1),Z4506,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1817,(R Z6805 u82 82),Z1817,Z1817⟩,⟨Z2817,(R Z7589 u85 85),Z2817,Z2817⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1210 24),(R Z4670 u112 112),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2134,Z6996,Z2134,Z2134⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R u65 Z441 65),Z4208,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1427 91),Z5528,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2341,(R (R Z7168 u52 52) u116 116),Z2341,Z2341⟩,Z3239⟩,⟨⟨Z690,Z4407,Z690,Z690⟩,⟨(R u91 Z1584 91),(R (R Z6586 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2606,Z7374,Z2606,Z2606⟩,Z3380⟩,⟨⟨(R u27 Z954 27),Z4538,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6845,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2856,(R Z7620 u85 85),Z2856,Z2856⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4084,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1328,Z4704,Z1328,Z1328⟩,⟨Z2168,(R (R Z7031 u52 52) u116 116),Z2168,Z2168⟩,(R u121 Z3132 121)⟩,⟨⟨Z507,Z4244,Z507,Z507⟩,⟨Z1500,Z5748,Z1500,Z1500⟩,⟨Z2387,(R Z7212 u82 82),Z2387,Z2387⟩,Z3268⟩,⟨⟨(R u80 Z712 80),(R Z4441 u112 112),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u80 Z1648 80),(R (R Z6727 u52 52) u116 116),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u37 Z2712 37),(R Z7516 u82 82),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3443⟩,⟨⟨(R (R Z1040 u88 88) u116 116),Z4574,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u101 Z1932 101),(R (R Z6874 u52 52) u116 116),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z7723 u52 52) u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4118,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1378 91),Z5043,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2257 108),Z7067,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3182⟩,⟨⟨(R Z586 u16 16),Z4282,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1516,Z5871,Z1516,Z1516⟩,⟨Z2438,Z7257,Z2438,Z2438⟩,Z3284⟩,⟨⟨(R u80 Z759 80),Z4474,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1759,Z6759,Z1759,Z1759⟩,⟨(R u22 Z2768 22),(R (R (R Z7542 u52 52) u82 82) u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3572⟩,⟨⟨(R u22 Z1105 22),Z4606,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u37 Z1971 37),Z6911,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2942 121),Z7768,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1193,Z4646,Z1193,Z1193⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z6963 u85 85),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2980 121),(R (R Z7833 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4176,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u27 Z1399 27),(R Z5333 u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2304 101),(R (R Z7133 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3207⟩,⟨⟨Z666,Z4382,Z666,Z666⟩,⟨Z1553,(R (R (R Z6388 u52 52) u82 82) u116 116),Z1553,Z1553⟩,⟨Z2560,(R Z7322 u85 85),Z2560,Z2560⟩,Z3331⟩,⟨⟨(R u65 Z872 65),Z4514,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1825,(R Z6812 u85 85),Z1825,Z1825⟩,⟨Z2829,(R Z7594 u85 85),Z2829,Z2829⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4056,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1219 24),Z4680,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2141 u44 44),Z7001,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z463,Z4216,Z463,Z463⟩,⟨Z1446,Z5583,Z1446,Z1446⟩,⟨(R Z2350 u38 38),Z7177,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3247⟩,⟨⟨(R u80 Z698 80),Z4416,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u91 Z1591 91),(R (R Z6657 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2632,(R (R Z7394 u52 52) u116 116),Z2632,Z2632⟩,Z3386⟩,⟨⟨(R u91 Z977 91),Z4546,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1892 101),(R (R Z6852 u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2862,(R Z7624 u85 85),Z2862,Z2862⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4094 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1352,Z4712,Z1352,Z1352⟩,⟨(R Z2194 u44 44),(R Z7040 u85 85),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3142 121)⟩,⟨⟨Z511,Z4252,Z511,Z511⟩,⟨Z1504,Z5775,Z1504,Z1504⟩,⟨Z2401,(R Z7217 u85 85),Z2401,Z2401⟩,Z3272⟩,⟨⟨Z717,Z4448,Z717,Z717⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6735 u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2722,(R Z7523 u82 82),Z2722,Z2722⟩,Z3465⟩,⟨⟨(R u22 Z1051 22),Z4582,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨(R u101 Z1937 101),(R (R Z6878 u52 52) u116 116),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2923 57),(R (R Z7737 u52 52) u116 116),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3762⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4138,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1382 91),Z5086,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2264 108),(R Z7090 u82 82),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3188⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4290,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u22 Z1520 22),Z6024,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z7279 u52 52) u116 116),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3295⟩,⟨⟨Z776,Z4482,Z776,Z776⟩,⟨Z1765,(R Z6765 u82 82),Z1765,Z1765⟩,⟨Z2790,(R Z7555 u82 82),Z2790,Z2790⟩,Z3578⟩,⟨⟨(R u24 (R u22 Z1109 22) 24),Z4614,(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨(R u101 Z1985 101),Z6924,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2948 57),Z7774,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z4654 u112 112),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u121 Z2093 121),(R Z6969 u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7838 u52 52) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4184,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u27 Z1403 27),Z5388,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2313 101),(R (R Z7159 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3211⟩,⟨⟨Z676,Z4390,Z676,Z676⟩,⟨(R u27 Z1560 27),(R Z6432 u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2584,(R Z7331 u85 85),Z2584,Z2584⟩,Z3351⟩,⟨⟨(R u22 Z894 22),Z4522,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u108 Z1853 108),(R Z6816 u85 85),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2837,(R (R (R Z7601 u52 52) u85 85) u116 116),Z2837,Z2837⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4068,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4688,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2148,Z7008,Z2148,Z2148⟩,(R Z3100 u116 116)⟩,⟨⟨Z478,(R Z4226 u112 112),Z478,Z478⟩,⟨Z1469,Z5639,Z1469,Z1469⟩,⟨Z2374,(R (R Z7184 u52 52) u116 116),Z2374,Z2374⟩,Z3259⟩,⟨⟨Z702,Z4424,Z702,Z702⟩,⟨(R u91 Z1598 91),Z6684,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2644 u116 116),(R (R Z7493 u82 82) u85 85),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3413⟩,⟨⟨Z992,Z4554,Z992,Z992⟩,⟨(R u101 Z1896 101),Z6860,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u24 Z2869 24),(R (R (R Z7629 u52 52) u85 85) u116 116),(R u24 Z2869 24),(R u24 Z2869 24)⟩,Z3719⟩⟩,⟨⟨⟨Z141,Z4102,Z141,Z141⟩,⟨(R Z1357 u82 82),Z4720,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u108 Z2201 108),(R (R Z7049 u52 52) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3155⟩,⟨⟨(R u27 Z531 27),Z4266,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u22 Z1508 22),(R Z5847 u112 112),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2421,(R Z7224 u85 85),Z2421,Z2421⟩,Z3276⟩,⟨⟨Z742,Z4458,Z742,Z742⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6745,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2738 101),(R Z7528 u82 82),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3519⟩,⟨⟨(R u24 (R u22 Z1097 22) 24),Z4590,(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨(R u101 Z1941 101),Z6883,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2931 121),Z7754,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3776⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4146,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1387 91),Z5115,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z7096 u85 85),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3195⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4300,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1533,(R Z6182 u85 85),Z1533,Z1533⟩,⟨(R u57 Z2499 57),(R (R Z7287 u52 52) u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3303⟩,⟨⟨(R u80 Z809 80),Z4490,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1788,(R (R Z6775 u52 52) u116 116),Z1788,Z1788⟩,⟨(R Z2803 u86 86),(R (R (R Z7561 u52 52) u82 82) u116 116),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3593⟩,⟨⟨(R u22 Z1114 22),(R Z4622 u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u101 Z1996 101),(R (R Z6946 u82 82) u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2952 57),Z7785,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1152 24),Z4632,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2011,(R Z6953 u82 82),Z2011,Z2011⟩,⟨(R u121 Z2973 121),(R (R Z7804 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z298 u86 86),Z4160,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u91 Z1392 91),(R Z5174 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2276,(R (R (R Z7103 u52 52) u85 85) u116 116),Z2276,Z2276⟩,Z3200⟩,⟨⟨Z621,Z4310,Z621,Z621⟩,⟨Z1545,(R Z6369 u82 82),Z1545,Z1545⟩,⟨(R u121 Z2525 121),(R (R Z7307 u82 82) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3314 u112 112)⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4500,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1813,(R Z6801 u82 82),Z1813,Z1813⟩,⟨Z2811,(R (R (R Z7584 u52 52) u85 85) u116 116),Z2811,Z2811⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 (R u22 Z1205 22) 24),(R Z4664 u112 112),(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,⟨Z2112,Z6990,Z2112,Z2112⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7849 u52 52) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z429,Z4200,Z429,Z429⟩,⟨(R u91 Z1424 91),Z5414,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2325,Z7165,Z2325,Z2325⟩,Z3233⟩,⟨⟨Z681,Z4400,Z681,Z681⟩,⟨(R u27 Z1571 27),Z6527,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2592 u82 82),Z7362,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3373⟩,⟨⟨(R u27 Z941 27),Z4532,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1878 37),Z6842,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2853,(R Z7609 u85 85),Z2853,Z2853⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4078,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4698,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2157 108),(R (R Z7023 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z501,Z4236,Z501,Z501⟩,⟨Z1496,(R Z5736 u112 112),Z1496,Z1496⟩,⟨Z2380,(R Z7207 u82 82),Z2380,Z2380⟩,Z3265⟩,⟨⟨(R u80 Z709 80),Z4434,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u80 Z1635 80),(R Z6717 u82 82),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u37 Z2706 37),(R (R Z7499 u82 82) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3437⟩,⟨⟨(R Z1013 u52 52),Z4566,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1902 101),Z6871,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2893,(R (R Z7708 u52 52) u116 116),Z2893,Z2893⟩,Z3746⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4112,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u27 Z1372 27),Z4730,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2251 108),Z7062,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3179⟩,⟨⟨Z560,Z4276,Z560,Z560⟩,⟨Z1513,Z5858,Z1513,Z1513⟩,⟨(R Z2432 u112 112),Z7249,(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3281⟩,⟨⟨(R u80 Z754 80),Z4468,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R Z1734 u38 38),Z6754,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u22 Z2762 22),(R Z7537 u82 82),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3568⟩,⟨⟨(R u22 Z1102 22),Z4600,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u37 Z1962 37),(R Z6903 u82 82),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2936 121),(R (R Z7763 u52 52) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1158 24),Z4640,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6960 u85 85),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2977 121),(R (R Z7812 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z324 u8 8),Z4166,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1396 27),Z5231,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2285 37),(R (R Z7124 u52 52) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3204⟩,⟨⟨Z647,Z4374,Z647,Z647⟩,⟨(R Z1550 u86 86),(R (R (R Z6385 u52 52) u82 82) u116 116),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2541,(R (R (R Z7316 u52 52) u82 82) u116 116),Z2541,Z2541⟩,Z3319⟩,⟨⟨(R u1 Z840 1),Z4508,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1818,(R Z6807 u85 85),Z1818,Z1818⟩,⟨Z2819,(R Z7591 u85 85),Z2819,Z2819⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3922,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 (R u22 Z1212 22) 24),(R Z4672 u112 112),(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨Z2135,(R (R Z6997 u52 52) u116 116),Z2135,Z2135⟩,(R Z3074 u52 52)⟩,⟨⟨Z455,Z4210,Z455,Z455⟩,⟨(R u91 Z1428 91),Z5538,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2342,(R (R Z7169 u52 52) u116 116),Z2342,Z2342⟩,Z3240⟩,⟨⟨Z691,Z4410,Z691,Z691⟩,⟨(R u91 Z1585 91),(R (R Z6588 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2616 u52 52),Z7383,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3382⟩,⟨⟨(R u91 Z964 91),Z4540,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1889 101),Z6846,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2857,(R Z7621 u85 85),Z2857,Z2857⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4086,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1329,Z4706,Z1329,Z1329⟩,⟨Z2170,(R (R Z7032 u52 52) u116 116),Z2170,Z2170⟩,(R u121 Z3136 121)⟩,⟨⟨Z508,Z4246,Z508,Z508⟩,⟨Z1501,Z5749,Z1501,Z1501⟩,⟨Z2388,(R Z7213 u82 82),Z2388,Z2388⟩,Z3269⟩,⟨⟨(R u80 Z713 80),(R Z4442 u112 112),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u80 Z1651 80),Z6731,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u37 Z2714 37),(R Z7517 u82 82),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3452⟩,⟨⟨(R (R (R Z1041 u82 82) u88 88) u116 116),Z4576,(R (R (R Z1041 u82 82) u88 88) u116 116),(R (R (R Z1041 u82 82) u88 88) u116 116)⟩,⟨(R u101 Z1934 101),Z6875,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2911 u88 88) u116 116),(R (R Z7727 u52 52) u116 116),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z3757⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4120,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1379 91),Z5053,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2258 108),(R (R Z7082 u82 82) u85 85),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3184⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4284,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u22 Z1517 22),(R (R Z6014 u52 52) u116 116),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2443,Z7267,Z2443,Z2443⟩,Z3291⟩,⟨⟨(R u80 Z760 80),Z4476,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1760,(R (R Z6760 u52 52) u116 116),Z1760,Z1760⟩,⟨(R u22 Z2771 22),(R Z7552 u82 82),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3574⟩,⟨⟨(R u24 (R u22 Z1106 22) 24),Z4608,(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨(R u37 Z1972 37),(R (R Z6913 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2945 121),Z7770,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4648,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u72 Z2056 72),(R Z6965 u85 85),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u121 Z2981 121),Z7834,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4178,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u27 Z1400 27),(R Z5366 u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2307 101),Z7134,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3208⟩,⟨⟨Z668,Z4384,Z668,Z668⟩,⟨(R u27 Z1554 27),(R Z6392 u82 82),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2561,(R Z7324 u85 85),Z2561,Z2561⟩,Z3337⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4516,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1831,(R Z6813 u85 85),Z1831,Z1831⟩,⟨Z2830,(R Z7595 u85 85),Z2830,Z2830⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4058,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z4682,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u108 Z2144 108),Z7004,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u108 Z3090 108)⟩,⟨⟨Z471,Z4218,Z471,Z471⟩,⟨Z1447,Z5587,Z1447,Z1447⟩,⟨(R Z2351 u38 38),Z7180,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3251⟩,⟨⟨(R u80 Z699 80),Z4418,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1592 91),(R (R Z6658 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,(R (R Z7490 u82 82) u85 85),Z2639,Z2639⟩,Z3388⟩,⟨⟨(R u91 Z980 91),Z4548,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1893 101),Z6855,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u24 Z2863 24),(R Z7625 u85 85),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4096 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1354 u82 82),Z4714,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R Z2195 u44 44),Z7042,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z3143 121)⟩,⟨⟨Z512,Z4258,Z512,Z512⟩,⟨(R u22 Z1505 22),(R Z5819 u112 112),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2403,(R Z7219 u85 85),Z2403,Z2403⟩,Z3273⟩,⟨⟨Z722,Z4450,Z722,Z722⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6737,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2729 101),(R Z7525 u82 82),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3483⟩,⟨⟨Z1060,Z4584,Z1060,Z1060⟩,⟨(R u101 Z1938 101),(R (R Z6879 u52 52) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2924 57),Z7742,(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3763⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4140,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1383 91),Z5102,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2265 108),(R (R (R Z7091 u52 52) u82 82) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3192⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4292,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1527,(R (R Z6086 u52 52) u116 116),Z1527,Z1527⟩,⟨(R (R Z2461 u16 16) u44 44),Z7280,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3297⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4484,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1773,(R Z6766 u85 85),Z1773,Z1773⟩,⟨Z2800,(R Z7556 u82 82),Z2800,Z2800⟩,Z3579⟩,⟨⟨(R u24 (R u22 Z1110 22) 24),Z4616,(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨(R u101 Z1986 101),Z6926,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2949 57),Z7775,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1199 u88 88),(R Z4656 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u121 Z2096 121),(R Z6970 u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7839 u52 52) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4186,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u27 Z1404 27),(R Z5399 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2316 101),Z7160,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3214⟩,⟨⟨Z677,Z4392,Z677,Z677⟩,⟨(R u27 Z1564 27),(R (R (R Z6433 u52 52) u85 85) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2588 u116 116),Z7348,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3352⟩,⟨⟨(R u22 Z896 22),Z4524,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u108 Z1855 108),(R Z6817 u85 85),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2839,(R Z7603 u85 85),Z2839,Z2839⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4070,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4690,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2150,Z7010,Z2150,Z2150⟩,Z3105⟩,⟨⟨Z481,(R Z4228 u112 112),Z481,Z481⟩,⟨Z1470,Z5649,Z1470,Z1470⟩,⟨(R Z2376 u112 112),(R (R Z7202 u82 82) u85 85),(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3260⟩,⟨⟨Z704,Z4426,Z704,Z704⟩,⟨Z1606,(R (R Z6689 u52 52) u116 116),Z1606,Z1606⟩,⟨(R Z2645 u116 116),(R (R Z7495 u82 82) u85 85),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3417⟩,⟨⟨(R u24 Z995 24),Z4556,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1897 101),Z6861,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u24 Z2875 24),(R Z7630 u85 85),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3721⟩⟩,⟨⟨⟨Z161,Z4104,Z161,Z161⟩,⟨(R Z1358 u82 82),Z4722,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u108 Z2203 108),Z7050,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3158⟩,⟨⟨(R u91 Z548 91),Z4268,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u22 Z1509 22),(R Z5848 u112 112),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2427,(R Z7225 u85 85),Z2427,Z2427⟩,Z3277⟩,⟨⟨Z744,Z4460,Z744,Z744⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6748,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2740 101),(R Z7529 u82 82),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3550⟩,⟨⟨(R u24 (R u22 Z1098 22) 24),Z4592,(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨Z1958,(R Z6887 u82 82),Z1958,Z1958⟩,⟨(R u121 Z2932 121),(R (R Z7755 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3780⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4148,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1388 91),Z5116,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z7097 u85 85),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3196⟩,⟨⟨(R u108 Z606 108),Z4302,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1536,(R (R Z6218 u52 52) u116 116),Z1536,Z1536⟩,⟨(R u57 Z2503 57),(R (R Z7288 u52 52) u116 116),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3305⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4492,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1791,(R (R Z6793 u82 82) u85 85),Z1791,Z1791⟩,⟨(R Z2804 u86 86),(R (R (R Z7562 u52 52) u82 82) u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3595⟩,⟨⟨(R u22 Z1115 22),(R Z4624 u112 112),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u101 Z1997 101),(R Z6948 u82 82),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2953 57),(R (R Z7787 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3859,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1154 24),Z4634,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2016,(R Z6954 u82 82),Z2016,Z2016⟩,⟨(R u121 Z2974 121),(R (R Z7808 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z300,(R Z4161 u112 112),Z300,Z300⟩,⟨(R u91 Z1393 91),Z5179,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2278 37),(R Z7104 u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3201⟩,⟨⟨Z640,Z4312,Z640,Z640⟩,⟨(R Z1547 u86 86),(R Z6372 u82 82),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u121 Z2529 121),(R Z7309 u82 82),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3315 u112 112)⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4502,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1814,(R (R (R Z6802 u52 52) u82 82) u116 116),Z1814,Z1814⟩,⟨Z2813,(R Z7585 u85 85),Z2813,Z2813⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1206 24),(R Z4666 u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2117,Z6992,Z2117,Z2117⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7850 u52 52) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4202,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1425 91),Z5415,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2329,Z7166,Z2329,Z2329⟩,Z3234⟩,⟨⟨Z688,Z4402,Z688,Z688⟩,⟨(R u27 Z1572 27),(R (R Z6554 u52 52) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2593 u82 82) u116 116),Z7371,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3375⟩,⟨⟨(R u27 Z945 27),Z4534,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),Z6843,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2854,(R Z7610 u85 85),Z2854,Z2854⟩,Z3690⟩⟩,⟨⟨⟨Z88,Z4080,Z88,Z88⟩,⟨Z1307,Z4700,Z1307,Z1307⟩,⟨(R u108 Z2158 108),Z7025,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z504,Z4240,Z504,Z504⟩,⟨(R Z1498 u85 85),(R Z5737 u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2381 u112 112),(R Z7209 u82 82),(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3266⟩,⟨⟨(R u80 Z710 80),Z4436,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u80 Z1642 80),(R Z6718 u85 85),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u37 Z2708 37),(R Z7512 u82 82),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3439⟩,⟨⟨(R (R (R Z1037 u82 82) u88 88) u116 116),Z4570,(R (R (R Z1037 u82 82) u88 88) u116 116),(R (R (R Z1037 u82 82) u88 88) u116 116)⟩,⟨(R u101 Z1903 101),Z6872,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2899,(R (R Z7719 u52 52) u116 116),Z2899,Z2899⟩,Z3750⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4114,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u27 Z1374 27),Z4732,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2252 108),(R (R Z7064 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3180⟩,⟨⟨Z565,Z4278,Z565,Z565⟩,⟨(R u22 Z1514 22),Z5869,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2433 u112 112),(R (R Z7253 u52 52) u116 116),(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3282⟩,⟨⟨(R u80 Z757 80),Z4470,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1735 u38 38),Z6756,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2764,(R Z7540 u82 82),Z2764,Z2764⟩,Z3569⟩,⟨⟨(R u22 Z1103 22),Z4602,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u37 Z1969 37),Z6906,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2939 121),(R (R Z7764 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1164,Z4642,Z1164,Z1164⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z6961 u85 85),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2978 121),(R (R Z7813 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u72 Z334 72),Z4168,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1397 27),(R Z5294 u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2291 37),Z7126,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3205⟩,⟨⟨Z660,Z4378,Z660,Z660⟩,⟨(R Z1551 u86 86),(R (R (R Z6386 u52 52) u82 82) u116 116),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2547,(R Z7318 u82 82),Z2547,Z2547⟩,Z3321⟩,⟨⟨(R u1 Z842 1),Z4510,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1819,(R Z6808 u85 85),Z1819,Z1819⟩,⟨Z2824,(R Z7592 u85 85),Z2824,Z2824⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3951,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 (R u22 Z1214 22) 24),Z4676,(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨Z2137,Z6998,Z2137,Z2137⟩,(R Z3075 u44 44)⟩,⟨⟨Z459,Z4212,Z459,Z459⟩,⟨(R u91 Z1429 91),(R Z5568 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2345,(R Z7174 u82 82),Z2345,Z2345⟩,Z3245⟩,⟨⟨(R Z694 u16 16),Z4412,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u91 Z1586 91),(R (R Z6614 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2618 u52 52),(R (R Z7384 u52 52) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3384⟩,⟨⟨(R u91 Z967 91),Z4542,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1890 101),Z6847,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2858,(R Z7622 u85 85),Z2858,Z2858⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4088,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1330,Z4708,Z1330,Z1330⟩,⟨Z2181,(R (R Z7033 u52 52) u116 116),Z2181,Z2181⟩,(R u121 Z3137 121)⟩,⟨⟨Z509,Z4248,Z509,Z509⟩,⟨(R u22 Z1502 22),Z5750,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2389,(R Z7214 u82 82),Z2389,Z2389⟩,Z3270⟩,⟨⟨Z714,(R Z4444 u112 112),Z714,Z714⟩,⟨(R Z1654 u88 88),Z6732,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u37 Z2716 37),(R (R (R Z7518 u52 52) u82 82) u116 116),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3456⟩,⟨⟨(R u22 Z1044 22),Z4578,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u101 Z1935 101),Z6876,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z2915 57),(R (R Z7728 u52 52) u116 116),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3758⟩⟩,⟨⟨⟨Z191,Z4124,Z191,Z191⟩,⟨(R u91 Z1380 91),Z5079,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2259 108),(R Z7085 u82 82),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3186⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4286 u112 112),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u22 Z1518 22),(R (R Z6016 u52 52) u116 116),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2449,Z7269,Z2449,Z2449⟩,Z3292⟩,⟨⟨Z765,Z4478,Z765,Z765⟩,⟨Z1761,Z6761,Z1761,Z1761⟩,⟨Z2781,(R (R (R Z7553 u52 52) u82 82) u116 116),Z2781,Z2781⟩,Z3575⟩,⟨⟨(R u24 (R u22 Z1107 22) 24),Z4610,(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨(R u37 Z1973 37),Z6915,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2946,Z7771,Z2946,Z2946⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4650 u112 112),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2058 u112 112),(R Z6966 u85 85),(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u121 Z2982 121),Z7835,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u72 Z386 72),Z4180,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u27 Z1401 27),Z5371,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2310 101),Z7139,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3209⟩,⟨⟨Z669,Z4386,Z669,Z669⟩,⟨(R u27 Z1558 27),(R Z6395 u82 82),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2563 u52 52),(R Z7326 u85 85),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3339⟩,⟨⟨Z887,Z4518,Z887,Z887⟩,⟨(R u108 Z1846 108),(R (R (R Z6814 u52 52) u85 85) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2831,(R Z7596 u85 85),Z2831,Z2831⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4060,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4684,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2145 108),(R (R Z7005 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u108 Z3094 108)⟩,⟨⟨Z472,Z4220,Z472,Z472⟩,⟨Z1455,(R Z5634 u112 112),Z1455,Z1455⟩,⟨(R Z2353 u38 38),Z7182,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3257⟩,⟨⟨(R u80 Z700 80),Z4420,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1596 91),(R (R Z6675 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2641 u116 116),(R (R Z7491 u82 82) u85 85),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3390⟩,⟨⟨Z985,Z4550,Z985,Z985⟩,⟨(R u101 Z1894 101),Z6857,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2867,(R (R (R Z7627 u52 52) u85 85) u116 116),Z2867,Z2867⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4098,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1355 u82 82),Z4716,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2197 108),Z7043,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u27 Z518 27),Z4262,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1506,(R Z5839 u112 112),Z1506,Z1506⟩,⟨Z2406,(R Z7222 u85 85),Z2406,Z2406⟩,Z3274⟩,⟨⟨Z724,Z4454,Z724,Z724⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6738,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2732 101),(R Z7526 u82 82),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3486⟩,⟨⟨Z1068,Z4586,Z1068,Z1068⟩,⟨(R u101 Z1939 101),(R (R Z6880 u52 52) u116 116),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2929 57),(R (R Z7744 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3764⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4142,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1384 91),Z5106,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2269 108),(R Z7092 u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3193⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4294,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1530,Z6167,Z1530,Z1530⟩,⟨Z2488,(R (R Z7283 u52 52) u116 116),Z2488,Z2488⟩,Z3299⟩,⟨⟨(R u80 Z806 80),(R Z4486 u112 112),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1782,Z6769,Z1782,Z1782⟩,⟨(R Z2801 u86 86),(R (R (R Z7557 u52 52) u82 82) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3589⟩,⟨⟨(R u24 (R u22 Z1111 22) 24),Z4618,(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨(R u101 Z1987 101),Z6927,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z2950 57),Z7782,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1200 u85 85),(R Z4658 u112 112),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2102 121),Z6982,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7843 u52 52) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4188,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1421 91),(R Z5401 u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),Z7161,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3219⟩,⟨⟨Z678,(R Z4394 u112 112),Z678,Z678⟩,⟨(R u27 Z1565 27),(R (R (R Z6434 u52 52) u85 85) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2589 u82 82) u116 116),(R (R Z7349 u52 52) u116 116),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3353⟩,⟨⟨Z898,(R Z4526 u112 112),Z898,Z898⟩,⟨(R u108 Z1859 108),Z6829,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2841,(R Z7606 u85 85),Z2841,Z2841⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4072,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4692,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2154 108),(R (R Z7012 u52 52) u116 116),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z484,Z4230,Z484,Z484⟩,⟨Z1483,(R Z5689 u112 112),Z1483,Z1483⟩,⟨(R Z2377 u112 112),(R Z7204 u82 82),(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3262⟩,⟨⟨Z706,Z4428,Z706,Z706⟩,⟨(R u24 Z1621 24),(R (R Z6691 u52 52) u116 116),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2646,(R (R Z7496 u82 82) u85 85),Z2646,Z2646⟩,Z3432⟩,⟨⟨(R u24 Z1001 24),Z4560,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1898 101),Z6862,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u24 Z2879 24),(R Z7632 u85 85),(R u24 Z2879 24),(R u24 Z2879 24)⟩,Z3722⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4106,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1365 27),Z4724,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2205 108),Z7052,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3168⟩,⟨⟨(R u91 Z554 91),Z4270,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1510,(R Z5849 u112 112),Z1510,Z1510⟩,⟨(R Z2429 u112 112),(R Z7226 u85 85),(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3278⟩,⟨⟨(R Z747 u16 16),Z4462,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1712,(R Z6750 u82 82),Z1712,Z1712⟩,⟨Z2753,(R Z7530 u82 82),Z2753,Z2753⟩,Z3563⟩,⟨⟨(R u24 (R u22 Z1099 22) 24),(R Z4594 u112 112),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨(R u37 Z1959 37),(R Z6888 u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2933 121),Z7757,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3783⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4150,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1389 91),Z5127,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2273 108),(R Z7099 u85 85),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3197⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4304,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1538,(R (R Z6219 u52 52) u116 116),Z1538,Z1538⟩,⟨(R u57 Z2506 57),(R (R Z7289 u52 52) u116 116),(R u57 Z2506 57),(R u57 Z2506 57)⟩,Z3308⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4494,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1799,(R Z6795 u82 82),Z1799,Z1799⟩,⟨(R Z2805 u86 86),(R (R (R Z7563 u52 52) u82 82) u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3613⟩,⟨⟨Z1148,Z4626,Z1148,Z1148⟩,⟨(R u101 Z1998 101),(R Z6949 u82 82),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2954 57),Z7789,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25000 ok25000)
