import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s37561 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 103361072824334) (lf 57349)) (node (lf 123708011454621) (lf 1035914785378320414) (lf 8781713149551467921500) (lf 123708011454621)) (node (lf 1564735) (lf 7822284272944942678060) (lf 1564735) (lf 1564735)) (node (lf 1108012517094375590) (lf 135805658841192) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 122891) (lf 3178845) (lf 8781650059574266019860) (lf 122891)) (node (lf 97318121808009) (lf 1035951069262037088) (lf 97318121808009) (lf 97318121808009)) (node (lf 876623) (lf 9150593984532266614870) (lf 876623) (lf 876623)) (node (lf 140203907735759) (lf 720650714149552136) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671562903) (lf 136349106659448) (lf 792721502327144480) (lf 10671562903)) (node (lf 97318524493969) (lf 9150539907251877609496) (lf 97318524493969) (lf 97318524493969)) (node (lf 8120967255) (lf 806232303625043980) (lf 8120967255) (lf 8120967255)) (node (lf 991351) (lf 6493920523659648335884) (lf 991351) (lf 991351))) (node (node (lf 103914386186381) (lf 954868683447631936) (lf 122059079008326) (lf 103914386186381)) (node (lf 12953526453) (lf 9372062967922403770396) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862875) (lf 1112492472791433248) (lf 140202833862875) (lf 140202833862875)) (node (lf 140204578824415) (lf 8781641047976964751372) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1335431) (lf 3293467) (lf 1153052355081388046) (lf 1335431)) (node (lf 55528894308389) (lf 783720902826508332) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819226783) (lf 9298276000423524368428) (lf 12819226783) (lf 12819226783)) (node (lf 7584161833) (lf 630578721601978376) (lf 7584161833) (lf 7584161833))) (node (node (lf 9961448981879698046982) (lf 3244397) (lf 10335617050) (lf 9961448981879698046982)) (node (lf 33538124849165) (lf 5829873772398985314328) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449862223) (lf 9150666050922397696102) (lf 7449862223) (lf 7449862223)) (node (lf 70926084186217) (lf 122054918258696) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 88520954912905) (lf 756690508633669660) (lf 8707863089876363362336) (lf 88520954912905)) (node (lf 8855301943827363070096) (lf 6641539521041959993372) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1794139) (lf 1153019920293822476) (lf 1794139) (lf 1794139)) (node (lf 8523849851) (lf 693631315408535564) (lf 8523849851) (lf 8523849851))) (node (node (lf 8117414157133615939724) (lf 1080987063388209219) (lf 17180917864) (lf 8117414157133615939724)) (node (lf 855787295844221082) (lf 9371909846634584522782) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371950412022486253726) (lf 990882085961695268) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023743041) (lf 891794094777597966) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 10000375941) (lf 3457321) (lf 720657311219318804) (lf 10000375941)) (node (lf 8412526040113757855906) (lf 1135002773273673774) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197728433) (lf 9298023803242437673012) (lf 141300197728433) (lf 141300197728433)) (node (lf 13429788191944845590572) (lf 1152996279987585032) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1204243) (lf 3424633) (lf 891797395594592282) (lf 1204243)) (node (lf 1062946280693858444) (lf 7822131139562495524888) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16107962512) (lf 1112477078017802248) (lf 16107962512) (lf 16107962512)) (node (lf 2056437) (lf 8117459179931387346952) (lf 2056437) (lf 2056437))) (node (node (lf 8043492070650799079562) (lf 837756401438113822) (lf 8117360116132747804708) (lf 8043492070650799079562)) (node (lf 103915996881045) (lf 6420241642551826022428) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810525) (lf 12013338638) (lf 1810525) (lf 1810525)) (node (lf 70926889361469) (lf 7305649320498383061004) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122608365592731) (lf 783709907710230552) (lf 8707863098672456384560) (lf 122608365592731)) (node (lf 35738221977645) (lf 8265006128515753967656) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101321377) (lf 17181335680) (lf 15101321377) (lf 15101321377)) (node (lf 141304358969569) (lf 10737680398) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 891803995751907463) (lf 3391803) (lf 8781442893991406600212) (lf 891803995751907463)) (node (lf 15503581351) (lf 1144016569598197818) (lf 15503581351) (lf 15503581351)) (node (lf 15302557828) (lf 9298167925027583557696) (lf 15302557828) (lf 15302557828)) (node (lf 1135039063399366828) (lf 6493947543058389352456) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 117108257235091) (lf 3539327) (lf 9445804907121590779930) (lf 117108257235091)) (node (lf 35737416622125) (lf 9150359763266782461976) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269653364884) (lf 990890333439754248) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389599349) (lf 1071931485487693832) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537319477269) (lf 837764098019508268) (lf 103365904662576) (lf 33537319477269)) (node (lf 1564823) (lf 8855301932278463594524) (lf 1564823) (lf 1564823)) (node (lf 1008927827197329564) (lf 1153019920830693396) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445872513900345131228) (lf 792710507210866700) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 53330676293657) (lf 954848892573876252) (lf 999907975907491910) (lf 53330676293657)) (node (lf 106115557138605) (lf 9150666016837537234984) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930430971941) (lf 108863664488518) (lf 59930430971941) (lf 59930430971941)) (node (lf 9482770506747171569856) (lf 1153011673150554126) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 286727) (lf 3293455) (lf 1062958370958917646) (lf 286727)) (node (lf 123708011454609) (lf 1144001176435408926) (lf 1071978764487688286) (lf 123708011454609)) (node (lf 8523358271) (lf 8855301941074556616748) (lf 8523358271) (lf 8523358271)) (node (lf 7047274597) (lf 1153057310265835630) (lf 7047274597) (lf 7047274597))) (node (node (lf 1155085) (lf 3293533) (lf 8781713109969049321492) (lf 1155085)) (node (lf 828759099802173604) (lf 1144037460319125600) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12175328519692063621130) (lf 9372026971011221946454) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9372026984762366017710) (lf 6493992579054663139336) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14429642899) (lf 711652313336627224) (lf 8707709967489032486944) (lf 14429642899)) (node (lf 132503030833321) (lf 8412724187497681911832) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120885273) (lf 1112485874379390988) (lf 8120885273) (lf 8120885273)) (node (lf 2089207) (lf 8191020978444014092300) (lf 2089207) (lf 2089207))) (node (node (lf 103914654638229) (lf 1116998270033264704) (lf 140750776959046) (lf 103914654638229)) (node (lf 12953526441) (lf 8264898036627138740254) (lf 12953526441) (lf 12953526441)) (node (lf 123710025162911) (lf 999897534305124384) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099734106302) (lf 8781650055176219508748) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 729663413244969092) (lf 3178785) (lf 6936669407425293664276) (lf 729663413244969092)) (node (lf 88255274414894044026257412) (lf 1008900884195442732) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738356162593) (lf 8855401021365870575662) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040960235) (lf 666607512983814152) (lf 16040960235) (lf 16040960235))) (node (node (lf 81605370723245044522893318) (lf 3162479) (lf 7305703371390492999706) (lf 81605370723245044522893318)) (node (lf 103915728511141) (lf 6641530511643681980440) (lf 103915728511141) (lf 103915728511141)) (node (lf 1827023) (lf 9372063014101892137072) (lf 1827023) (lf 1827023)) (node (lf 13577380161132323209264) (lf 140746616209416) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 720660063086346376) (lf 864776899690758172) (lf 1153009474127855648) (lf 720660063086346376)) (node (lf 1482931) (lf 8486213928416270598172) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 98417028366350) (lf 6376087579) (lf 6376087579)) (node (lf 16980599019) (lf 6051252709085342334988) (lf 16980599019) (lf 16980599019))) (node (node (lf 52229017165851) (lf 1117024658312331376) (lf 846773493948710960) (lf 52229017165851)) (node (lf 1126004372998078618) (lf 9372026940224896368670) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690051105) (lf 13289021510) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889590849) (lf 1071938082556772366) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1220741) (lf 3309873) (lf 7305649324896429572116) (lf 1220741)) (node (lf 8412526040113757855876) (lf 1026919680751468596) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197630113) (lf 9298239976024551850036) (lf 141300197630113) (lf 141300197630113)) (node (lf 132507057873069) (lf 81372987424776) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10403094675) (lf 3187075) (lf 990876587396923418) (lf 10403094675)) (node (lf 1433647) (lf 9297870665461944008728) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 12013600776) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 8781541966586139164680) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 1008893187278503966) (lf 7305757420083579682852) (lf 1286173)) (node (lf 9002839869819446395028) (lf 8264925057125391384604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12839492372788973043740) (lf 130853897093134) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224768237) (lf 103363488743436) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 999903581619609750) (lf 963853892805378072) (lf 8117459208518689669180) (lf 999903581619609750)) (node (lf 68723570810925) (lf 8265096200508301541416) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345474209) (lf 1112511165563125808) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358772929) (lf 990879885126008846) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 84122371432583) (lf 3375425) (lf 8117459186528457113620) (lf 84122371432583)) (node (lf 57727649128485) (lf 1026926277821235264) (lf 57727649128485) (lf 57727649128485)) (node (lf 98531217821735768159698950) (lf 9150666030031676768320) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856897071) (lf 8191047997842755108872) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117108525703317) (lf 83572547936280) (lf 8707601881097975398432) (lf 117108525703317)) (node (lf 62126769446959) (lf 8264952076524132401176) (lf 62126769446959) (lf 62126769446959)) (node (lf 118211661586583) (lf 999873892053663752) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566517) (lf 9445804897225986129928) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384602653) (lf 1116987274916986924) (lf 11812012080) (lf 51131384602653)) (node (lf 2023575) (lf 8855401011470265925660) (lf 2023575) (lf 2023575)) (node (lf 1826911) (lf 1112485875318915098) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 7305757406889440149516) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10625756967207516225564) (lf 1080949682140479516) (lf 1062958370959196230) (lf 10625756967207516225564)) (node (lf 139101174472877) (lf 7084333445201925619756) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906676901) (lf 999920075568562268) (lf 15906676901) (lf 15906676901)) (node (lf 3416479) (lf 14764703758) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 3227925) (lf 120953259130894) (lf 548883)) (node (lf 8265006124671624741008) (lf 837761899331797032) (lf 9445804944504986124382) (lf 8265006124671624741008)) (node (lf 8523341855) (lf 8265096202707324796972) (lf 8523341855) (lf 8523341855)) (node (lf 8121032807) (lf 5903588682303826657288) (lf 8121032807) (lf 8121032807))) (node (node (lf 9887652997285959254020) (lf 3277151) (lf 8117288053041151606810) (lf 9887652997285959254020)) (node (lf 828759099802157192) (lf 1117019161089736806) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1925339) (lf 9150666047623862812768) (lf 1925339) (lf 1925339)) (node (lf 9372022478413690945710) (lf 8191093033839028895752) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7895918115861830975622) (lf 864774700667502616) (lf 891800694129475616) (lf 7895918115861830975622)) (node (lf 106114751733905) (lf 8855464059666025971736) (lf 106114751733905) (lf 106114751733905)) (node (lf 991317) (lf 1112497969007476748) (lf 991317) (lf 991317)) (node (lf 8658034793) (lf 9445399575458545303564) (lf 8658034793) (lf 8658034793))) (node (node (lf 121508719763613) (lf 1117009265149542484) (lf 130856648556636) (lf 121508719763613)) (node (lf 16711622825) (lf 8264916051025648255006) (lf 16711622825) (lf 16711622825)) (node (lf 122610245099679) (lf 135800424300576) (lf 122610245099679) (lf 122610245099679)) (node (lf 2105473) (lf 8781713105571002810380) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483101701) (lf 3326241) (lf 693635713455046676) (lf 2483101701)) (node (lf 99517413499043) (lf 837765197866680366) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862534689) (lf 9150620984139798331438) (lf 70922862534689) (lf 70922862534689)) (node (lf 16846282987) (lf 9126920200) (lf 16846282987) (lf 16846282987))) (node (node (lf 97317584773261) (lf 3309935) (lf 8707655920994969059354) (lf 97317584773261)) (node (lf 130304812916909) (lf 8264843990133075312664) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040845519) (lf 1112466082901360648) (lf 16040845519) (lf 16040845519)) (node (lf 16175194289) (lf 8191147077034557440008) (lf 16175194289) (lf 16175194289))) (node (node (lf 828750302635262088) (lf 1080949681804935196) (lf 108862657576996) (lf 828750302635262088)) (node (lf 1482805) (lf 6346436651858344083484) (lf 1482805) (lf 1482805)) (node (lf 16846135515) (lf 2023438) (lf 16846135515) (lf 16846135515)) (node (lf 17114816731) (lf 7305631306099873546252) (lf 17114816731) (lf 17114816731))) (node (node (lf 52228882915343) (lf 1135043453861691459) (lf 891809490222497840) (lf 52228882915343)) (node (lf 35738222026781) (lf 8264925063722461151272) (lf 35738222026781) (lf 35738222026781)) (node (lf 8657838173) (lf 14898937907) (lf 8657838173) (lf 8657838173)) (node (lf 70926620958785) (lf 792718200033984526) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1543626759) (lf 3424565) (lf 9932963860) (lf 1543626759)) (node (lf 6912598055) (lf 1135006071808557108) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595480224) (lf 9298167921729048674362) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139104396091621) (lf 8117233999950018412552) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 999883786651680794) (lf 7748434236364146507923)) (node (lf 61027123585039) (lf 8855193843688383250456) (lf 61027123585039) (lf 61027123585039)) (node (lf 6241820693) (lf 792708309194244104) (lf 6241820693) (lf 6241820693)) (node (lf 2056419) (lf 8707854069482969071624) (lf 2056419) (lf 2056419))) (node (node (lf 51129505521691) (lf 1134993976845107230) (lf 8117459195324550135844) (lf 51129505521691)) (node (lf 1564857) (lf 7896017197248293535772) (lf 1564857) (lf 1564857)) (node (lf 123709890977949) (lf 806234503185203220) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719085) (lf 9396092940) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 35736342749213) (lf 1116976280136253464) (lf 8707854098070271393852) (lf 35736342749213)) (node (lf 106115557187757) (lf 9150593959243499175976) (lf 106115557187757) (lf 106115557187757)) (node (lf 15504023779) (lf 1112497972228702268) (lf 15504023779) (lf 15504023779)) (node (lf 141304224686305) (lf 1071944679626637326) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 92919001391241) (lf 3547567) (lf 8781541973183208931348) (lf 92919001391241)) (node (lf 89464347826477860678582308) (lf 1135012668878323776) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 126457663250566) (lf 9372062987713613070400) (lf 126457663250566) (lf 126457663250566)) (node (lf 110621361578709332567834702) (lf 9445426594857286320136) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 6641530511650192507012) (lf 94567664803884) (lf 120957017227296) (lf 6641530511650192507012)) (node (lf 62126769446953) (lf 9150395792063801491480) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108003719927611542) (lf 1112518859460280328) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114389) (lf 792710503452491788) (lf 16712114389) (lf 16712114389))) (node (node (lf 51131384569869) (lf 1008901983371526190) (lf 108864268189756) (lf 51131384569869)) (node (lf 3825639465) (lf 9150593952646429409308) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701855) (lf 999897533902471194) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634747966) (lf 8781496932788888633356) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 106113677910173) (lf 774706006990356510) (lf 9445795924111591833670) (lf 106113677910173)) (node (lf 139100905971869) (lf 9150368781461153497132) (lf 139100905971869) (lf 139100905971869)) (node (lf 61029942616135) (lf 1112519964609069148) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211529) (lf 15972810766) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 1153043558988234766) (lf 1204357)) (node (lf 1017911383462019235) (lf 1080956279210246184) (lf 9445804952201567518828) (lf 1017911383462019235)) (node (lf 17114341567) (lf 9150593961442522431532) (lf 17114341567) (lf 17114341567)) (node (lf 8121032805) (lf 6936606350433440595976) (lf 8121032805) (lf 8121032805))) (node (node (lf 702640716170477700) (lf 3424615) (lf 7305649328194964455450) (lf 702640716170477700)) (node (lf 59926672416805) (lf 1144046256412147824) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 9372081019704308629600) (lf 1695823) (lf 1695823)) (node (lf 62129856946225) (lf 96766150443016) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1677893641) (lf 1116976279800709144) (lf 990879885931806752) (lf 1677893641)) (node (lf 7084346957107568115856) (lf 9372026936926361485336) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 794649) (lf 98415686778892) (lf 794649) (lf 794649)) (node (lf 1153058410315284664) (lf 6936669403027247153164) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121508719730829) (lf 1080981567642140758) (lf 130856782774366) (lf 121508719730829)) (node (lf 94905178124558541550665754) (lf 8855301933377975222302) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8265145767599913156766) (lf 806241101328810020) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841345) (lf 720657306387382286) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 6936696429023057936404) (lf 9463472261)) (node (lf 125906229469349) (lf 1026916382216585262) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691323553) (lf 8855274923874838855732) (lf 106115691323553) (lf 106115691323553)) (node (lf 68727060930605) (lf 999873890375286792) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10805715081) (lf 3482023) (lf 846761399320805402) (lf 10805715081)) (node (lf 130303739076749) (lf 6346391613663047041048) (lf 130303739076749) (lf 130303739076749)) (node (lf 16107962574) (lf 1112473779482869768) (lf 16107962574) (lf 16107962574)) (node (lf 17248952497) (lf 7305757404690416893960) (lf 17248952497) (lf 17248952497))) (node (node (lf 85232590957989897477251082) (lf 756691608145297438) (lf 129753378816036) (lf 85232590957989897477251082)) (node (lf 93091568025198314593337364) (lf 8486258964412544385052) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967070875) (lf 108863664209934) (lf 14967070875) (lf 14967070875)) (node (lf 9372081034554964132026) (lf 9445453618654073847820) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 105014166282395) (lf 702645114417414168) (lf 990888682024828976) (lf 105014166282395)) (node (lf 68723570860085) (lf 7084360464600666636328) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321437) (lf 15839158380) (lf 15101321437) (lf 15101321437)) (node (lf 141304359002353) (lf 1062934181702746126) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 11208302727) (lf 3408183) (lf 7305703368091958116372) (lf 11208302727)) (node (lf 15503532199) (lf 1035930178541109306) (lf 15503532199) (lf 15503532199)) (node (lf 15369674885) (lf 9150548936441364922432) (lf 15369674885) (lf 15369674885)) (node (lf 1135039063399416036) (lf 8781316786604770230280) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 83418980840616371656237074) (lf 3408255) (lf 1071941381092343834) (lf 83418980840616371656237074)) (node (lf 130854635831471) (lf 7822194189957278826520) (lf 130854635831471) (lf 130854635831471)) (node (lf 16443482325) (lf 891811141637423112) (lf 16443482325) (lf 16443482325)) (node (lf 1859763) (lf 8707863076682223829000) (lf 1859763) (lf 1859763))) (node (node (lf 33537051025421) (lf 864783496760524840) (lf 8707854084876131860516) (lf 33537051025421)) (node (lf 1564851) (lf 9297969746852769595420) (lf 1564851) (lf 1564851)) (node (lf 123709890928797) (lf 846775146168942612) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104664527069) (lf 6936768482219049484300) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 53330676293663) (lf 756690508969213980) (lf 990900776652734534) (lf 53330676293663)) (node (lf 139100906021045) (lf 8855464068462118993960) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504007331) (lf 990900781685899334) (lf 15504007331) (lf 15504007331)) (node (lf 141303956250817) (lf 846766893925957646) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 756688309476966532) (lf 3260747) (lf 8781641052375011262484) (lf 756688309476966532)) (node (lf 97318121824421) (lf 1008923973939626070) (lf 97318121824421) (lf 97318121824421)) (node (lf 581641) (lf 9150593983432754987092) (lf 581641) (lf 581641)) (node (lf 132507192090855) (lf 6936696422425988169736) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1237015) (lf 105562781081664) (lf 140748226822176) (lf 1237015)) (node (lf 11216124835161333661736) (lf 9150449835259330035736) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 712789) (lf 98415686041612) (lf 712789) (lf 712789)) (node (lf 16980549813) (lf 1152998479010840588) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506840682651) (lf 1008905281906409524) (lf 129754989428796) (lf 121506840682651)) (node (lf 4362543129) (lf 9150666010240467468316) (lf 4362543129) (lf 4362543129)) (node (lf 105784551419033653416149022) (lf 12013797408) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358985951) (lf 8707754992490189996044) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 106113677893785) (lf 864777999537930270) (lf 8781650099156684619868) (lf 106113677893785)) (node (lf 9298023808194401697948) (lf 8264952087519248678956) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 131407143526599) (lf 1071978769118249054) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244301) (lf 96764002959374) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3211535) (lf 990900775847247886) (lf 155653)) (node (lf 106113677861009) (lf 1080950781652107294) (lf 9445795936206219739228) (lf 106113677861009)) (node (lf 4362592315) (lf 7896071249239915102252) (lf 4362592315) (lf 4362592315)) (node (lf 1108016365720617126) (lf 140754065293416) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 221195) (lf 3195229) (lf 1062930883168501780) (lf 221195)) (node (lf 101716168319113) (lf 1080987065535823968) (lf 101716168319113) (lf 101716168319113)) (node (lf 647179) (lf 9371954913417183887446) (lf 647179) (lf 647179)) (node (lf 140203907735727) (lf 8707583853505326350344) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268893319) (lf 138548129915004) (lf 7305757417884556427296) (lf 10268893319)) (node (lf 106114751783057) (lf 8265105198911463276568) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510272537) (lf 1112477078286237708) (lf 6510272537) (lf 6510272537)) (node (lf 1040503) (lf 6936642381429482881036) (lf 1040503) (lf 1040503))) (node (node (lf 121506572230797) (lf 963875882702389312) (lf 13288407110) (lf 121506572230797)) (node (lf 12416622761) (lf 9372080982320913285148) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195679) (lf 891811143248035872) (lf 123710025195679) (lf 123710025195679)) (node (lf 140204578693311) (lf 9445723834631716569100) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 1204363) (lf 3326235) (lf 5903651739295679725588) (lf 1204363)) (node (lf 55528894341157) (lf 810742500590780460) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 9372062976718496792620) (lf 17114325167) (lf 17114325167)) (node (lf 8121032745) (lf 8707493781512778776584) (lf 8121032745) (lf 8121032745))) (node (node (lf 9961593097067773902854) (lf 3260781) (lf 129752707727386) (lf 9961593097067773902854)) (node (lf 59927477723173) (lf 6198808653873847435288) (lf 59927477723173) (lf 59927477723173)) (node (lf 6375989263) (lf 9372026979807314968678) (lf 6375989263) (lf 6375989263)) (node (lf 62129722695729) (lf 9127657480) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715094446217) (lf 774704907143184412) (lf 8781650066171335786528) (lf 101715094446217)) (node (lf 434227) (lf 7084261378811794538524) (lf 434227) (lf 434227)) (node (lf 6376104027) (lf 81371846574094) (lf 6376104027) (lf 6376104027)) (node (lf 8389615675) (lf 8707556834106585333772) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615890572) (lf 1117015862219309152) (lf 130857722298476) (lf 8117414157133615890572)) (node (lf 1126004373065261234) (lf 8855446048566051340318) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1843297) (lf 12013928496) (lf 1843297) (lf 1843297)) (node (lf 70927023611969) (lf 999880487445102606) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11074117765) (lf 3522857) (lf 8707583860102396117012) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 1144009972528431150) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197728417) (lf 8265105214304626065460) (lf 141300197728417) (lf 141300197728417)) (node (lf 13429788193594314358828) (lf 5682263782215928414216) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1543675923) (lf 3449251) (lf 8707755000186771390490) (lf 1543675923)) (node (lf 1062952877965025420) (lf 8264852997332330070040) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14430150867) (lf 738665109102297096) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 8191246156226359771144) (lf 2007267) (lf 2007267))) (node (node (lf 8043618172539944263818) (lf 864777999202385950) (lf 8191147092427720228900) (lf 8043618172539944263818)) (node (lf 6936804533563976614036) (lf 7084324429206577840156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12839492374438441861204) (lf 16576741390) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68726792364093) (lf 8707601870102859120652) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 855771900802187414) (lf 810731505474502680) (lf 8781650074967428808752) (lf 855771900802187414)) (node (lf 68723839311925) (lf 9150449844055423057960) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345490593) (lf 846775148047990832) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358969537) (lf 792721498568917006) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1122313) (lf 3522875) (lf 8117414150532183326740) (lf 1122313)) (node (lf 15503515783) (lf 954868683783176256) (lf 15503515783) (lf 15503515783)) (node (lf 15302557828) (lf 9371954901322555981888) (lf 15302557828) (lf 15302557828)) (node (lf 1957999) (lf 6936669400828223897608) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 3211649) (lf 90170691190816) (lf 117108525670547)) (node (lf 62125695688749) (lf 9297933715856727310360) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 990866692798906376) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 1152996279988322312) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129505521685) (lf 864785695783780396) (lf 108863462883376) (lf 51129505521685)) (node (lf 2023615) (lf 9150449837458353291292) (lf 2023615) (lf 2023615)) (node (lf 1135030266232520860) (lf 806232304564568090) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345131196) (lf 8707655913298387664908) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10625612834976808796184) (lf 963856091828633628) (lf 8707863110767084290118) (lf 10625612834976808796184)) (node (lf 106115557138589) (lf 9372026945722454507560) (lf 106115557138589) (lf 106115557138589)) (node (lf 15906676963) (lf 135802974437446) (lf 15906676963) (lf 15906676963)) (node (lf 9482770506746634698944) (lf 11811553294) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 548871) (lf 3326223) (lf 1071965570347876366) (lf 548871)) (node (lf 7084274890716363292816) (lf 774711504548495400) (lf 1153043558988316766) (lf 7084274890716363292816)) (node (lf 4228341807) (lf 9150449846254446313516) (lf 4228341807) (lf 4228341807)) (node (lf 57731273498665) (lf 630578715562180616) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1206980094170578948) (lf 3342685) (lf 9445804903823055896596) (lf 1206980094170578948)) (node (lf 792726454291169416) (lf 1117018061578109028) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1794255) (lf 9372062999808240975958) (lf 1794255) (lf 1794255)) (node (lf 8855513644349823500462) (lf 6936714436824497684488) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671546503) (lf 774702708119928856) (lf 8781496943784004911136) (lf 10671546503)) (node (lf 106114751766673) (lf 8486511163792654336024) (lf 106114751766673) (lf 106114751766673)) (node (lf 794709) (lf 846775145632071692) (lf 794709) (lf 794709)) (node (lf 2023655) (lf 666609717644263436) (lf 2023655) (lf 2023655))) (node (node (lf 121506840682645) (lf 1135012668542779456) (lf 122060555403356) (lf 121506840682645)) (node (lf 12953526425) (lf 8855193846986918133790) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862863) (lf 87967909961760) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445881521099733975230) (lf 1062926485121990668) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1089541) (lf 3211553) (lf 7305604288900155785236) (lf 1089541)) (node (lf 88255274414894044227608580) (lf 1116987275252531244) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738221944865) (lf 8486529190285791756334) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906726115) (lf 693629111150690312) (lf 15906726115) (lf 15906726115))) (node (node (lf 88520417976457) (lf 3211631) (lf 8117360110635189665818) (lf 88520417976457)) (node (lf 97318390243469) (lf 7084252369413516525592) (lf 97318390243469) (lf 97318390243469)) (node (lf 1958095) (lf 9372081028500401651824) (lf 1958095) (lf 1958095)) (node (lf 16175194349) (lf 6936768480020026228744) (lf 16175194349) (lf 16175194349))) (node (node (lf 828750302635278484) (lf 954848892238331932) (lf 9445795903220870905888) (lf 828750302635278484)) (node (lf 1532083) (lf 8855148809891132719132) (lf 1532083) (lf 1532083)) (node (lf 8255135771) (lf 135800423710734) (lf 8255135771) (lf 8255135771)) (node (lf 16980599003) (lf 87970325725196) (lf 16980599003) (lf 16980599003))) (node (node (lf 18144022421519) (lf 1135039056821846128) (lf 8707709976285125509168) (lf 18144022421519)) (node (lf 1548349) (lf 7084324435803647606824) (lf 1548349) (lf 1548349)) (node (lf 8657838175) (lf 16577511494) (lf 8657838175) (lf 8657838175)) (node (lf 70926889525313) (lf 1153002877057400846) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1351813) (lf 3326257) (lf 108861583835156) (lf 1351813)) (node (lf 1368103) (lf 1035926880006225972) (lf 1368103) (lf 1368103)) (node (lf 7121298999747529801888) (lf 8265006138411358617658) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104127639781) (lf 6493920521460625080328) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14161191059) (lf 3219847) (lf 8707854079378573721626) (lf 14161191059)) (node (lf 61027123601455) (lf 6346436649659320827928) (lf 61027123601455) (lf 61027123601455)) (node (lf 14430134419) (lf 16577003528) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 9445624753240890982408) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236565) (lf 1026907585788018718) (lf 8117414159328276348964) (lf 18143888236565)) (node (lf 9002857884217955877012) (lf 8855220867485170778140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12839492374438441811996) (lf 135805658841102) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224768221) (lf 108861046964236) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 999903581552459926) (lf 1008889889079164952) (lf 891816087292264508) (lf 999903581552459926)) (node (lf 68723570745373) (lf 8265105207707556298792) (lf 68723570745373) (lf 68723570745373)) (node (lf 17248821409) (lf 135801498042416) (lf 17248821409) (lf 17248821409)) (node (lf 141304224751857) (lf 999887084514967566) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 92918464454791) (lf 3408193) (lf 8191246162823429537812) (lf 92918464454791)) (node (lf 31338833158153) (lf 1035933477075992640) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023044231) (lf 9298239982621621616704) (lf 127008023044231) (lf 127008023044231)) (node (lf 69826572574767) (lf 693629116385280008) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108257235077) (lf 85771571781660) (lf 96767761055776) (lf 117108257235077)) (node (lf 35737416605737) (lf 8412526029114077249560) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976533143) (lf 98415418343432) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564533) (lf 693631310173945868) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537050976269) (lf 1135001673426501676) (lf 129754184122416) (lf 33537050976269)) (node (lf 9076653869361316282518) (lf 9150548916650155622428) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690034775) (lf 846775146571595802) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445872510601273245884) (lf 8117414146134136815628) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10625756967207516225560) (lf 1116978479159509020) (lf 1071965570348154950) (lf 10625756967207516225560)) (node (lf 139101174472861) (lf 8264925065921484406828) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547813) (lf 120958292394076) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 14898937870) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3277077) (lf 1071977664975962126) (lf 548899)) (node (lf 8265006124671490523280) (lf 864783497096069160) (lf 1071986461069115496) (lf 8265006124671490523280)) (node (lf 12953575611) (lf 9150539918246993887276) (lf 12953575611) (lf 12953575611)) (node (lf 7047274537) (lf 6051162634893771505672) (lf 7047274537) (lf 7047274537))) (node (node (lf 95117487743109) (lf 3318163) (lf 720660609754202138) (lf 95117487743109)) (node (lf 1417261) (lf 1144040758854008934) (lf 1417261) (lf 1417261)) (node (lf 1794187) (lf 9372026976508780085344) (lf 1794187) (lf 1794187)) (node (lf 1974385) (lf 8707601867903835865096) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 963853892469833752) (lf 8707755003485306273824) (lf 1253401)) (node (lf 132504104607913) (lf 9371972893730832941080) (lf 132504104607913) (lf 132504104607913)) (node (lf 696345) (lf 990890333708189708) (lf 696345) (lf 696345)) (node (lf 113643749955258445950943288) (lf 5903651734897633214476) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914386137229) (lf 1135023663659057236) (lf 140752253354076) (lf 103914386137229)) (node (lf 16711622809) (lf 7084333437505344225310) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612319) (lf 1071955128343183392) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023841401) (lf 9445795892225754628108) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 8781343814799604269076) (lf 1409392645)) (node (lf 125905692565667) (lf 864786795630952494) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862469153) (lf 9150666020136072118318) (lf 70922862469153) (lf 70922862469153)) (node (lf 1126030764565946594) (lf 792708304429236232) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10805715085) (lf 3375473) (lf 8781442897289941483546) (lf 10805715085)) (node (lf 130304007577741) (lf 8855139800492854706200) (lf 130304007577741) (lf 130304007577741)) (node (lf 16175079631) (lf 98415417606152) (lf 16175079631) (lf 16175079631)) (node (lf 17248952557) (lf 792708308187611144) (lf 17248952557) (lf 17248952557))) (node (node (lf 1269787) (lf 1116978478823964700) (lf 120957285662756) (lf 1269787)) (node (lf 31339638464533) (lf 6420223628153316507676) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832853147) (lf 135801497583630) (lf 14832853147) (lf 14832853147)) (node (lf 17114816699) (lf 8117288045344570212364) (lf 17114816699) (lf 17114816699))) (node (node (lf 86441664369572614550765582) (lf 1144050654123114616) (lf 8707755012281399296048) (lf 86441664369572614550765582)) (node (lf 68723839311931) (lf 8486285992607378423848) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321697) (lf 14899142750) (lf 6510321697) (lf 6510321697)) (node (lf 116061638510497148659695712) (lf 846761396367736846) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 2617368583) (lf 3473717) (lf 129752305074196) (lf 2617368583)) (node (lf 11342766243) (lf 1144013271063314484) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933327044768) (lf 9298239979323086733370) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132507057823917) (lf 8191020976244990836744) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1220629) (lf 3539325) (lf 8707863086577828479002) (lf 1220629)) (node (lf 131403519221927) (lf 9371702677753190219800) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832804051) (lf 1112485874110955528) (lf 14832804051) (lf 14832804051)) (node (lf 2056403) (lf 8781641045777941495816) (lf 2056403) (lf 2056403))) (node (node (lf 15944730714125) (lf 1144001176099864606) (lf 8191246171619522560036) (lf 15944730714125)) (node (lf 1515687) (lf 8486313007608072929308) (lf 1515687) (lf 1515687)) (node (lf 121510733455517) (lf 12013699092) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224653533) (lf 129751768203276) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 53328528793629) (lf 1134990678645768216) (lf 8781641074365243818044) (lf 53328528793629)) (node (lf 106115557187741) (lf 9298167911833444024360) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772459235) (lf 990895284127760444) (lf 15772459235) (lf 15772459235)) (node (lf 141304224686273) (lf 1153009474127265806) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 6198790635083801870468) (lf 3162439) (lf 9445624759837960749076) (lf 6198790635083801870468)) (node (lf 89464347826474012186542088) (lf 1144019868133081152) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 126458200121478) (lf 9372081002112122585152) (lf 126458200121478) (lf 126458200121478)) (node (lf 110620845065368920025317422) (lf 6051252706886319079432) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822122132367603810436) (lf 95667176431662) (lf 10738270240) (lf 7822122132367603810436)) (node (lf 11215908654132681343016) (lf 9371756720948718764056) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1108007568553853078) (lf 1071955126732570632) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114357) (lf 846753699786244108) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521223397525) (lf 1080959577409585198) (lf 120958896275516) (lf 88521223397525)) (node (lf 3825639449) (lf 9298167905236374257692) (lf 3825639449) (lf 3825639449)) (node (lf 69825364451359) (lf 98416626303002) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457138711704186634616894) (lf 8117459182130410602508) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88521357598865) (lf 783713206245113886) (lf 9445804931310846591046) (lf 88521357598865)) (node (lf 139100905906333) (lf 6862999537914772619308) (lf 139100905906333) (lf 139100905906333)) (node (lf 61029808136231) (lf 1153042462899437660) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227913) (lf 17180917774) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 129749620686862) (lf 1335429)) (node (lf 1351717) (lf 1116985076229275688) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 9298167914032467279916) (lf 12819325103) (lf 12819325103)) (node (lf 7047258153) (lf 7305541231908302716936) (lf 7047258153) (lf 7047258153))) (node (node (lf 774698310208405636) (lf 3457383) (lf 96767358402586) (lf 774698310208405636)) (node (lf 33538393350157) (lf 1135043455203901560) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989319) (lf 8855473108646722584676) (lf 6375989319) (lf 6375989319)) (node (lf 70926084202601) (lf 103363220307976) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 2214797321) (lf 1134990678310223896) (lf 8707854082677108604960) (lf 2214797321)) (node (lf 8855301943827497320616) (lf 9372062965723380514840) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120967193) (lf 135799082123276) (lf 8120967193) (lf 8120967193)) (node (lf 136905708437688) (lf 7305604284502109274124) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6936696433977169445004) (lf 1117010364661170262) (lf 140752387571806) (lf 6936696433977169445004)) (node (lf 105016045559963) (lf 8486466131094915432478) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161194654) (lf 1112497970618089508) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023808625) (lf 9932275726) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 7305631310497920057364) (lf 10000343173)) (node (lf 125905424130181) (lf 1035923581471342638) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197744817) (lf 9297996781644673400884) (lf 141300197744817) (lf 141300197744817)) (node (lf 13429788193594314408036) (lf 74773770125320) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11879456905) (lf 3252619) (lf 8781496940485470027802) (lf 11879456905)) (node (lf 130304812884109) (lf 6641539518842936737816) (lf 130304812884109) (lf 130304812884109)) (node (lf 15034073232) (lf 720650710592782344) (lf 15034073232) (lf 15034073232)) (node (lf 1153054011731837104) (lf 8117414143935113560072) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 85232590957988797898440714) (lf 774706006654812190) (lf 130852890460196) (lf 85232590957988797898440714)) (node (lf 93091568007182266614972436) (lf 8855193845887406506012) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698569883) (lf 135802974158862) (lf 14698569883) (lf 14698569883)) (node (lf 2072701) (lf 90169349013516) (lf 2072701) (lf 2072701))) (node (node (lf 122606352326811) (lf 711652313672171544) (lf 8707854091473201627184) (lf 122606352326811)) (node (lf 33539064438813) (lf 9297969753449839362088) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345490653) (lf 16577822828) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304359002337) (lf 1071941381091704846) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 8117360107336654782484) (lf 13355786375)) (node (lf 11745419427) (lf 1080966174814896186) (lf 11745419427) (lf 11745419427)) (node (lf 1867988) (lf 9371909865326282195008) (lf 1867988) (lf 1867988)) (node (lf 1080994218402152620) (lf 9445399573259522048008) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 83418980840616371454885892) (lf 3441023) (lf 1153006175592972314) (lf 83418980840616371454885892)) (node (lf 1071961176731410598) (lf 8264916047727113371672) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832803989) (lf 891787500996575240) (lf 14832803989) (lf 14832803989)) (node (lf 1728691) (lf 8781650052977196253192) (lf 1728691) (lf 1728691))) (node (node (lf 51129237069837) (lf 1008898684836642856) (lf 8781641061171104284708) (lf 51129237069837)) (node (lf 1466535) (lf 7084387479601361141788) (lf 1466535) (lf 1466535)) (node (lf 139103322218653) (lf 990890334245060628) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527037) (lf 7305703363693911605260) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 35736342732825) (lf 774704907478728732) (lf 8707854103567829532742) (lf 35736342732825)) (node (lf 103916399599773) (lf 9150611973642008690728) (lf 103916399599773) (lf 103916399599773)) (node (lf 15772442787) (lf 1112510067527876678) (lf 15772442787) (lf 15772442787)) (node (lf 141303956119745) (lf 891802890870751246) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 756688309946753158) (lf 3293515) (lf 9445723839029763080212) (lf 756688309946753158)) (node (lf 92919941079177) (lf 1035945571703898198) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047012361) (lf 9150666041026793046100) (lf 7047012361) (lf 7047012361)) (node (lf 140203907735787) (lf 7305631303900850290696) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080579607) (lf 116557897359444) (lf 7305703374689027883040) (lf 2080579607)) (node (lf 97318524526761) (lf 7896161310237346398232) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120885333) (lf 806225706555179020) (lf 8120885333) (lf 8120885333)) (node (lf 16443547861) (lf 5682263784414951669772) (lf 16443547861) (lf 16443547861))) (node (node (lf 86322065875085) (lf 864793392365174842) (lf 130854501072956) (lf 86322065875085)) (node (lf 8120705081) (lf 9298239962830412316700) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664121374) (lf 16577200160) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358985919) (lf 8781541968785162420236) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 123705863938201) (lf 954849992085504030) (lf 1062970465587101788) (lf 123705863938201)) (node (lf 9298023808194401632412) (lf 9297969755648862617644) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407143297191) (lf 1153043562411065438) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260685) (lf 1062946276330831886) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 548869) (lf 3244303) (lf 999907975236206606) (lf 548869)) (node (lf 123705863905425) (lf 1116979578671136798) (lf 9445804943405474496604) (lf 123705863905425)) (node (lf 4362592303) (lf 8265006130714777223212) (lf 4362592303) (lf 4362592303)) (node (lf 9076870067985174806694) (lf 1071986465699643500) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155211) (lf 3244381) (lf 1071938082557460500) (lf 1155211)) (node (lf 101716705222793) (lf 1117015862554853472) (lf 101716705222793) (lf 101716705222793)) (node (lf 876611) (lf 8855473100950141190230) (lf 876611) (lf 876611)) (node (lf 140203773485287) (lf 8781370829800298774536) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14429659287) (lf 139647641542782) (lf 8117414157129253093408) (lf 14429659287)) (node (lf 106114751766697) (lf 8855401009271242670104) (lf 106114751766697) (lf 106114751766697)) (node (lf 991319) (lf 12013633548) (lf 991319) (lf 991319)) (node (lf 974951) (lf 7305577262904345001996) (lf 974951) (lf 974951))) (node (node (lf 121508719730843) (lf 1008911878976176192) (lf 129755660517446) (lf 121508719730843)) (node (lf 12416622745) (lf 6420223629252828135454) (lf 12416622745) (lf 12416622745)) (node (lf 123710025162959) (lf 990890335050367008) (lf 123710025162959) (lf 123710025162959)) (node (lf 140203773386943) (lf 999876090070286348) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335435) (lf 3440927) (lf 84672327663636) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 864785696119324716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 9372080991117006307372) (lf 17114325151) (lf 17114325151)) (node (lf 1925227) (lf 8781280757807751200776) (lf 1925227) (lf 1925227))) (node (node (lf 9961593105863866925062) (lf 3309933) (lf 130852219371546) (lf 9961593105863866925062)) (node (lf 59926403915789) (lf 6346382606463792283672) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731087) (lf 9298276032309361573990) (lf 7449731087) (lf 7449731087)) (node (lf 70926084186161) (lf 129751499767816) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 101715631349897) (lf 783712106397941788) (lf 1062937480238268448) (lf 101715631349897)) (node (lf 483379) (lf 7895918118056491204636) (lf 483379) (lf 483379)) (node (lf 8255152219) (lf 135799618306062) (lf 8255152219) (lf 8255152219)) (node (lf 8523833403) (lf 8781343810401557757964) (lf 8523833403) (lf 8523833403))) (node (node (lf 1302559) (lf 1135030260728823904) (lf 140753327095916) (lf 1302559)) (node (lf 9224227824150620029082) (lf 9150593953745941037086) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338141) (lf 16577331248) (lf 6510338141) (lf 6510338141)) (node (lf 70926889590897) (lf 81370839941134) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1155205) (lf 3178801) (lf 8781370836397368541204) (lf 1155205)) (node (lf 8412526037914533249156) (lf 837768496401563700) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115288670369) (lf 9298167918430513791028) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507057873125) (lf 5903624711100845686792) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1812111379) (lf 3473785) (lf 8781541976481743814682) (lf 1812111379)) (node (lf 1062952877763625100) (lf 8855148807692109463576) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698586323) (lf 806234502379896840) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 891787499989942280) (lf 2007251) (lf 2007251))) (node (node (lf 8043618171440365453450) (lf 954849991749959710) (lf 8707655926492527198244) (lf 8043618171440365453450)) (node (lf 9002857885867424759972) (lf 8264916049926136627228) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839366271999406669852) (lf 129754385448974) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672658419772) (lf 8781388846397831544844) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 999887088878043286) (lf 837753103238774808) (lf 1062946276331290672) (lf 999887088878043286)) (node (lf 68723839311917) (lf 9298023796645367906344) (lf 68723839311917) (lf 68723839311917)) (node (lf 17248821469) (lf 1112497971423395888) (lf 17248821469) (lf 17248821469)) (node (lf 141304358904033) (lf 846764694902669326) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2751668233) (lf 3309885) (lf 846758100785922068) (lf 2751668233)) (node (lf 1384489) (lf 963875883037933632) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 9150620994035402981440) (lf 1630279) (lf 1630279)) (node (lf 69826572574827) (lf 7305604282303086018568) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 86321931657349) (lf 3309953) (lf 6936714450018637217824) (lf 86321931657349)) (node (lf 35737416622121) (lf 9371720692151699734552) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376054855) (lf 999873890375589896) (lf 6376054855) (lf 6376054855)) (node (lf 8121131061) (lf 8781713103371979554824) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477261) (lf 1008900883859898412) (lf 120958090969136) (lf 33537319477261)) (node (lf 1368215) (lf 9298023790048298139676) (lf 1368215) (lf 1368215)) (node (lf 1135028616763703452) (lf 12013748250) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872513900345000124) (lf 8781442889593360089100) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10625756950164884652056) (lf 1008892088102420508) (lf 8781650087062056714310) (lf 10625756950164884652056)) (node (lf 139101174472885) (lf 9298275998224501112872) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789605) (lf 1062958375723958342) (lf 15369789605) (lf 15369789605)) (node (lf 9482770504547611443392) (lf 12616957966) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 1153030364848504846) (lf 155659)) (node (lf 8265006124671624773784) (lf 783718703803252776) (lf 8781713150650979549278) (lf 8265006124671624773784)) (node (lf 8523341883) (lf 9298023798844391161900) (lf 8523341883) (lf 8523341883)) (node (lf 7584161895) (lf 5460866824533992112136) (lf 7584161895) (lf 7584161895))) (node (node (lf 1206988890263601156) (lf 3162463) (lf 87971265249306) (lf 1206988890263601156)) (node (lf 828755251310133384) (lf 1135032460087623780) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925327) (lf 9372081014206750490710) (lf 1925327) (lf 1925327)) (node (lf 9372026984762365821102) (lf 7305649318299359805448) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429708439) (lf 783709907374686232) (lf 8117459193125526880288) (lf 14429708439)) (node (lf 132504104607917) (lf 8855446045267516456984) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120967253) (lf 1112492471449255948) (lf 8120967253) (lf 8120967253)) (node (lf 2023639) (lf 8707529812508821061644) (lf 2023639) (lf 2023639))) (node (node (lf 103914654638221) (lf 1144019867797536832) (lf 14764802140) (lf 103914654638221)) (node (lf 16711688377) (lf 6420241643651337650206) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862815) (lf 98417028956192) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881518900173848766) (lf 1071933684510949388) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 872488965) (lf 3277089) (lf 8117261028144852451348) (lf 872488965)) (node (lf 99517145063587) (lf 1135001673762045996) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862567473) (lf 9150611976940543574062) (lf 70922862567473) (lf 70922862567473)) (node (lf 16846266603) (lf 720650709317566472) (lf 16846266603) (lf 16846266603))) (node (node (lf 97316510998665) (lf 3260783) (lf 8191147086930162090010) (lf 97316510998665)) (node (lf 130304007577765) (lf 7822122132363240767512) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972615) (lf 9372081032898448162936) (lf 14966972615) (lf 14966972615)) (node (lf 132507192107185) (lf 7305703361494888349704) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 828746454143238280) (lf 963856091493089308) (lf 96768029491236) (lf 828746454143238280)) (node (lf 1466531) (lf 9150296715071022415900) (lf 1466531) (lf 1466531)) (node (lf 14967087323) (lf 98417296834574) (lf 14967087323) (lf 14967087323)) (node (lf 16980598971) (lf 6493974566855176880140) (lf 16980598971) (lf 16980598971))) (node (node (lf 34636831121423) (lf 1144046256076603504) (lf 8117459201921619902512) (lf 34636831121423)) (node (lf 35738222026805) (lf 6641611585233067819048) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338081) (lf 14765416540) (lf 6510338081) (lf 6510338081)) (node (lf 70926889394241) (lf 738675003700232206) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1105927) (lf 3375413) (lf 120956211920916) (lf 1105927)) (node (lf 3154452519) (lf 1080962876280012852) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545776) (lf 8855301948771138011194) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307900350637) (lf 6936642379230459625480) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10403111059) (lf 3375485) (lf 8781641055673546145818) (lf 10403111059)) (node (lf 61026184060943) (lf 6641584554839210524696) (lf 61026184060943) (lf 61026184060943)) (node (lf 981902380739747986) (lf 792708304630841352) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2023635) (lf 8191345235418162102280) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 1080950781316562974) (lf 8707709969688055742500) (lf 18143888236557)) (node (lf 93696104730989123072213014) (lf 6862999529118679597084) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709890978005) (lf 140749501890574) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067180221) (lf 120955675049996) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1318945) (lf 1035911486843437080) (lf 8781541995173441486908) (lf 1318945)) (node (lf 95509714830349899919622172) (lf 8412724196293774934056) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1153045214564941984) (lf 1112518862144634928) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224751841) (lf 87967909806094) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 92919001325703) (lf 3440961) (lf 891794097059708948) (lf 92919001325703)) (node (lf 57727112224777) (lf 1080969473349779520) (lf 57727112224777) (lf 57727112224777)) (node (lf 126458200178887) (lf 9372026958916594040896) (lf 126458200178887) (lf 126458200178887)) (node (lf 69826438324327) (lf 8707556831907562078216) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117110136316053) (lf 86871083409438) (lf 103364830920736) (lf 117110136316053)) (node (lf 62125695672361) (lf 8486313005409049673752) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568553951430) (lf 135798813687816) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980582645) (lf 720652908340822028) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129237020685) (lf 837765197531136046) (lf 130853695766576) (lf 51129237020685)) (node (lf 1515577) (lf 9371909845535072895004) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 990890334647713818) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089087) (lf 846753702739410956) (lf 2089087) (lf 2089087))) (node (node (lf 10625756967207516209176) (lf 1134992877669023772) (lf 1153030364848783430) (lf 10625756967207516209176)) (node (lf 103915996946589) (lf 8486285994806401679404) (lf 103915996946589) (lf 103915996946589)) (node (lf 1099008066820260004) (lf 1062970470351863900) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3383707) (lf 851982) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 122052770775054) (lf 1106053)) (node (lf 11208532131) (lf 1026913083681701928) (lf 1153051255569743976) (lf 11208532131)) (node (lf 12953575599) (lf 8265105209906579554348) (lf 12953575599) (lf 12953575599)) (node (lf 66528037642341) (lf 76974940848136) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 95118293082253) (lf 3342687) (lf 90170288537626) (lf 95118293082253)) (node (lf 33538393350181) (lf 1117024658647875696) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925259) (lf 9298276029010826690656) (lf 1925259) (lf 1925259)) (node (lf 62129856946281) (lf 8781388844198808289288) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 18143619751945) (lf 1008889888743620632) (lf 8781541979780278698016) (lf 18143619751945)) (node (lf 132503030800529) (lf 9150666008041444212760) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120868889) (lf 1112510063635562508) (lf 8120868889) (lf 8120868889)) (node (lf 140754200477940) (lf 84671790792716) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 121506572181645) (lf 1008923973604081750) (lf 14899019870) (lf 121506572181645)) (node (lf 1531963) (lf 8855220868584682405918) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 1153019921635999776) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841393) (lf 9445804899425009385484) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 9445426601454356086804) (lf 2483134469)) (node (lf 99517413531813) (lf 963865987433283630) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268288241712) (lf 7084387492795500675124) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1941613) (lf 846751500762988552) (lf 1941613) (lf 1941613))) (node (node (lf 11879456909) (lf 3441009) (lf 7305757414586021543962) (lf 11879456909)) (node (lf 103915460010125) (lf 9150287705672744402968) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101190289) (lf 806225706286743560) (lf 15101190289) (lf 15101190289)) (node (lf 141303419347121) (lf 8707655911099364409352) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 85231410240267290920763402) (lf 1134992877333479452) (lf 122056797306916) (lf 85231410240267290920763402)) (node (lf 33538661720085) (lf 7084306414808068325404) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967070931) (lf 103366105989134) (lf 14967070931) (lf 14967070931)) (node (lf 16846250171) (lf 8191075021639542636556) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572064459407374) (lf 1144050653250650179) (lf 8781541988576371720240) (lf 86441664369572064459407374)) (node (lf 33539064504365) (lf 9150368779262130241576) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010313249) (lf 1466472) (lf 70925010313249) (lf 70925010313249)) (node (lf 116061638501487749844697152) (lf 891797393312530446) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 4764852231) (lf 3522869) (lf 130851816718356) (lf 4764852231)) (node (lf 11745435815) (lf 864793392700719162) (lf 11745435815) (lf 11745435815)) (node (lf 9445602263833815416992) (lf 8265105220901695832128) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139104396091565) (lf 666607518621007880) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 83417800140907063963435012) (lf 3359103) (lf 8781650062872800903194) (lf 83417800140907063963435012)) (node (lf 104465417232550) (lf 6420241640352802766872) (lf 104465417232550) (lf 104465417232550)) (node (lf 121510330785941) (lf 846775145363636232) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056371) (lf 9445723832432693313544) (lf 2056371) (lf 2056371))) (node (node (lf 33537051025429) (lf 774711504212951080) (lf 8781541981979301953572) (lf 33537051025429)) (node (lf 1515671) (lf 8855247889082935050268) (lf 1515671) (lf 1515671)) (node (lf 139103053766813) (lf 16577101844) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653501) (lf 130851279847436) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 35736342749209) (lf 1143997877900525592) (lf 1071960072790016060) (lf 35736342749209)) (node (lf 139101174472891) (lf 9371954888128416448552) (lf 139101174472891) (lf 139101174472891)) (node (lf 15369789603) (lf 1112510066856788028) (lf 15369789603) (lf 15369789603)) (node (lf 141304224555201) (lf 11006148622) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 684626317392527492) (lf 3162443) (lf 990873288862040084) (lf 684626317392527492)) (node (lf 89464347826477860678582280) (lf 1008922874427998292) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1035945575865442438) (lf 8265105231896812109908) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 110621361578709332567638062) (lf 87970057289736) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7822230218758660702340) (lf 98965711314996) (lf 129753110380576) (lf 7822230218758660702340)) (node (lf 11216124826914795126824) (lf 8265006119719660945432) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9076798001593970114710) (lf 1112519958971924488) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 891789696731037708) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521223397517) (lf 1116988374428614702) (lf 122058407919676) (lf 88521223397517)) (node (lf 8120639541) (lf 9371954881531346681884) (lf 8120639541) (lf 8120639541)) (node (lf 69825364418591) (lf 1062947928685772826) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457101795695841518534718) (lf 8191246158425383026700) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 106113677910169) (lf 810734804009386014) (lf 999920070535397468) (lf 106113677910169)) (node (lf 7084401006900703232156) (lf 7084360466799689891884) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 108203214782563847118798886) (lf 1153057309057876060) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178765) (lf 891809487940616206) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3244315) (lf 130849266532366) (lf 1138823)) (node (lf 29140078370853) (lf 1134999474738790440) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325087) (lf 9371981911925203976236) (lf 12819325087) (lf 12819325087)) (node (lf 8121098345) (lf 8117197971152999383048) (lf 8121098345) (lf 8121098345))) (node (node (lf 774704907479523466) (lf 3178861) (lf 103364428267546) (lf 774704907479523466)) (node (lf 59927477755949) (lf 1144050654458658936) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449731143) (lf 9150621013826612281444) (lf 7449731143) (lf 7449731143)) (node (lf 62129856913457) (lf 108860778528776) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84122774184073) (lf 1143997877564981272) (lf 8781641058972081029152) (lf 84122774184073)) (node (lf 8855301943827497320592) (lf 6198817663272125448220) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 991257) (lf 1071955127001006092) (lf 991257) (lf 991257)) (node (lf 140754200477880) (lf 8117261023746805940236) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 8117288054694580748428) (lf 1135024763170685014) (lf 15838576744) (lf 8117288054694580748428)) (node (lf 138001528627387) (lf 8855401012569777553438) (lf 138001528627387) (lf 138001528627387)) (node (lf 9371954918371161129118) (lf 990882084149420068) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023808609) (lf 792714901499052046) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11074084997) (lf 3375401) (lf 8117288049742616723476) (lf 11074084997)) (node (lf 125906229502117) (lf 1080959577745129518) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171377) (lf 8265006135112823734324) (lf 106115557171377) (lf 106115557171377)) (node (lf 13429734148749317144620) (lf 1062924286097997832) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11879587985) (lf 3375481) (lf 8117459189826991996954) (lf 11879587985)) (node (lf 846773498580074636) (lf 6862900447727854010392) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16107815056) (lf 806232303356608520) (lf 16107815056) (lf 16107815056)) (node (lf 1007733) (lf 846751503716155400) (lf 1007733) (lf 1007733))) (node (node (lf 102815008792731) (lf 783713205909569566) (lf 6936768495413189017636) (lf 102815008792731)) (node (lf 103916265447589) (lf 9150341751067296202780) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846119067) (lf 120958292295694) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492573) (lf 6493992581253686394892) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122608365609119) (lf 756688309945958424) (lf 8781641067768174051376) (lf 122608365609119)) (node (lf 68723570860077) (lf 7084387486198430908456) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025212065) (lf 15973376110) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304359002305) (lf 1153006175592333326) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13355901063) (lf 3473719) (lf 8191147083631627206676) (lf 13355901063)) (node (lf 15503515811) (lf 1116994971833925690) (lf 15503515811) (lf 15503515811)) (node (lf 1736836) (lf 8855446067257749012544) (lf 1736836) (lf 1736836)) (node (lf 1135039063399415980) (lf 6051225685288554807304) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 83418980840616371656237060) (lf 3473791) (lf 8781713113267584204826) (lf 83418980840616371656237060)) (node (lf 130854635823270) (lf 8412490000317058220056) (lf 130854635823270) (lf 130854635823270)) (node (lf 134705007206549) (lf 1112497968739041288) (lf 134705007206549) (lf 134705007206549)) (node (lf 9224480056518695862450) (lf 9445732839631948070920) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51131384569883) (lf 1080956278874701864) (lf 8781650068370359042084) (lf 51131384569883)) (node (lf 1466519) (lf 9297996768450533867548) (lf 1466519) (lf 1466519)) (node (lf 139103053717661) (lf 999897533499818004) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664395965) (lf 8117360102938608271372) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 53328528777241) (lf 783712106733486108) (lf 8781641079862801956934) (lf 53328528777241)) (node (lf 139100906021037) (lf 8855473075661373751336) (lf 139100906021037) (lf 139100906021037)) (node (lf 1053968771944571042) (lf 999907980940656710) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 141303419248833) (lf 999889283538255886) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 756688309946753156) (lf 3342667) (lf 999880488116797460) (lf 756688309946753156)) (node (lf 97318121824393) (lf 1080981567977685078) (lf 97318121824393) (lf 97318121824393)) (node (lf 860169) (lf 8486511197877514797142) (lf 860169) (lf 860169)) (node (lf 132507192090799) (lf 8117288043145546956808) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2080563219) (lf 117657408987222) (lf 8117360113933724549152) (lf 2080563219)) (node (lf 106114751783085) (lf 8265096191712208519192) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167513) (lf 806229005090111500) (lf 5839167513) (lf 5839167513)) (node (lf 16443547829) (lf 5903624713299868942348) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914386186389) (lf 1008908580441292858) (lf 140750105870396) (lf 103914386186389)) (node (lf 8120639529) (lf 9372026939125384740892) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424395685918) (lf 806241101060374560) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304358887647) (lf 9445624755439914237964) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 106113677893777) (lf 963857191340261406) (lf 1071977664976060508) (lf 106113677893777)) (node (lf 9298010295745849426076) (lf 7084387488397454164012) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1108016365720846534) (lf 129754385449064) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3293453) (lf 1071953475719790606) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155655) (lf 3260687) (lf 108858631045134) (lf 155655)) (node (lf 123708011454617) (lf 1134993977180651550) (lf 1062971565098729566) (lf 123708011454617)) (node (lf 4362592287) (lf 8486367059599694495788) (lf 4362592287) (lf 4362592287)) (node (lf 62129454243941) (lf 1112519965682810988) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1269899) (lf 3277149) (lf 1153002877058088980) (lf 1269899)) (node (lf 6789194545579406164104) (lf 1135030261064368224) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 876635) (lf 9150666042126304673878) (lf 876635) (lf 876635)) (node (lf 9372026984762366017742) (lf 90169080578056) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671546515) (lf 702645114081869848) (lf 846764697855688736) (lf 10671546515)) (node (lf 97318390276241) (lf 9150548914451132366872) (lf 97318390276241) (lf 97318390276241)) (node (lf 712729) (lf 16577036300) (lf 712729) (lf 712729)) (node (lf 2040055) (lf 8117234002149041668108) (lf 2040055) (lf 2040055))) (node (node (lf 88521223348365) (lf 1080969473014235200) (lf 130855172161606) (lf 88521223348365)) (node (lf 16711622837) (lf 7084306415907579953182) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862871) (lf 1112510064977739808) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099734106334) (lf 8707863078881247084556) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335443) (lf 3490079) (lf 6493947549655459119124) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 963864887921655852) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 8265105211006091182126) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 9445363544462503018504) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961593105864873598986) (lf 3342701) (lf 140747824168986) (lf 9961593105864873598986)) (node (lf 59927477723149) (lf 6420169582758764707864) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695943) (lf 9298276037806919712880) (lf 1695943) (lf 1695943)) (node (lf 70926084153393) (lf 130851011411976) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 6789122479188201341064) (lf 837755301926486044) (lf 1071944679627227168) (lf 6789122479188201341064)) (node (lf 417811) (lf 8264852999531353325596) (lf 417811) (lf 417811)) (node (lf 6241869851) (lf 98416625664014) (lf 6241869851) (lf 6241869851)) (node (lf 17114833147) (lf 9445426597056309575692) (lf 17114833147) (lf 17114833147))) (node (node (lf 18144022454287) (lf 1144037459983581280) (lf 140753461313646) (lf 18144022454287)) (node (lf 1126003273486450842) (lf 9150666011339979096094) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010329693) (lf 12617932860) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889590881) (lf 1062930883167813646) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11074183301) (lf 3211569) (lf 90169885884436) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 864790094165835828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197695665) (lf 9150666023434607001652) (lf 141300197695665) (lf 141300197695665)) (node (lf 139104396091627) (lf 6051198663690790535176) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10134659219) (lf 3539321) (lf 9445624763136495632410) (lf 10134659219)) (node (lf 8707709976289488437388) (lf 9150296712871999160344) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916691) (lf 738665113665699848) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 8707754990291166740488) (lf 2007219) (lf 2007219))) (node (node (lf 8043618172539877081226) (lf 963857191004717086) (lf 8781442902787499622436) (lf 8043618172539877081226)) (node (lf 9002857885867424759956) (lf 7084333436405832597532) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12839492374438441861148) (lf 135805524606990) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672658288700) (lf 96766418878476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999903581619609754) (lf 864774701003046936) (lf 1071953475720249392) (lf 999903581619609754)) (node (lf 68723839311901) (lf 9371810772940340330536) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101304993) (lf 1112510066051481648) (lf 15101304993) (lf 15101304993)) (node (lf 141304358904001) (lf 891800691847462926) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 9740061028098481635332) (lf 3350935) (lf 8781496937186935144468) (lf 9740061028098481635332)) (node (lf 26940786647049) (lf 1008911879311720512) (lf 26940786647049) (lf 26940786647049)) (node (lf 6912925767) (lf 9298194946625347829824) (lf 6912925767) (lf 6912925767)) (node (lf 69826572574823) (lf 8117261021547782684680) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516339658901) (lf 83572548526104) (lf 7305649331493499338784) (lf 99516339658901)) (node (lf 62125695688745) (lf 7084333434206809341976) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976631495) (lf 999897532694511624) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566565) (lf 9445795890026731372552) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129505521677) (lf 1080958477897957420) (lf 122057602613296) (lf 51129505521677)) (node (lf 2023591) (lf 8265105201110486532124) (lf 2023591) (lf 2023591)) (node (lf 1135030266232471708) (lf 806241100657721370) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445872513899808129212) (lf 9445525676248111906828) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 87046201075363972919820312) (lf 1035913685866692636) (lf 9445732873716808532038) (lf 87046201075363972919820312)) (node (lf 106115557073053) (lf 9372080988917983051816) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443613413) (lf 1112519963132674118) (lf 16443613413) (lf 16443613413)) (node (lf 9482761497348356702400) (lf 13288128526) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 286739) (lf 3195157) (lf 999920069864292366) (lf 286739)) (node (lf 8265006124671624773776) (lf 810740301567524904) (lf 9445795937305731367006) (lf 8265006124671624773776)) (node (lf 8523341871) (lf 9371810775139363586092) (lf 8523341871) (lf 8523341871)) (node (lf 62129454243881) (lf 5682227753418909384712) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1206988891270258698) (lf 3211615) (lf 6936696432321592819738) (lf 1206988891270258698)) (node (lf 828759099802173576) (lf 1144039659342381156) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1695883) (lf 9150621011627589025888) (lf 1695883) (lf 1695883)) (node (lf 9372026984762097385646) (lf 8117306057544056471560) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14429642887) (lf 837753102903230488) (lf 8191246169420499304480) (lf 14429642887)) (node (lf 132503030833297) (lf 9150593950447406153752) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510256153) (lf 891811141905858572) (lf 6510256153) (lf 6510256153)) (node (lf 8658034805) (lf 8781316788803793485836) (lf 8658034805) (lf 8658034805))) (node (node (lf 121506840682637) (lf 1008922874092453972) (lf 129757136912476) (lf 121506840682637)) (node (lf 12416524441) (lf 7895981169550786134046) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612375) (lf 87968917028896) (lf 140202699612375) (lf 140202699612375)) (node (lf 9408965512754617893054) (lf 1152998479011577868) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409359877) (lf 3293473) (lf 8191048004439824875540) (lf 1409359877)) (node (lf 125905424130211) (lf 810743600102408238) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862567457) (lf 8855473078959908634670) (lf 70922862567457) (lf 70922862567457)) (node (lf 16040943843) (lf 738665108095483912) (lf 16040943843) (lf 16040943843))) (node (node (lf 9731940489) (lf 3285391) (lf 792718203792261146) (lf 9731940489)) (node (lf 103915728511117) (lf 7895909108658213191704) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 806221308240166920) (lf 16040714439) (lf 16040714439)) (node (lf 17248952559) (lf 8117360100739585015816) (lf 17248952559) (lf 17248952559))) (node (node (lf 828750302635278472) (lf 1008892087766876188) (lf 103365099356196) (lf 828750302635278472)) (node (lf 1466515) (lf 9371657643955939688476) (lf 1466515) (lf 1466515)) (node (lf 14832853203) (lf 1466382) (lf 14832853203) (lf 14832853203)) (node (lf 17114816747) (lf 6936696424625011425292) (lf 17114816747) (lf 17114816747))) (node (node (lf 52229017165839) (lf 1135043454868357240) (lf 8191246178216592326704) (lf 52229017165839)) (node (lf 35738222026797) (lf 6862972514117985091624) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329633) (lf 16577691740) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926621089857) (lf 10334978062) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1006706695) (lf 3391797) (lf 122055723565076) (lf 1006706695)) (node (lf 6912548903) (lf 1116991673299042356) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595545760) (lf 9298023806540972556346) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139104127639725) (lf 7305577260705321746440) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161240211) (lf 3391869) (lf 9445723842328297963546) (lf 14161240211)) (node (lf 61026049777679) (lf 8264898033328603856920) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 806241099449761800) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 990866691792273416) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477275) (lf 1116979578335592478) (lf 8781496945983028166692) (lf 33537319477275)) (node (lf 1515699) (lf 7084360458003596869660) (lf 1515699) (lf 1515699)) (node (lf 139103322218715) (lf 806229005626982420) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067049149) (lf 122055186694156) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 18144022470681) (lf 1080947483117223960) (lf 990895279094595644) (lf 18144022470681)) (node (lf 106115557187765) (lf 8855446054063609479208) (lf 106115557187765) (lf 106115557187765)) (node (lf 6913040483) (lf 1112519961656279088) (lf 6913040483) (lf 6913040483)) (node (lf 141304224751809) (lf 1062937480237678606) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 92919001325701) (lf 3522881) (lf 8707754996888236507156) (lf 92919001325701)) (node (lf 57727649128457) (lf 1116998270368809024) (lf 57727649128457) (lf 57727649128457)) (node (lf 117661570228358) (lf 9298276011418640646208) (lf 117661570228358) (lf 117661570228358)) (node (lf 69826438291503) (lf 8781343808202534502408) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136348821) (lf 92368641548328) (lf 108862389141536) (lf 117110136348821)) (node (lf 62126769446957) (lf 8855247886883911794712) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553951382) (lf 1062947927477813256) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114405) (lf 9395355660) (lf 16712114405) (lf 16712114405))) (node (node (lf 51131384569877) (lf 954858787842981934) (lf 140749300564016) (lf 51131384569877)) (node (lf 4362543157) (lf 8855446047466539712540) (lf 4362543157) (lf 4362543157)) (node (lf 53332690001951) (lf 1112510064575086618) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023726687) (lf 8707709956493916209164) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88521357631633) (lf 1144000076923781148) (lf 8781713137456840015942) (lf 88521357631633)) (node (lf 139100905971885) (lf 8855220876281263800364) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892455) (lf 1071977669606621276) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 15838576654) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 1071978764487606286) (lf 1138821)) (node (lf 15235063971) (lf 1035920282936459304) (lf 1153052355081388136) (lf 15235063971)) (node (lf 12953575583) (lf 9298122878036193493036) (lf 12953575583) (lf 12953575583)) (node (lf 7584161893) (lf 6493884492663606050824) (lf 7584161893) (lf 7584161893))) (node (node (lf 6346382602072256233604) (lf 3514795) (lf 6493992588950267789338) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 1135039057157390448) (lf 26941055082509) (lf 26941055082509)) (node (lf 128657491869834) (lf 9372063005305799114848) (lf 128657491869834) (lf 128657491869834)) (node (lf 70926084202605) (lf 9445471630853560107016) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 2214797333) (lf 1080947482781679640) (lf 9445624766435030515744) (lf 2214797333)) (node (lf 132504104607889) (lf 9298239960631389061144) (lf 132504104607889) (lf 132504104607889)) (node (lf 991329) (lf 999897532962947084) (lf 991329) (lf 991329)) (node (lf 1153058410315284664) (lf 6493947545257412608012) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121508719730837) (lf 1035945571368353878) (lf 129757271130206) (lf 121508719730837)) (node (lf 11585104751533025091634) (lf 8265006123018195828766) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9371954918371161194702) (lf 12013830180) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841377) (lf 693635708220506126) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 6493974571253223391252) (lf 2483200005)) (node (lf 125905692598437) (lf 1008901983707070510) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268288241696) (lf 8264979113515059462196) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68727060930661) (lf 891787497707782152) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 97317584773257) (lf 3457393) (lf 8117414153830718210074) (lf 97317584773257)) (node (lf 130304812884133) (lf 6198817661073102192664) (lf 130304812884133) (lf 130304812884133)) (node (lf 16175079569) (lf 1112470480947937288) (lf 16175079569) (lf 16175079569)) (node (lf 16175177905) (lf 8781442887394336833544) (lf 16175177905) (lf 16175177905))) (node (node (lf 85232590831888008332066826) (lf 1144000076588236828) (lf 11006705700) (lf 85232590831888008332066826)) (node (lf 93091568025198314593337380) (lf 8264898035527627112476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846151899) (lf 135802302988302) (lf 16846151899) (lf 16846151899)) (node (lf 16846119099) (lf 720652913172807692) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521357615255) (lf 1144052853146370172) (lf 8191345257408394657840) (lf 88521357615255)) (node (lf 33539064504349) (lf 6862999535715749363752) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838113) (lf 2023528) (lf 8657838113) (lf 8657838113)) (node (lf 141304359002361) (lf 84669374873614) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 140747421515796) (lf 10134560903)) (node (lf 11342766215) (lf 1026922979286351930) (lf 11342766215) (lf 11342766215)) (node (lf 581699) (lf 8855401031261475225664) (lf 581699) (lf 581699)) (node (lf 139104127590573) (lf 8707529810309797806088) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 1062934181703385114) (lf 83418980732527781374738436)) (node (lf 130853696299174) (lf 7084324427007554584600) (lf 130853696299174) (lf 130853696299174)) (node (lf 14295916693) (lf 891787497708085256) (lf 14295916693) (lf 14295916693)) (node (lf 1859795) (lf 999873891047030792) (lf 1859795) (lf 1859795))) (node (node (lf 51129237069845) (lf 783718703467708456) (lf 9445624768634053771300) (lf 51129237069845)) (node (lf 2023609) (lf 9150395794262824747036) (lf 2023609) (lf 2023609)) (node (lf 139103322218709) (lf 1112485874916261908) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224522429) (lf 140746884644876) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 53328528793625) (lf 711654512695427100) (lf 8191345269503022563398) (lf 53328528793625)) (node (lf 103916399665325) (lf 8486529186987256873000) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772475619) (lf 103366106349628) (lf 15772475619) (lf 15772475619)) (node (lf 141303956250849) (lf 792723697592205326) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 756683911430455428) (lf 3195211) (lf 8707854076080038838292) (lf 756683911430455428)) (node (lf 89464347826477860678565896) (lf 1080980468466057300) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 860231) (lf 9150548947436481200212) (lf 860231) (lf 860231)) (node (lf 110621361578709332299202606) (lf 6493974564656153624584) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7822230220957683957892) (lf 102264246198330) (lf 130852622024736) (lf 7822230220957683957892)) (node (lf 11216124835161333678124) (lf 8855301930079440338968) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510272597) (lf 1153019920025387016) (lf 6510272597) (lf 6510272597)) (node (lf 16980549845) (lf 76972793380876) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914654638235) (lf 1135002772938129454) (lf 12617318460) (lf 103914654638235)) (node (lf 4362543145) (lf 9150620974244193681436) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424664186958) (lf 1071955127940530202) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358985967) (lf 891789699013197836) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88521223381137) (lf 837756401773658142) (lf 8707863122861712195676) (lf 88521223381137)) (node (lf 9298023808194401697964) (lf 7896017206044386557996) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 108203214755541699262988326) (lf 122057804021854) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195149) (lf 999895880608120846) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3277083) (lf 140746079141902) (lf 1204359)) (node (lf 55528357437477) (lf 1144006673993547816) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325179) (lf 9150666019036560490540) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642281) (lf 8190984947447971807240) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 774704907278172292) (lf 3195245) (lf 122056126218266) (lf 774704907278172292)) (node (lf 59926672416781) (lf 1144052853481914492) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302181903) (lf 9150666049822886068324) (lf 5302181903) (lf 5302181903)) (node (lf 70926084202545) (lf 120955406614536) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 88520954929289) (lf 711654512359882780) (lf 999887085186564128) (lf 88520954929289)) (node (lf 8855301943827497287824) (lf 6420178592157042720796) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 12691900407449786155032) (lf 1112519959240359948) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2056315) (lf 8191048000041778364428) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615939732) (lf 1035951068926492768) (lf 15972810856) (lf 8117414157133615939732)) (node (lf 138001394393243) (lf 9150548917749667250206) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918370892693662) (lf 990890335318802468) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023808577) (lf 846758097832804366) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1122437) (lf 3408169) (lf 8191075026037589147668) (lf 1122437)) (node (lf 6641602578041397330052) (lf 1116988374764159022) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557105825) (lf 8855301945472603127860) (lf 106115557105825) (lf 106115557105825)) (node (lf 13429788193594314407980) (lf 1071931485486956552) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 792721505079361672) (lf 3408249) (lf 8191246166121964421146) (lf 792721505079361672)) (node (lf 1062952877965025444) (lf 7084261376612771282968) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 131956429406352) (lf 720650715156185096) (lf 131956429406352) (lf 131956429406352)) (node (lf 2023669) (lf 8781496930589865377800) (lf 2023669) (lf 2023669))) (node (node (lf 6862900449933387776138) (lf 810734803673841694) (lf 7305703376888051138596) (lf 6862900449933387776138)) (node (lf 103916265447573) (lf 9297915703657241051164) (lf 103916265447573) (lf 103916265447573)) (node (lf 9224371956933029675162) (lf 122057803939854) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492541) (lf 6936714439023520940044) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122606218076311) (lf 774702708455473176) (lf 999895881279586352) (lf 122606218076311)) (node (lf 68723570860061) (lf 9297996775047603634216) (lf 68723570860061) (lf 68723570860061)) (node (lf 17248821471) (lf 16577839214) (lf 17248821471) (lf 17248821471)) (node (lf 141304358969585) (lf 738678302235164686) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 792714905257377812) (lf 13356032135)) (node (lf 11745419399) (lf 1135009370343440442) (lf 11745419399) (lf 11745419399)) (node (lf 1867908) (lf 9150593972437638709312) (lf 1867908) (lf 1867908)) (node (lf 1135037413930598572) (lf 84671522357256) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 86321931657363) (lf 3506559) (lf 9445795899922336022554) (lf 86321931657363)) (node (lf 1450033) (lf 8855211858086892765208) (lf 1450033) (lf 1450033)) (node (lf 16443416725) (lf 990866690986631176) (lf 16443416725) (lf 16443416725)) (node (lf 2007157) (lf 1062924286098735112) (lf 2007157) (lf 2007157))) (node (node (lf 18143888187405) (lf 783720902490964012) (lf 9445804912619148918820) (lf 18143888187405)) (node (lf 1564839) (lf 8265006121918684200988) (lf 1564839) (lf 1564839)) (node (lf 1135030266232520916) (lf 98416223649812) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139104127525053) (lf 8191147079233580695564) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 53330676293661) (lf 864776900026302492) (lf 9445723866517553774662) (lf 53330676293661)) (node (lf 139100906021021) (lf 9150620980841263448104) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 1112511167039520838) (lf 1876069) (lf 1876069)) (node (lf 9482770506747171700928) (lf 1071946878649925646) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 106507) (lf 3227993) (lf 8707863083279293595668) (lf 106507)) (node (lf 101716705222821) (lf 1117010364996714582) (lf 101716705222821) (lf 101716705222821)) (node (lf 745551) (lf 8855446079352376918102) (lf 745551) (lf 745551)) (node (lf 140203907735783) (lf 8191075019440519381000) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893331) (lf 123154967126112) (lf 8191147090228696973344) (lf 10268893331)) (node (lf 97318524526737) (lf 8855392002071987912728) (lf 97318524526737) (lf 97318524526737)) (node (lf 794711) (lf 1112473779751305228) (lf 794711) (lf 794711)) (node (lf 16443416757) (lf 81373255860236) (lf 16443416757) (lf 16443416757))) (node (node (lf 121506572230805) (lf 1135009370007896122) (lf 120959567364166) (lf 121506572230805)) (node (lf 8120639513) (lf 9298275991627431346204) (lf 8120639513) (lf 8120639513)) (node (lf 123710025195735) (lf 846775146974248992) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304358756543) (lf 990868890815528972) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123705863938193) (lf 1008893187614048286) (lf 1153042459476688988) (lf 123705863938193)) (node (lf 9298023808193998979228) (lf 9297996777246626889772) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1108016365720846502) (lf 130853897093224) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3326221) (lf 891816085010481166) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p37561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x234c38987450c3e185431a86391272252c49d823705814d662018409128221544a95357829a05447ae535590d24d4e46b88d491f74d442df88faa69f4b2421a48fb83a207549a684270e76073424a8087010a009400b916f0f561e643d488fb017e12dc4988917135226b40d0819d00e21c1c1c9885501ce1c641fb86ef0cb2091416048fba6a2069421381cd010e02149949023120a06742c380e911f623f29a6c5b9269a4d442e2934ea6a3021c9a890ad034e3fda9a8c087035206bc7d8534fa2de1eac3cc87a9129a254c4a78709096e49bc994534d839a021c2dc81c4a697109c96e808511fe268c05f93498e0e1bc438c8393268d1c5e96e898887231c1c1c88716a68f005c00e86f10e320e4403c53458a5206c409b534386c2114a9a0c0c5026d4cfe043810101ce070c47a841d082e23dc90d88f891f713e447d533d8ebe158a97ec41525f94cee20b845306aa070a99cc86924354cde09b92310fe94cd626184f0a6670d940e15331891e12e2997c5df08bd4cb6437887111a516560e68087004a005c00e848f265607142ca842503862c0447f81e111cd4cae47681d911fd4ca647681d511cd2146461885090bf235c42f5327810a073405f84b700e2268c0f08918a64b0764484532383aa07844a45321934a078448d496d880610144b6531f84aa0b541a88288a04723ac81188eca63b021c0428f351e2606c4776531b91f224043cf8904a6330964300531792661e6c49b53159e1e4c4e0a69032a5bf4b7c98553118e0e1c5a987c70724914c3637a86510ec14bde20b8452a5df1c1c92552e98da61d92971c4230d154b8637a92e0a4ef0214971499fa5d249da45cc24b049e09344cf88b912e149f61a6927d10494ba697492ee90ab107c97b47eb8fd62152985c32306714c2638487270f0d408e0e888f89e13021c042902326123c240a6902ea613021c0d781a91f2d4c1e49487af12614c162ac819ca583156c1008087010a4b021f8c087010a008c00b80f301ea0fc40d0503f92861ebc4a65023810e3e6481f81b120454c0e46b88bc8fd31fa44308396a6034c043d487a5130d4c064d587af13154bfe0e681d525f2254245cc67f08460b72420c8b910814bf618192fb88a60d4c16a52f9810e16340e252f7810e4bd6195873307514bce7958f4d02a23c52978c6550ecd4bbe4c687b1134d4bb646188c0a5d71bd43b241d783ae250a1a5c32906954ba63ce879f13094b9e34182d6a5cb1c9c3b152e38caa0b0a814c14d20514b863288762a5bf4b1c45f52dda5ba26943d48984a5bb1e9c3d8898aa5b7040421281c2838f040420b81c2838b07141b081c6a5b3055c78952d783ca4b563fb92d3919620aa0e5c42503954b4620c8452a59f43247bf814d2231072e043810d0395226e45c889aa59b1c1c37983870e2d4b2e2e88600a59321ac963c8d1109d4b16399878a8fdb1fb442b834c916f22e445b52c382ce408a960c3eb03414afe39386dca57b1bf41a452bb810e0214011801707c603d40ce52b9a5721eac3ca898ca573262c3d089b6a56f056c0a6903c839716540e552b586520d121a4c32906914ace03288e6a5633f54166913aa55f44b48b582a51e8d4ab61539160872f0c941cb52ab8f5a26ba16cc7270f110b5e16b835f05b14aa6570850d15b1204e4578812977b14cc0a0476b837206dc0a2832b07461b241b5434386520d0a3b3c76b0d821d9a5dccb3517720edc5de52a786561cb41d352a58e1a041426184eea5471c1c3779270a5431bd43b4929f8da217b294ec32b07414a6e383929aa4db1bdc3b44bc78e0e49b222ac70b04ba17642ff41318d821b4c270412982620d54094445188aa0d442284bc3978e2f043ce8bc2a5370e44378871aa5330d441af828ca52f31a4653879919514a560c584db0ac14a4e0c7804501314a463e484190f154a3e1c7828ea51b010c92f4187830e4a22945c0e9251302140208098a50f04bc0de836aa50b0e2c0fa812e8877111c21d836a8137021415c804301354a0e020819501314a061c6871ca4ff011422f527d9186216a93cc70724f149ee0428045013549e61c8871ca4ef26cc4d187a31311180e30183610f1949d6386867b092e13242c7873109de0d843c552738556026a301c70909de1b4c3c3429184b2180a145c28b06a60a42938c3910e352c0608080ff0b32124c0144afd95fa2c0458384f7161d49be1c9871ca4db0e4c38d4afd95f62c0c27d8afc95f714042868afaa4d709842e885fea4d31bbc38a5267806a0a5c932c08d24c70bd4930c7f71196211a92fc085013549762a3925b8ff6221e4578886a4b3048407852578d6e12fa41cc8931071495629a86dca4a712ac16e52518d5618a432d524f859a0292926c539092d023603f808ca4970e44924c6ed0e31029604080a4a48f0e3c14452458716114a439c8c910e5490e34c863c909b0d3442688d710ad49061408076a47f04540f2523d80aa029291dc6ab247312ac25e52378fea48d64648800a467047c1b5523191922062917c81b1196200a916c8a511261ff2915c7f9106b22ec41a40e5891a12ea06fc0df01ca00a2914c41f0e660e9211dc22f047600a2913c05b08e148961c581f90255488e1c58203025d48861308604a43f09642ff521d820a13ba90dc36f075a10d22fac5cf0be92bc61b7837915e1) (ReplayFast.packedGroup 6 0xde60ec916f0396124c247859d26a225244a187a312a507660e581c7039a124c042848f03b2075c2ce935112862544998932b0f9602fc038894f1272188c8b441d9a6ba071c1bc81d903aa25443e6851d129d0de63c881c7039a021c04285bf0b8a4d4478b837912a24d6448f87cd033a06844a780d301d2039c1d58945127e10d43718339a5924c2a0ecd3571211072e0e3833903b2072c0eb87bb107a262a0e5c1d90672071c0e692f903960f8c3db87190e1e261428d89888e3324549b589128e1f078438743e3a642262a0ecc1d9039a123c1f192f909710f8e19c83e30672075c0e387190e3a20f697f891a8e3b0ce40eb8719039a4d7c04280bf22de0764384871d207e492c4a7471da2de0734043808503aa07449a88917120e16e43d7819d12320fc69a383f08e330ce40eb891112864d442c384318a0e260a19cc1cd06724be40e384310f7616fc2cad35112a110c60e6833925f2076438481c722de10c44a8930126a226bc2c383930e32267437884f9132510c68b781cd06724be40ec8709078e10c481f894e886310c419c81d903a24d442c385b90b2a266c3d789988b2b073404380850a0a24cc0ce80e909f22642218c1cd06724be438481c7010e02144c589430f764d442c383c7130616e44c484fb1e2e260449480e903390ce699881d9838e073404383390f721f144c589a503b24c8496d89508673071c0e68085002e00748b783390862075c9b181cb017e01e42ca932125de4c9c3d8936c8e1f141c4ca45958b6e2612218c1cd25f212dc1f1d32911f10ce60e68339096e4be438481c711da240c9a88587078e12dc48084b70a0a23f219cd16f0b6e45bc97388550e12071c0e68085003a123c4d2898512fa1c9c2ca896d086210bc19280bf00e2018c4ad88b9078e268c380862304ea20f446b8857069a03e438783390a0a14440958995131e0d3c1a886f709861b7416c84f10bf211c219cc0d30c4609d441f88d1109e0ce4288897901da263a1e3c3932491071e0e68085002e1cec1e383e30e3a4cc40e38985225a21542ca92e7017e01c44b6895b118245bc9a5845c91830ddc42a897d07661e443df8435134621b438086e10c46230c4608712a25b1c741e381c7130a07341f193310e76124c043801d091e269c9928799038a252c08081c322de165c1b1835f0d5e4c8c3f041c7839a0f1c1f19331010e44b43e381c7264b1c741e38493091e25242ce9350a25b0f8c1c581cd08a610649a6471d925e0f8c1e3873b039a124c043801d091e1c740e2894b0202070c1b1835f0efe105c99285968e3b0f1c249848f0e3a16742d691668e3b1c741e3848f09721efc28b894e8e3b0f1c249848f03b24d442ce93710a2e26243df84b887c70f1c247871d26d2072c0eb936f07c624be2db916e87c71c741e393690396075c0e689151292073c4978419004a005c9b8845108a60f9c1f18389047e25944bc912d12b54dc6247936f8f8e12e29b4c3c726d24db64ca850712294da69b484ff12254dae2808918a6d31c740f085b70a36140c8b7899b0f86260a38ec3c7039a124c043848f0e3a165c0e29351128e252428189088e3b1c749a683c7039a124c24793670b3a4d444a4890909721f6428d894ea6cf021c20b810d03851c761e3873b039a124c043801d091e075c0e2894b0b2e1c3408681c306be1c74992c7e10fc61abc991c71b0d8a1b0c27885ff08e11c76386916f0e3a267a0ebc1d7130a4c8c48a41d783ae4c9448841d783c2075a9b1c59511f14d361e381cd0926123c8b7886f0b3a4d444a4879712a54aee20c87c708a52c062b18f169277009400b801d091e041458043c7a5764d349a8893b22de0f1c39d81cd010e02142dc8f171252067447c84b7130e4ae42c389830a0e13e448880e913014aee9a69351127645bc0e6845126c6114c1b1841926ce4da42dc92bb096e4db4940936aa6db1e4c3d289aca6d726cc3ca89a8a57724144758793257624043788718a6d34da49a85367a69a4d449b393698b723c5a9b3d36312760734229841906c204ac1b1916f26ce24dc3c9928112654d9e00b936581d211729b1c93b039a11449a688f526a14d8628488fc91eb0e241c0838b039a009400b85b91e2e4d7c47788f511d60f9c478823f225b0874896535f810a005c00e8079017d4d3649d916f269a0f1c0e6894311da12dc4a687950f4a254c4a78419071a114a97dc41525f524ee9a683c712764d764a193578b7e4d4249dd34d039a021c04287dd0fb616fc2e29351129a253c30e8f17123e06844a6873b092a0f9c49d865d0c72471278bc087010a4d5c78b935b82ce42aa1ccc32507314d360e68087038a16fc0e6894b25f20f1c8b7886f131a1e4c4c4933b8e0e1c724a5c08711f70d541a881c290df021c99d43c7839a0f1c8b787ab0f3221bc97c89ad039a4be425b890490df0f1c8b787ab11f6253425b88ec878f23ec9a681cd010e02143c885bf038a4d64437895312960de421a83ab078e068448f4379810e16fc0e28085091e0ddc1bd83791272253c48487d7097a01c405f494b8e421c0c04381cd0b7e07149ac8791084e021443488d711aa1dc433182d7127a19ac4a687d7096e253c9949023033a1444074894490df4d643c8808510aa1f143e08941129a253c39183b30e020dec370843510da21bc46188711182)) (q (ReplayFast.packedGroup 6 0xb4137808d24c20be25f3cbe517a61e745f353598b8213029abc38b260204ba9a8c8e30f694d3623b9206a69711dc905533f882e4cfc0e44f139e2605940a781691e393c4e9a5817102ba3c4a9a5cf3302b2424243ec5bf10f94d1e5398a670f3a29ba9a0c5b50a8d0e9619583a4a67f0d54225533989764cd625e93318b7e1aea995c82d03c54c9e21582f69133230c44c484b90ce212a992c4c30db94c8e08d8066a64326445b24897808205ec06480f6904f225c413531b8d5e130298bc6af0979203e465880ea607488c1c5930186c2112a96ed2dd0abd4bfe26c84d324f94a160809284a5f7136c97252f98096117a977c7fb105a07b2973c6af09714b960248462a5bb136496dc4d325714b4605784baa58b045c06b44f18b2e1c3408684f0a58314640f14811917620421d1c32b07454aee08a84831063078c40cc819119220a23f9c52d0fe51376433883089ab137426a92b9a4fa125a955c70d266949f6318862f0db9499e21581e8a4cb0b0c5a1499d8a5a2674972859ca497021c24b5249810a4a4a3c2c7850b3944b601e8125050601f287ec5c7097540fe37687689e2f1cb41d14bbf8b4612e25ddcbbf075a2eea580c5a70a8d120e241847f268126de2e084ba93670a7414d8f788fff219c3ff49af8b7a14b494a49ad886607a24d5c735092d20b6457882c934f232c44149a58e1a13c24cec52d0efa16ec2ce49998dee1d8a4cac1690a8d264e04380c917792646606809514e1263e016808c931b1c3438485a093171c343848596930b0d6c36c85fe93070a0c03c49818322084a4bec14d11fe031499b481f915e207a07ec139027603f493e81b292f300fc03c469185aa1a424bbc26924cd25b649f808c92c3177c267846092a70aa418c49518e860a9c0b8863f245a023a4a4c8a511112516197832d005124fe916863e927300b41379264924f044c0f0807904ca0be248ec73b0c7d21264498848922711fc2a249058092136c22e48ff80fe00cc0af808a91ef01dc03a838f025523d601f845e91af00cc048922d0c79229644988a491ab012c230459f871e04ba2cdc59f0916166a460c48d0922166245cc6810cf6125a3c5c10909dd0e86384841f25890d16384878a84630cac1eb8347068a0e840238231113f0324014487d8d5e12fa437ceaf08fa46e242bd301131226bc3d589a8909f135c36e471b8e0e1c6a400c80111921fba38bc71725ba4aac4d1483f9e5a056c87e483d928625443d4894e8fe716f42b1471d9cc211f4857471990fa12222cac419089910c645d87f2880324043d388fe87d73a641e5c47d22d10de61bc8927077a248a1bcc3bf079625820ecc2d504c21a1a0e5c4cf0abd071e0e381d912060de40e581cd07d610c4228437986f207640e581cd0b2a1004218c43103b2072c24787d3097d165621881c709262c0449a443183b2071c481837903b2072c0e687d5080321bc476437983b2072c0e381cd002e008c9a8840106f2074c0e78f17120623fc47385bb0aae0e2c228845307ca0d8407b812a88034d440ec81cb038e10040e683c712060fac3de8450880307640e581c72582240a1bcc8eb03b3072c0e681d906f24b0425b87d522de114420093510b7223d478b8453261e24c420c9316880307640e581cd06f21f5443792c1010e021448f8f47029a426a1bcc1d9039607340438379038a4d444a493310fa624ba1bcc48f06f212e21e3c493091e16749b3859686f3021405f8493002e007424787d310de0f1c2ce41d983b210041bc81cd0396125424784b70b7e114497d88f525a21a32200c379039a072c0e382d712ee076425b85bf1356114447a8453083226dc335916c878f4aec1c5838900f10de60e381cd010e07142ca41d9838e26940e585b722de4cc43ec8517135d072e0e381cd0926021c24781cb03b207144a583790b2e1c341e3898b134a26dc3d1916f0fc21c6c378850b13250fc698188d487c7232c44f43c7839607340ec894b06f20f1c0438493038a123c2cb810d03861074200856907c60fc42188517131110c60ec8493010e07340e281cb091e0de42cb810d1296077c0f084310e1f145c48c44318256145c49980e90a1626421f8c98512fa268c4d387250e0214742888773122a263c46a812b01da235c99c897887c7072c0e681d912960de41e3916f0f964cc21e3c791261e267a1bcc1cd03b2252c04381c50396071c1bc83c7096e16fc8b783e3261e0fc44d6879f13510fc63d0871887c74ae44d543c7838e240c1e381d9010e07340e285891296072c1f1916f0f9a24049b088e687c71e44987931a878f072c48281d9039a021c08081c3083a23dc3928703038e240c2008363038a15a44a5812b078e45bc3b985bb11aa3c5c46b88eb10d24cfa1e3c791078e4c6a1bcc1cd03b2252c04381c50396071c4c5898d06f2244408081c306c623e42df85b922de0fc40954379839a076404381c50b1210c20ecc1cb038e07342498087010a123c0ec916f06f20f8c4c58943131a4d442d085b90e1a3c5c494819d11f20fc604280bf096e261c3cd8989078e0fc21f1d16f038e124c24783e303aa4d442d0870d0e1e26dc48e8905096e0f1c4d687198f5e26ca387c70d0f3e1e8438784b7122e26ac1e389a88e1f1c349948901078e240a1f1c95312a21e7c3d0894f129a1c1c1e384b72651) (q (ReplayFast.packedGroup 6 0x16a4a26547f8a7a14eca3ec5e30bce1b72a3dc887091151e61f19242a8ef4f6ca20880b111551160279444a7fb206c9fe5475834e4d12a39c04f289d176612e85d9043151c62908544a8df13944f1546d821a13ca921c627248551ae37a85eca8d3128442e5467870a0d1a40bc8171115519601380c1048a0cc406a546389fa07929edc5a927b551860bf945f81920512a2ec497028a1cd41d144cd8a5a157a065c0cb09ce1332a2dc1a90a5204daa2cd41b092d206629381a7026e20640f254578a4e069c40f8136a8ab048c9c2545380420912a28d27d27854b1626892c4a89f06bc2d6944da882512e0f29449905a201aa20c4a32881511e09489b8a88b069c24180a2a887031406b5441835e028aa1fc055093e069c0a6943d814648dc045543b8c524f0e04393c2a87312b424b54378aca0514a1ac41d10cd50ce2f492faa863169c2a1542f807202ac04c542d8572010c04f542b8c524e42a14c8130ff5509e408881ca84b0a5c04654238362232aa10c3890511507e25181b1014d08b604380c901e208b4014541d81e21bfc079541b8c5a506631586dca82f03c407994158dfe4ad2a09c65d092e1cec2908548a8231bf41a5540f818a054c461540d86c20b62a05c04908bd502643b888ea80f4ec4400c80100cd50062519400a80b14ec36e540382a64f32a00c1b101454ffe1af8288a7fb223c2bc53fba4c602429fcc7f701214fde01f93d4a7eb1d4436e53f38bd223d29f8c8030fee023a058c0b127df0acc93d53ed8fea02429f5c04b0bd2118a9f4d23701214f9e3f387e527cb1c9c3c753e3883e1ccc3c753e18ba217fa44dc48d0cb50d3644d834ca7bb012c9ee53df898613ba9d8c4a527614f762f4845e8277149c09d53db8a461512919c12524654f1629193c4a7b31ffc04553d78dee1d929eac05b00e94f4e0628157026d4f461b58107820e042c01453cfa46a028a40fc81f100e028a9e6c0c5026d4f2e4198226a7931cf43528642a78f007c03a53c58b4a15129e1c4b124994f0622e93bf8df617b29dec0370456258406d53bb80b600a29dcc6930c794ede39e86a50c7d4ed62ef927ea767011404c53b1809e493a435c78f0fbd218621b886110d52386293813890c7218c47053af82da00cc04853ad890e151a9d5c5e50bd61b729d4c11f15f54e9e57d807aa73704849cd53a5916219ca9d1c03f2743016c03b539fa462149c09b801110b94e7629380c502754e6e140807aa73303240a04445887211129b8c02d01154d1602780a2a66f0a7c4c75319895e11ba95dc52f0a62179436e52b78b3a4a1e399841f074549d6166923ca4e706c4461921b800e028a78bc627059a19d257dc27d050a0daa4cec04f0fea48d405240fd810603f23b5c0870ed525f6258899c91cb040494346818d0249d246bc08312f923460a592ba919f01fc46b48cb80664cda464c29d26e121f6258887c8f0b12c43c248c381064d1245dc153256d180e38486029153021493947058a362bea2fac7050be917de38285f68e271c0438947738e061dca3bac7030ee91dc6381877088d3115c2344135810604d209dc083027504e60418138826f020c09b40a78102029a19bc323066d0cee191833a8143020405040a9810202a2051c081014521c6201921a811701fc045408f80fe023a048c07f0121219e1958f1690c721c4431484390e2210a42dc8c310b520ee433883a9047219c411481790ce205a405c867101521de46588769067232c419489391a2233a430c8d110c1223644988e490cb224c432487f917621fa42ec8c910b921ee46488a890f32324446448990f2122243bc877091121d643d848890bb21d4244434d90ba0d3242dc85b0699216642c834ca597021c0e2523d893e020491e52918e164c623c5c4cb0f150b6638482d8a5071c2c96552818e124a425dec087177949be383926ea4d31c1c93452718e0e4a02935c70724e14886385926a85231c2c1484143810e050a09fc087027d05160438144828f021c0a347878e121e1a578c37b15e10ea619583a8874f0cac1d3478f8e121e3a3c4c7090f1105060438140813b021404e409f810a027a04bc085012d1c5638387148f1b1c243c640d1865e03421a3c329068d18063858600a43f1c2c91046058e1618122fec70b0bf94876385921e8bff1c2c2ff4219865a086204cc08501312616386921c89db1c3427644f58e1a13d2277c70d09dd13ce38684f28d9f1b3c4c248af810a4a0a456c8ad112322bc448533780fe054c062933701214e5e01e9240a72b012c26c93938bd6118a9c8c4af092d4dde2989376a71f1c4454a538d82424e2e01d8074a713122c2b048b1912622c29c3c76f0ce91116222938580ae4e129c1c0ab27054e1602c836aa52702140589292a70702140c78039013101f6152912e80f701ec00a807ca7031bd43b1537f8b8a12fa9bec7430a8d092608d85b303d90906124801b04814dee1c180f0a6f3131429f53778a5e1b72969c9490c8140fe3f1903f0fc9206e465881a91074b4c44153758bbe23d29b9d0bb0296419a78cd08f1e5e3c640a88f6aa11f423c0a68167216d423e882815b211d4dc614f8f48a6df1fc43fbc8cb0fed4db611b828aa6d716e425d5369853e45e2914c32b24514d9e2968560a6c7018401453618e620d1298dc5cb26354d7e3a1863ea6bb) (ReplayFast.packedGroup 6 0x23a19ec03d067a0a0c11f437785ea0ddc17b55d1833256e2ae7c183013d509601a9424ab9b1d7436e55c98a5a12a4ae455cb84ce0a5c17c55c98b721672ae3c17b251157169d882cd2b8526de25489b691a305540d3842b022a2342aa8c4a32aa1570ea5c82f4ab73010cadc55c1a4fa53da468c8d103c651249a255bf816602620c3c0b3030d56f602182b524bd56ee2158169049156e615a809ea47f058c91f55b7871e0a1a1a1c385068556d608b81e4930700f44c146758cea0292ad9c0510356028a33ac809116219d2ad8c02108aa11c2ad7c5b7150956b63b78c96ab57129c91355a9894e43f2ad3c5d10bf9569644a880b0145568e01c925eab43498c047559f8fee544a4c0c43f130156760dc820aab37060ca8840a1834e07a44158829103648d405380a108fe001c09b41b7819a06dc0a0559987060d0aacbc16924cd56561a0823eab27496c0475591850202dc190558f86ea0ceaac6c7430c4e24fa2fbc38501da04b22e7c24f0b9e17daac5c62929ee4d8424b409d85760272ac4c0b51151561e2938151026d56160b485a90a464df2ac1ca3d0c1a28eaa4dc52310f248d42d49441035e0134a4d558186ca0d4c0958978aaff0a7c046555d88665572abec693097155ee23c9070aaf3043427755779cb255d623e9084aae701d42379571820a23daab7c54727b34f64445556d817a1302ab5c5bf0d6612e2a95d52b012155a637b84e0a98f14b42dd94c6aacf54ac04754e78306539aab2d2730fe9558e25384a909e9558602284629823306428a8c10aabf0c3c56d555d8b6e07b2aadc11515530cd455455598716113aaabc36106a204ba4f0c9eb13c213ec4f1555586161142a29d45300e5554e01f8462aaa306c49a2554f8542024253cc50514f155362ab86f70ec1552e2c69549884a1e32aa3c199013d52ce4d294b309dd0dfe380837f01f6216a075c0eb01c200a27acd3ab11a93d0e8ce82a722ed2ffe67e8d17036233e25fec29b255a45aa5fdd5471e852fd60c883fa97e72fcc6068bfb075a2ffa5f9cbf317fa0ee45fa4bf387660f0c5f9410381da3d6207fc10301fe00a2aa3c29f1edd49ce9189235094649ca115c269066a08aaaa2c85f072d46ae13482671ca9453602780551c35451608480289eb31bfc1a442a385463d6289ec2a7054a44f27b7cf6f23560a848a24f6f85360a5c8a64f4395be3dbc14a8f42aa8728a451385011455540e02780a091271c84a81874711262362583d5432a8a2c0c28b8b06aa8b147428c8c80aa8713fc2828507161d55061a7871aa923015424f80a89e7f09bc1348e9295bf0a7c14c829d1e7d18de5718adf0c6e2b72469c6e529211fae3f588d2aa7f4bb445a48cd90be2332a9ec60d0c3a18845ef4f3d8e161c2434342a385463cf2a9dc05d08e154e602380f0aa6f01844a2541f818a2bf263bc0c502aa2bf263ac2f7297248f257ed41f0e0b48bc461450395fa1c1463a850309fa31e263acc770a1e3202382c5150e0a142463a4bd997b254dc310861717b554de5ec8be10c36327a5ecc61d0c4618645ec5535a70a01e2a99c0b926354b9e25592e6aa631344a9653cf809e4f3c3fa552f853e1a6431f521ba43604daa96c16d2a2654ae92d8544aa53016c237484585ee211c42287f7246a023400080a0aa4f053414f808eaa4b042c0808074aa47095492354878072521aa90c76f0af5547e0cc82af013924fe49f8090aa3b10fc18e551b8a7206ec2cc5519a70a01daa8bc4e500fe4f142d28523110221cc43c885d08d219b42bb53d38a4e4f4aa8ac4d12789048e091833f01e1544e019816d0115511608a814b018a035c406923524625112a88c0390131543e13085feaa1b14e40a1425b8052251412d836a8e571ca43958496aa1707cc0e4440f881e1dc2a84c0150042091a230d2a325361182a83c7e50fc61bb493554c1806a1784a6055058b8e12faa81c7210ee1540689291290e7a4462a7fc8b90f1153f6314865ca9f71c9c1a254f9802a11c2580c523160153de29694f58962125aa79c035054a0232a78c4250f1d53be42e889d0c7d22a602188a8918312344608597084a1e22a44d489273153b6a1b8140a9d71df43f254e982f2539e2998560a9cb12442b054e38082065404f484f89be213aa70c53929bf05ec9cc54dd805a536e0b3808aa9b3056c293854489131224a6bc8870a8553560b981bb27315066330865b0e525062a3dd3c50a4651eaa69c62d0c561364a68c4d30db9533e08c80d6a99b112419054cb914a18f2a64c1a7014520ee41d88a6a98f1d4c2af54c587c618f2a61c02d298318f4916808ca97f149c43b54bd80660232a5dc2f5014e52e691a8844a96f17542e8802908e611c4256878a9307048c4c154b5895a4a92a59c4ad08e152c691a94a2a95f007c03c54ad8a7207229d2c6290d1921d69d28874935726ac1d154ab89ca15e2a54c5370a6a51f2a53c8a510e9529629b8496a947015424f80a2a94314745d25473823651caa4fc5d104ba08cc10c549da5161172a4dc57909c611baa4cc4af2571525e16680a6a49f1294927549583060262a49c73d0b6a152aa48c3750e25523e2b185610dee1ca436e548d818a516a20fc733083e1e22a45c5330392522620e8144950329e42338a80a90f02b4a42c2b324bd520e26184e0a90304c4319544d835e)))) (q (q (ReplayFast.packedGroup 6 0x5e4b46420d888605dc10656ed82da1cf449f56eb893659e2b74c6930c855b9e21981ecadcb085c01456e3865203d2b70c533028d1996332857689eb130c27a5263a4c655fab6fc1910acd5b7614b9138adb704640ab80d690eb189c43a56d99292190ab6bc4c301e5151e3a1815d0a8d5b563de82d8ada7189ca3456d18e865782b67c4c3130a03c2418c1a910625232b66c627093a2172b65c627093a21dab4bc1172d2d5b2614e874329dd5b1e20c878cad871a942da96c2ad8b1cd41d356c388661cf43da45dd842e1772b60c395079918fe313863ead7f1e0439c56bd832a1592a2fc17b28bd5aee3be85bb0fc95ae60668028ad6f0ca41968244ad6b189c8b656b38006561ab58c199057d025e0c98096818f00ec08e80c701e509ee141827b06d55abe0be8144ad5b1394b4a56ab82020daa993c29d264d044608e80c702215aa6013823ead4f053c933535f853a4d7a9e6c14b27995a8629396a0ac3f1a942199693279157860f688830a9553be313869929dd208608a948d1042207441c84312c3d50de44b817b0a66538caf09436ad4b0d041fb56a3801e036ab50c1510a895a7e08080cd17795a760668146ad37060cb4cc5330ac95a5e0b081ecad2b06a42948578ad270be41f18846ad2303240be9538ad1f060cb46c533028559e60419678acdb14e4b36568ba91e125ab44c417089558160bd9604a8c305a42d495851106499a961c16503d142462999460a05b16d421781e8917722ec816815f02da4242816c8bb258640b2847c329065a091a814c16502be40a2789c0891e26423ab43c1a32cda068288ec52702b6151a882c341031240f621f83fea07340f40b8816d207140f6882816b2079442e885817122395a160ac816b1c855a0e89d82a122f55a06158875f0cc159fe88c816d208111d63858474acfb0ac4930567b82ce4f6ab3cc52910b904e629481a9027159de197832b028959d626795668397168c0e5567390f215dab38c0c902fa011c1a080f6a80b14f4a02465f8922197ab37c0bd097959b60648146a56b1bf495a566b9496199c529413d87ee04f41ff47f38ebe06443f9413582a604d29c3c4a1270d5636080812a864f02dc1935233816e48caa60c2a72b1908ae01b822aa96f1b2ca5b545782a2515a116c047045920660a88818a73f020c9cf44378f5210daa11c52928453c5e15294c092a31a6478b46e780fe2542111c6e704455116017944497fb0eac5fe513d853e44f2956c29f2559048e01d812280fb0a9c03e550b8842542a2edc5db2c8d59a605d960684a3181c12855e5881a5792afcc4a725a1173e30585ceab1f1b94ac7556b895255aa9cec15727390f961f295f8accf011422e4103870a040ab32c10525551e2e386878aacc7123432e4a9f953a29cc3d48a9eacc302dc21f8320acbf016c920565d894e5952b2dc1010391495e05e9256acb312a42e09256acaf14cc0bc8562acab02ecb1656538ebe4ea2b28c0b92b51593e34c8672ac9b148c2bc564b80b65672b24c1a5028d591e39a86328277056c09d5241807a4902acec0b927190c9e01d938d024205cc91984452b3904ee193832502754b8e9718686ac8b06e421c820eac87174490e564190261fec47f563f8a5a16f42b05595808e5652b1ec0ad115158ee022809e932705fc4c956398b8a12e2b1bc53128f958d6351863ca75314cc0c28564a74f05dc1cd81b9027d48ce9198075275201da919c05900ae48cc9d35633837614e40bb8140800f001c415880f01ad490605d9240ac6316b4272849b0af158be2dc84beac5b1adc25e4afd859a2bf2ab9c0af0072016c2539572ac5702bca88454f8a9e125ab14c04f288150de0ca80c90a6650dca6f548d82965232b13c2b90cbd510e0a59442ac4b129c25e56238de21c52b10c9a707c61514243863cac3f019c0048226a573134c2a692b8ac3b177c97c54d58a725352b0dc0b527dd58660ad9566a937128ca4d5617807e1172ad2c1af094616a429195a4ac2b010404f5613895212fab08c0b32491583e0af9472ac1b16e425c560b898613b2a34c52328d1582631386950c79581e358923890c702e487e468f881a1c941cb88630ee11a26347848d0d115816064813eac07172c05984beac03041409547478e461d1aa33c6eb26154c1604380851e333c4c78c4669810e021498245f58dfe03b4a33425184a219a42fa55ff86fa1c4a111c3c904460cda379c40d0de557f624a848f03b20b5aafdc6e10c461c4a996c5bf097110de1bd86e107661c8c21b932d0e8957e61c095f78df24ad2afac7cf071a4c3aaf9c101038557c60c895e6abdf1bb438a4ef9810e02147de8ef902a63eaaaf6c66b0f421c9420755eb88461e323b9c7210ee557a620d868ca79f0aa411f5371a79e4dc233ac4a50ce948ae9158228abcf1d5c2b155e58e4a1dca4bdc69306351bce39285710ee50e1e379838683af073496581d6928325ec48781d512810e1e1c3871aabc70e1c37992b4abc30fbc2b25307a60e24caaefc6b12a091ad635a87550cb94cf624985c70ac149863af865c8f87064499e4595871a1f0c2ca42f785ee498404855a3815e568aa94c4a72a5157763788bc6915b0d8427746778cee22b42bb55dba4de49e403d55a5ab4a15e2aecc80b1129575e1f38450abab029ca5c82f6a957148ca5555d382ce) (ReplayFast.packedGroup 6 0x12b4c0ac05b08e2590c03b5813802a017c9f0845eb023194c25e580f83264a22c06c6270d324d7ac05c699264d4dae254936ab0131ac4b1257858bbe5e120c7c18f0131601e042966725ff4bfca7b56f1853e574c3fe87fb114a221c9db84872de1601605989b6b00716fc9735801816a581abffc8f5277e585abfec6ab097d5fee05c89b6aff311445124b3f967e025450e57f7830256e2bfac1a729455fce04787fd0ff6229444397f1a75a19021ecc19701920f6484854838de2520abf7c61f11a55fb61c686ef0fb64c42bf5c20707165802bf4c71526761b0c1a985feafcf05640b58f96afcb0a848b04247808e0d0412357e38f2629c2bf0d71f151147461b291d0afbf51f447a57dd8e7a25b2b3fd7dd2cfe3cdabeed7dd1efe057c83a57dd82c6059c785458b8b16160424b57db82b6022ab73c5b52dcd0426265810901a15f6650c8a1305d2283209bc81b026d5cf601d8329065e0484b9e525980764962be6c53906560cbcbe657d78ebe5b7a667c26d04d2333a04ec18d01395e460bc9790afab18a4a7b56e382425b8abe7c35b069e5e84be782ad051d5f4e13482f48eab0cac19482b10ea95f4616e8318af9f0cb419485e904895f360dd8146af97368c14b8d96af93149cb3a567799f2069cb3b57c79b7a0b3469757c58a5a125a037c06f00da00a2a5cc35905a935ae195816702be05346e98d59212235aa179d4b905e55f0e195832916b62d3abe0c2951b4d5efe58f809513e55ef60d38117157d5eee19583292f73291c52a83b914e15edea5c932698730f0c1d98c38af6b011415c97a0af67121c2a457ab810a5eaabd8c085008a2512bd7c2a51b715b86195832f2dc108a601b8228af5b0abc0cf57ab80724eeabd4d78728895e9e157963aaf4b0d641ae835b069e5dbabd1c4cf2c2d59de0d2832b065e33e467e81af028e14e468b54ad86b20d74195832f027e52b4b3b47558eaa0fdaa7ac62929e952c6a5887f4af430cb419485e9048d358e0d88d62aedb0a04bb6579f829205b40a98d852f22358abced799195d5e6e6cb82a11b4d5e6623c8d0ea7770cb419793baaf2f060cbc8530b865a0cbc01d93ba86730eb419c887096cb14e40a34b5b96ca0ee45ad485f830a5e423a3c5592f210e66374874682671ba4391886d10d2214442f930b0732034c099819caf2b04bc07857938576027abc8c5332ced1ed638887b4ad5f20a40f24961913a220431e89610a890e7e064839f2d5d5dfe0b4977eaf1f1cec4b656a585525a92bc6c5d70bfd5e2e338887b11015e2692d854a812f010404b5787899e599ab1bc52f2c6d20de0d4948d0a5220dabc2c4cf08b52bce1ca814694472b94569821d15e50d0e5118343137d5e0e06496aea683149c0a89340ae231cf4b88578182de5dfe3a1854aaefb174c31954038df20d2a41dc83b0c79208e411948ca7fb14a49fe9402aef705b49d79515aa2a1feabbcd3b3007601d40749666aa9f00d4aa757778ba618cc36085ecab5b1c44ad64823ad2a208c44a49cd8a122732bbad39f1101310e19a8c42a99723d43fe85df29955d762f0975caee700dc0b0833501a95dc608284f284530cd4114522b82d60cd49158090812f0abc04b5515910e545267fccff19fa0daabb7cd071a0a0daabb6c03d2e5d20de40d888f0af5204e4098836aed70d0c03d57699eda053c79b5767829a4332bb2c101282d381e7028e0706d54ba636292e8aec7057c0b3816520c504d60628134aec3051c0a0817707455d7e3af96d6aebb0a943138695119d5d6e3ab96d6ab9b1d3cae6569f830a5a7a9c4c48b271226642b157598c96157ababc38b02555d560c4834107e95a16b428e6302a63932ba9d4ad028947461a9812ca23706e41cd968ca21344240b2817122354426884816723a15d46293854884bf0d941a9812a84b7096c12f836a9f8b057c0b58fc4ae9b0d4cba6574f82b649caba6c35105b91dae3b58140ae97171cab6475b856219843ad9418ae930e54b3657478e822c02ba2c4e50b561dbc64157439a7234ec36e5741892215929b3c5b926cd5cfe064973d82e603c2b2cc0bd2cb1561e0d3958687b30f6407b5521894a14a40d89520a8ab00ec03b945500f55cee20c868cae7305140a0841d03915cde0af81651f3d5b8e19796e2ae6b05f49cc57338b7e1302b98c36906ae04aab97c329065a08fab96c2a71d355cae2e296d6ae53059c0af8e50a61f4c3c98886f10ac950d64c99091286a5a62b93c5a309815836254960cae4b4b54045572388820c6ab90c1132d215c7e3b693470f3e1e8c5425507a7ce541c93586c10f1d5c7622486b906395c6e152913a92a710fc4a9463f8e7a18fab8cc021003601d2b8bc8870a9111ce02d8472ae2b02dc9cb571399da33ac1b555df817a577ab88c6270d2e18eab87c5c70ac55c363848688abbf12acaef570b86520cac1fa570982d605c483d5707891612f2b81c6970c4e5c0ab82c2a71fc95c0e39f816b127d18fe34b863eae0305ac0484321887e0c82b7fc7070e121f92b7ec2130202083ab7dc6b92df544161549104adf702f4b7b56f9a80a051ab7bc5cb09810c861548320a98305c4a6056f5854a3f52b79c5c525cd5bc60b393418e7a4d02b6bc533030a158ab48c3412d215a660bf9698899b16e42665463adae13ba27bc4f728c55bbe0a681e4ad1b)) (q (ReplayFast.packedGroup 6 0x34c1b6837b05fa0c9494b83ad14c219ac5184325945e19ac52942fd8d5222d445992ed26a61c4c46986bd145e103c52940fb816a22bc04b8041290a1d9c35c879124be562416f80fb05f60c149f28a3314da291c17e8a6f064a234c46288b70d5219ac539836d8f761302192c615254229a217ec76704eb1f3426040fb816a22bc04b8041290a1d9c35c95c7254e497cac4827501f60db41be83712bee293c3e78a4684eb1d9c3c882df1426286450887bd05fa1f3c50f8a0d14361034392866b04ee18549508a1481f702d44578097008252143b386b90f22571c95380992b120b7c0c3808501f629b452a831f04ea29bc30f8325117a23149a988b707ca1aa43dd84230cc6584c9f343e594da1e4453987e5081a1c942df82770cce29ac2ec95e506fe29942ba81c513f10dfe3c5802908d6043c27943258c3e5fbc3898a470dc603bc531427594da1d9c3c887b70f9a29ccb0984bf14ce40fc25584a70da2071490f89f914d61bcc307866704e903ee05a88af012e0104a4287670d721e44ae392a724be56240c387bd05fa1f541f287cf088e584c25f84ab038a03ec54a8a05153a28fc542866b0ae2405c86a81a7224503ee05a96132b8e061c0e280fb146228f44f98a37145e290c37983f12fdd03ee05a82df01f6298452d8a450cd6187ca9f97ee81f7093405a96132b8e061c0e282df064a102c07d8a8314062a6437988db06fe14344e7928b14ed03ee2058325049a187c07d8725067719ac13bc77104eb1aa445b88dc81f7187c3808a0914a65fbc45e88c50fda210407c80fb04ea2754031812e84e3010405a8271293a2a6a138c041016a02640a4925f012e5214ac48187010a578c5288271167e4a8c93f427185be09c435c827724d22a3213bc61b044244da138c26501a62a5c25e8621094e09c454686ef08ba17b45e3871b01c6175403d835506a64d8a138c6eb06e2088419d8853108209dc138806300ca092c12689d31482555c929549d8a3a52744e9561583265852c5fc35f06a20a1aa6fc2bf24bd5166a549458935714e4a6f945f03825fdc4d5541989ae137ca0c58bda952193424b46478c8e125ac5dc0bf26d562e605c936ab16f012425488f508ba1beca5484d728b162d6346868704c21802c59c88b0ffe5f6aa2ed48928b9526e024947d08bd503ea4d87f529b94ff60d893fca45f503c9179550b16306bcada58af895212e2c56c0c502aa035ac55c4c7098a0512b0ac2bb2c2962a611d989eaa7f54fc35453e5870657da61ac42327c91efe3df8682877b0f241de8c34b14f171c25c52df8916123439c499b8a3a141c4cd52978dca4b7c4694c3b8f3e1e845f043af875e0f141e08c3a99571e5494b8cab18d962961a98365025d628e02d803f27ee01dc952964308e560c601f9830b143133c2a1589f807e016c03c589d84ce62261379136a0c7059c0af906297fb2ff4c4447958eda1e52c1ec79f30795f3e02597ce87330ee41cc57e5852e5f92bfec4ab2ff95c7605e971cadd7115cb754437880610da4a8c4a512a15e860599358a9130324a444d6b82ca35aabcfc15f2f3d5b8e02597a08eab00ecb71444188821d52065c535019558be254962e8223015c088550b8202542aa8bc4a12a2d5176043945c8cef128433b546580325192a47c491291d626e3978496b133200c3fb9424b12f05d4adf58958b66559ac49c085007e0aacc1858918df61382c47d2352fe908d603d93c7282e08d4078588d8b7e45d2b66c4572d99622e0ad84a5034e4e7c3fa94db0002000ca2b4d379fb234dc69a93aab1134ab48bc5887834e2c9aa53c627294e490ac42c1872c56568c47a86fb007e01dc03a823703f661f427098838dae17b2c40c2b90cb561fe14c8226b0fb1304329927eb0f74b8c16a58798d0e4b8c9b05877802a31ec22e58758b964b9ac39c43322f954be313952e92ef1a741668976b0e31ae42e6443b863e016402b843ab0df1b5c36184e0b0db0a9434b86272fb961ae934962325c961a63888a9ab0cf02e425590fca92f1294a4b586580921172995d32b100d618e2d184bab0c34ecc25d985f8ab2599ac2ec71113a1566e057959ab0b71944a35585989de0d841d15857821a051a066c05d019a11bc0868bbc98f711b4a9d93de95ff2bfc28e8c7ab0ab0d4416a53c780324f1ab6ec29f2db9614e3ca984318e2141462d585182420624105525d82da49749d7584f82e2553ac26c0350119612e34a85f10c4e127433946838d06108c3c4513d8032007c03b4f6fa27a3dba00dc021003601dac24c16d2eb9611e20a84210421610e6559297308332acc2147958f2a4a5c65598408f2b1e6c3d0879518dd611621082dab0871eac6564cab8f5e1e7c65558418f361e4c6354cab8f5232aac1fd77b241560f63c9879d18c1570e1ae86db09dd0296ae180a4ab6b16b4ada583b82c65132a1bc4db286d60e60d893d3245e528aa8ad51302da5452c1bc51d14fd60d6b3d816728ee222c00098338ffe536a1cfc53d073d60c647a805b296e5ffa1ecc3d9275160be0c1982d856658eac15c175285d60a62ef9560b04f5584b1d86570ac96096153816b119d608e2fc93beb04300fc47a845d0df6607e2e985ecb03b1aac25c57df8c5a123402d96172fbe130c237550dad0e5432a1cc539010e50e2c0dd235249d6066a698496b02f) (q (ReplayFast.packedGroup 6 0x4ffc2294a4d8c4627b2525c5392f0522fe45f812a9493105418184529473059c0ad908c917722ec51c8f1d1e0e052c7994a47853e4592521cf670e7a3d8a366c6cd09c1203691a880c94830544c434a3994724b6477e4a3982c6054477d4a31a55e0a6479d489580662252517d0f5054a438a50fc4950051224e3c9889294235b749574a09b17e114a4f6d2cf13da3c840b3909293df0e14076812a93db4b3c0a8815b1e6d25fe3888f2092d725ac0ad81571e2125ae7c1815320f522560b69513285203723d3c7d508a1095e2b4977104ad09ce4f689ef0f2627aa126c37d049a09ca3cbc7a70f2e2e02429c89510a524d654686191535237630088408f3b1e745c148d396e22dcc3c98b74916722cc3d2879316f918e67908f6d02ba3dfa121c21504850de64988923092a0de432e8639126923160ac8171219122fe09788bd95f6515245bc47308de12bc22a48b5916a5da479048b5916a42e40b29092916b05640a6910691672dec5bf879b1705226644c9107217205448e748999132424c0ae9118913305a40a790c890d34c1449886211241166e434953d0c22188c5ee43bb8b36095c8ba437986f225ac4bf83bb126922563088623167121a6a9e8ca10c262f8242cc7ed0385214e59e861316ed210642086090c3618645ef4841908218443098bda90832f5c3118c9c8c2f185c4208c9b0c3a3272420c6110c1a327a30bc6090c2e186465047edaea604fa31cc63922f11fa615387432fe51f6e3ed8d031a2a05a468647db8fb637540b28d868fb7059c0b88d808adf1dbc64c425784ae15bc5b3857516e915be2b8856f16d9095e5938b250ada2cba129c25704a51f3e12a98448ee300bc26896da8e4b1fa442c4701808656fa37cc03f00ed08d603d93c726f608d2379c14b0dd7069c93996ae8dcb605cc5146e3a46220a4ada46bd8c62125a354d833111519ae2d8873d2239187e39e8b008c2b11b423785d104c61b749f0853d0c624e42307d4d32eb25582303c52d010a065497d84db304e1584b5e85bb0e564e02003c1af289e001cada450d9d5611f48d444f3af1e1332223c04f2b4910ee91b9440813702cc04d44238a660882207c71524d21bb432c438da9ba059c977437b835e525a129c25300510dc62ea802883cf1cbc3c34139871a4c3a07dc03100cd025e04b914131123a3a04bc0972372099c767409784d209b47574073816a22bc07d809700e61cfc3a18139232645fc35c96248273025c07d80730e8602d44578477231901ce02080b5290a22bcae38099029203ec04b818724be0dc4ac48073016a463c3a0837b234901ce14984990952129c8519185231e44e48cb8fef0e8216a40d491a500e6524440388912d5901ce35c840f0006003c0d48dbb1b720b24b56888f112a206c41984dd101604e4a3a83b307723a940f382250226099421d8072881f516c40d888f2d59102e86981af1f710dc687a874321e1025e05a8097030e43b405a88af012e102c1b891ce881b4a2cb33440b816a025c02080fb290a45e439e917d0d72589405a8097008252148bc95c701f60dc485c80830a4e1cf48be86b92e6645d40d491cb08ae58c423c888f2d963a6cb34917a87cb11dc85a437b8d7212f21b8c041016a521404b917901f6497c45783712c4a624c35c917d0e7a11f475d437188ee45c21b6c6c1253d0cee2ea8218867331141d68c60864b1b5c368853e85fb269c1f197f085f71ae4b994275ae2e228a138c7db0b9909460d781a721a10886253849681f702d4ae3804124be22bc04b94852b120b7c0c380d3010a09c43b392a70f221ae407d822104ea1da43938251152a2a6439587cd09522a0c52d81c5140615c4af19175075a2932128c2df0ece1e4413a87690d720ce417d825084eb1bd4376837114ba2a2c1b7836c84a31d9c368872704a209d419284a70e5509d6393871f0da20bf439584a704e90bf62018405146109d63c8833b05fa09d454e433b86f60cec9488a3a86f74a4454943258ece1e44950929106f6181c52c8a3b064a2a4a1bdca5714722a3c192c87126aa57b2128c7270e3e4f943b38791145e0c94529840f0e56236c25584a711320a449508a4b04a2292219cc4270ece1ae416f831f06720dc43b48275149e1cacafb835306a2494a1b8c6ed0df2293a19cc7670f220dbc19c87690dea1bb452e8a8b06db21c41d692c928cd0ce63b387910e3e0ce42018871075a5514434433984ea297217ec66704ed088607d8427016a22bc04b8041290a1d9c35c87912b8e4a9cac482df01a6021417e831f06da0dc419c8a112fde22fc963958f04424a8452b437181a64a9c1b6837b06e2100c2048a4514c21be4393876886e31d9c3c88371141e187c1f287690d8a1b7c3618713118a22dc35486630c66102c25f84970b7e14fa205c6630952129c61a921f2cd50f96368871f0e4e1cac52984ab094e09dc90f866714950dc6afb835306a2494c25e436d8ece1e4452d8339149a1be4afb876906a60d44929872a86730dec19c42fd81f60dec05a88af012e0104a4287670d721e44ae392a72b120b7c06993e505fa296c19c8a4c85fb562405a809727ca03ec1bd88af008252143b387912b8e4a9c16f80d305fa18549508a5714920ce6372833885fb562405a809727ca010492f82fb01f622bca4287670d721e44ae392a705be) (ReplayFast.packedGroup 6 0xedc35586cf024e0d3c1ad821b05121b1c359931110810ede6dc812703160a646d14127889a34140c586b72f5e062c1498127062a0edc3aa9136824f1adc6dc86b90d6e1b5436387ed024e1d821dbc34f0d8e1ae498886b10d9e1adc0c582930db20c543aa8934824f1fb40c582931b2e5db43aa83130902062c14986b70d720edc195832907ea156c0cb86b10daa0d3c36386b926220d643c4835d024e33246e08d791aa60454b8f89d48fdb11340c5829306560ca46cb875506260fdc68282a71b4d1d561968329009608fa1dbc43f076d120636a86c70d6e1ae43b143b78daa1b1c195832907ee0fd40c887608317120436c86c712721adc0c5976d0ea9062e24086b71b7212041db89390d6e1b1c36c85ed0d72062c36795ab06120d3c988835b11ba36d21dbc7ed09020c24186893903161b3cad5834f0d8e1ae498886b70daa0aa43b18dc11b4e36d439f83b718de184463343b7876e1cfc6d485f10c4632924cec99d131d24e650a97a51992120452e89390bbe1fb450786270d26530a507c4810d6e37f423e8a0e94bb0d6c240834f051a1adc36386d90bda1ae4988818b0d9e21046da4a158902113636c86c7008a113493f86b70bd9283e35b8cee9273012c5348309211d24d62f688408fdb062c6de460997862f9c3cc87a90f5a325a286c5a92c9912066d18609031629746da84812b565f1c1ad835905b61b1c1a784770a1a3792304c693031629746da84812b561824be3835b06b20b6c6de84a50fda021401c89350c2629da49ac0af14751fb634987ed0c4e24d23f6c89d114e21ecc0d87ff309600040468d0e8c13297424095ab1b6a283c1ad835903160b6c69c97c7031635242f88bb317da09a469687ed0bbe194c6a2984b28f222aa240ca5d1b6a0d6c1ac818b05b61b1c1a78481127218246a24939890229746da835b06b2062c16d86930d8e0d3c1ae893904de013c4548e070c131acc9888a150c1124e62408a5d1b6a0d6c1ac818b05b61b1c1a78cf319de0b34286c6b326221822240cdb5141e062c34984810a1a24e46798a8b195e189c31e889d114e48d43ff924f0002023249cc26f009e22a468e97c7127114366a48cb3150633e44c7922d2485120652e8db5031618d435d8a0f06b60d6416d86930daa1b6c195832914c2086c52f80430bbe2854b9797b1056a01342408cb31a6e09bc5d98bad175e18441dc83ad0a1a2ed2240ccc904de1202530c635151d29760c586ce943b02ccade48c7a6ea490a421c2c114410936370824d0f26210c46395fe942b5f1c6d14609942a18243088bf10ca630b250acbed1862194c30c8c2a941f062c1a7835b051e0a241ac82db141e368c11b818b065e5f1c4af823b00d62882507c34f06b623d414748a9859a129405247ed807a5ada3ecc05530351f2e194832f24b114363ec87cb17890ede195832917760cac19483b307862eda0c5c6ab1b72062c1db8045151e113645482ab062a5cba1dbca6b03161b6436386af1b6a1134059850d151a0d3c1ac845306b60a3c36a86c7065a0cac1948043047e025415a8763076e33dc8be8d9504de10ac5dc43b786560ca43f68da70e7e5f0c62783b718811fb621684331afd14361a7835908a61b1c1ad828f0daa0cb41ae832b06520cbc8b78d7d151e010c11f8095056a1fb428687631ace053c21797c2889b0d3c1ad828f0db21b1c507844d2b7a17b46cc8ccf0bc22852226d16f0daa1b1c1ac834f06560ca422687631b861cfc52897ba941f0d3c363931106b60a3c36a835906522984ade844d0ec629741378a1b141e284c50e83c30f5245f2530c6d90d8e29842f68a939436186450a4a8f8db21b1c546c5ed24fd297667b8a5d19a929de052804d128929ae0c584ab0d5602bcad186d90d8e1b6c47a966714c617b411b807b081a13820c5c6b10316368a49ad3750c79062e53586af0d561ac43498db9031624d413297a5065637046bc96f1086636b417c88470fee23fca938d532122359249ac6b10d561abc535818b1b720d6c1ac834f065a0d741948935007a08fc22e976f069e0d6422982c306b20d3c1ae8dc11a5e35e4b7884331b5a136c42f812b1aa6070cbde8d64926b1aac53586c70db21d520c5c4ab0db21b1c0c5826514ee1d562f688f4831702e42558db903161d546e086d50d8e12ac4318761017224d43fe94bd309a35446ad8a770e7a23d411b8a2c926b22946d6937527911d5605c90fd1a3234841a786c726221b541ad87611a261cf450e8a2d051208dc49a418b8daa1b1c1ac834f06520cbc01d87552e7a048426780f10292062c0c48761089a2a346908a5d1a152a3604787fb1aca36b44438dc10e7a5d4253bc0b9007a1b1c36d845d21fa01ec09084e094d71abc35586b10d2629ac6dc834f06b60a3c53b8cc9069e1b1c9888db504de3704682933726ba1ff421988a51af2190c9e487a90f5a36b42e38bd08903029417a8481298a211a545c5df06b60d641a7835d2e2617845348cc494ef29dc6da4a838bbe35042f08a691a5929de2ef85e114d2365a535c6b11b4529a602596b694cb11dc66c4a63ac56617c9684a61b13a0d6c1ac834f06ba5c4c1348cc494bf010cb5b4a5194a20eb452f4a5d885a5eea52dc18d276529662f3945894af016403b4a5594aa2cf43108b7894ab188c30e8b3a94a71914c0f4a4f8626))))) (q (q (q (ReplayFast.packedGroup 6 0x27363888968928b012423180cb14b121361918407109a244a49cc42127a124d621096aa92271ba41e18336916700fc12989789033043c8a247cb898652ca3b8d42d0bd24faca69855d2c4d1d5626798288e3349ecb5893b281e703cc07a834103411a2633187910d361dbc9848ca30c22184c654839117c5199e25384b88b13031440c455b8c4e129438c43119b46049c2408311007e156c05d96692c4a12f4482845d091e12a42678945009a1f2c2c486890cce35246fc98351b251a2669c8ddd306a360a333d6690ab6049c05d9625120a12f42548481007e1174267848f128a01343e58589065e0cacb83835d06b207240a384c10b46199c3aa87710d12220491a88b31a7e5fd46b8475589ca3622333c32f0656049c05d9707097a12a41ae83590902156cb349625120a00fc22e84cf091e251402687cb0392051c36a878f0db626941ad86d90c0a199c3aa8d291ac636223aac127017658942ad9669097a12a42408905007e1174267848f128a01343e584770ee2244a2c4c35d06b2072436a878f0db626941ad86d90c0a049c6c28def1bb216243aa86668f971b541ac878f024e02ec26085a306ba1b6c4d286c7069e1f2cb7d81210292062410093110eca01ec140979b122624d449c84771bb124e6291854511161ffc04880351b2d24d609398531bf5244e6f08deb1bee37fc459c4572a2d156e01f8481024e1b6c1ae80bb2cd223d425e845d091a123cab184a9128a013436a83590f1e049c05d84c10db21b1c1a786db06ba1c6c27085c70b8a15642ab812b00f60a042f6967d089e22cc2ad98531a9922ce09389128ab75e7c09389eb1166365449a8dfa86230c442ad8da2926b045ca274913b0a635823b8c14902ce5e7c0a694ad1ada24146a747558eaa06bc0d48d3d2dc2349a3aacd3f1bd2069cb708d708d13059c195832f2cf615142908527028e35c22c0c2a52acd156e240812706b60d641a7835d06560cbc6a097130ab6129cb1284b9017a168c6c685811bee58346f5816729ba046c3fd882d03ca06940d38b651ae516066c684a7281e37ac4828d5f2f3e51ca2adc34f06b60d741ac971308f23782235c0db0a260352220c77d207d0cb606287708623368c24089130112049c36c86c706b60d641a7832d0db60d741958329065e04bc2ad86010d9e129cb1284b90b460c4400e8017010e124c24a846f08ba070cae184cf2c1a16fc2c384e10d1a03c416482ff25fa0c040a4968707ee08fc39d868908d64f642a54311824e1b641ad855b0c02129c25c86cf0d8e0d3c38d831108de2514ae1857f009650ac14685ed17b10c4609386d906b6156c30084a70972168c367835d12260d3c097848101121b1c36d8329065e005422e845f099e0c442f6942b0c5214842a684e101e20524220943b0b7e16040d0868d05620b24344846b27b2504a235c35d069e04bc363871b08d51a260168035198911ae1ad834f051a049c1948d3d1b0a33846b68d9f1be6028408d826d1876288a220c5a30b9a1104bcd956713990c4636c835b0ab6180400a845d08d6049c25384b92c4a1b3c363834f0e36244c24097cf06221d5414982a906161a24b0696f30aae1b541ac8345024e614c6a68cf71b2a37ec6b594728d13168c1ae834f025e1b1c38d80890daa1b6c1958329065e138493680f10292068404787fb110e1a242df89348d130524267835906ba0cac0e4968728e22732188c6d906b6156c300801508ba11ac0268127094e12e4367962512261b541ac831112721a241a285c513a91a2609384b90d8e0d3c38d89d52de6155c34449d5899e0d741a7812f0d8e1b6c194832f09c203c40a4847d139a32cc65e947719cd273669e8d8519c251cc6f44939af9e0d741a7812f0d8e1c6c2408089024e1b5436d832b06520cbcb0685bf09c21d8407896a5034224d6b36858d0d13049c23e985319ed156e363834f0e36049c36c86d506b6156c25396250b3611b423884b906020a34ae1801d0afe5f3c2c384970d1218ca489c1270db21b1c1ad834f06ba0cbc38d80bd2c4a180403084bd0b36185c247823b05191fb654889cd14f516262728de88ab711f453244818902049c1ad8359069e0d7467c85892c1a241468b8cfb0ab602ec05e8caf1a020724b1496772dc2200c67f881b0a524f322c4c481024e0cac1978589034a59dc68080bd136e5c1c0a38bfe8b131204489845d007e32bc09385892c4a5e622c4c4811226117401f8caf19f2013c0248cfb002a344c093832b065e02f4680979d02c604543f684a7289a20ac25c846f1a2e206c2bf858927a6051c67e49138902344c09386c70db6133c2ad80bb017a33e468096772f3a129c25c85a309c232bc0278d01069e0d74194832f009204bc08d80f10292079446ec82b1052269c91a88419226028a3f6c04f024e058c08a923f289a168cc578d168ccf2e745d086671735156e24081272c4a343c23b8d1889031b1c36d8045016a01cc04c845d090215642704481824e1302226c5c709810ede3ca984318e5062e3639540824f36d4093818b05260edc22696e32f9511360938da3076e062c14f8db8876f0d6c1ac834f06ba0edcbb7818b024e0a4c1ad834f2b460a3c3aa8d96876f0edc093818b2f82368a1dbc3b72f4a1134059809c889b0d3c1db86b306b2049c0c5829306560ca422983f70ca2) (ReplayFast.packedGroup 6 0x4306a1a875f2d3142f620f97d50741424e1c182392569423e1618adaa0f70d7c02f878ea0c74d84c4d8344a07f2f64941859aa05f00cc0a98090a05b3b841348e949f7305347dc444b91ea112cb0b4fb9a7e25fd241fc83f029a4d6a41fc83f21193d9e253846f302611b279dd3bf08bd3cbec4e91bf04de09b48a1474587861d126c1c1671b053c7621592ee9e0f139402a95a49e073c0c8fd91bb0d3a4802781cf0323721a548de4f038d321a8c8fe4f0186aa4c0277ec161029e40ba3f5c14f20651d1637489130fd61d1277dc1812f25110e22187e0886b0e2421a823727fd3aae47d958c9c0f119c8f54dfb80e256da6fcc3f325e137a6b418f5490b3194435d4417882e040442c48619dbe3af43a18ece8e27100c43087129bc31c1c38487de9bb30d541b2828e9b872694086859c8e271c8c20183b3072d0fc61f887129b5300dc6d448c1892223022e4c1910b9133560b38cd486fb0df4afd46b585621ad25dac5bb17691dc6bda8770916f016c45b43bd878a0ef26cfc7a11b3d36560198d949b8312acc0e47cf86021f3a2c8c4c90b21017e257805e9b6b1064b6a4133877204ca410c02f104136b605998849b530a849154da780665bb26cfc69330813666c3e927a9b2f058c9624d95854e5c0a418c14b1061364e22b96ca9b1305a48164327ae7a0c9a115c2950455361e0d8908c9b0b08242294415882a5cea2c6c58d07410b6621282d892270dbc4894d83835e50f2504c38914111a46385836306ce1c243484225801e08926c0c18d2b7d1af629b86bc9aff016c02b89a496bb0d549a14b57807e14d447a989108b92d565ab8b550f4a2d625adcb5b075a0f0c5ae4d7d84f654626b9c16b2a9d35c61ae834f02592a0e31484ab150535be24d8055035e028c6b5d44924cd359e277943913493486293956e8a37146c690816502d205847834d658956358e67092830d0d358623c91d89abf2f7422f4d5b8c9a60826a9c387253603d269cc3f31a71098e02d82630c013546b33927f099e177cb6c85489a9f1a6414f88a9059a0004931443b887623fa12ac38f04a934e62ae93d69a6f03a49124c13884e1a4c17897d88a3740e46908efd02de3cca287d2a90a1e146c6094d2d9e02058c7ae4283850600f403d801b070a08fa690cd2120c633547b54d21a0723cba68ac08700ae5ae2686d667089761bc9df4235807608d221ac389060a112a202c40508692d4e296856296a32d4c2338b509a1741d4728847b20d133fec4d94fe99fb008c00b80f099f7158c0984cf984064912406d7f5101a510a67bc8fb2d11338634382610d19196e2f4865a99ab058c0b48f02999f00d4150808c99931aac2f64cc5835e52ea651c35f0391327614995a3142328c45088f52946328445184be397ce2f8a49ac7112b5d095612a893499371cac3b04c998d6e55b2637d2fb252a4e5495d45c98b92579a543ca87150a1ea45334c63ac2e134c26c88f500b600fc24584930a6230b49dd94b70db90f96934962308c5054e0b683e502a6034c6318e671ade35b447a803f08ba04c4c3786fb0dba130ca948c67a17a11dc86443e582a6318c1f28e5e801748d4313885d0016493a1f2c15f02a642341f296511f6e11dc7da43e58292054c0af908d07ca319c33180b90b8e05ac47a85df098243f45bb848b2e1e31bc612916098df05240a9815f211a62e463380b90b8e43f4245970f2ca200fc22e84d309da198cb7d95db2612326423b90d118de436a64cd0bf18de431a633c15f02a6423405c816b0292319cb2895df1907436423b90c498cf171c26090fd091612acb878c2521750f960af8153211a05ac0a48c672ca20f9486b847721850f96b288c830ebe0f9485c4c838b8e02e4b878c73891612ea637c5ab0ede325c641871109ca4302633c15f02a642342e38c6301a60524b428e6b1cda1d7c3f9970f2dbe39a4245853109721acc3558e712c461e1c73785ab2b59318e0a98c3b88fa4282618d3772d1530b6386870b08d9197eb1b865e985711f423c90c0984b1d7c3ab86ba984711f48644c0f992e32643d48c62981b17e42ee4bffa6ee4b6a5f6c35506a20722325c64b092d2f9e5f38c0d0f26302a5f3c79f0f3230825f1cc25181e1ea46114bdf84d25f621ecc04909b60f625eed4a929e92f6e0c995b897af129cc0a4bc58a461cf4a184bc383025e9a4ccc72b133116462c895789777105c0e44bb98a4612842444bb78c521aac2074bb58a5a57c25d9c2b3013d2ebe9b59174975b060c05a93b2974311dc89b4b9b816a4daa5c1c53902812dee254932c941f189c5074b77853e490c44e88a7246a1ffc92780012afd2dce4bb916096db05fc299899329120722372c03f0dc929a614c826714d12d962548496967f0f9c2274a2f945e3caa09bd551036214a4062813710052cf60c0963a965f0a7c59790f4967312a429a8496965f0a5c9ee90e2960311f48794afb89ce1732547ca8f17021e8c5b84a8f8f3e1ec45ba4a8daa4a0722545c69d04de57122fdc0bf0979017e02f85fb08e12a0e355868c94f71bdc53bc4c509c1169e29193c90e7a169c535d4d7114529a634c95c4918f1ff445288c694cb03fc0954a618ab2154c2ae92dc94bf18a4356967c94bb49ecbd693b2931f0a944c74a2389b24ae250ac8f50ba25ffa507c6951e2d275622e801508dd)) (q (ReplayFast.packedGroup 6 0x1d341ce8c049207128c9fe47ab98222b6a3d2cb470f4a1eac3d78a9a8f4b29bc3d28a7084834b3493c82408803100448147b1a68e5c7cbf087b115390e469668391048125ae4b58f2702a640d2495ca9515321e4c54b451586a21c6a23ac93312561454483427b895e016c23a803d00f24c64117881904f51e7e00c96a88ed71dacac681408f371e6c3cf87af0f422a723cfca950f3e2a625a3ca97152a1ea4536416f82de45f259dcf012ead0eb61d68c4d187e0ee46354b35821200a254fca9f16c22cec1728b4a953f2a7c17482e716692a7e59982f1168d276694395e925390ece5ad8b4d16b20ecc5a748d385ca27623ceca9f22725f8c53743c18f320f023cbc8d30f2e1e745bf4c058a6e5afa5f9c63917e52fe635e884e8f33303cc1e8c950f32317a23ac70d08e90f061e0917c97e745f4b8f8a9e94a34d4c9fa87de8673291419c8c50948b29141e183b91895291661b83b318791e6e5368a6f0f3629ca462cce105aa1a321d6cc3918920eb46294639af7229441d983c31489142631c88c52172056c8e743c9884a108434643c58dee4afa1ded40502810ed6499892d0a12241a0b7d7091e2205bc7c143af875e2fcc1de8c41076a313a1dbc795076e32ac6cf87a518e10f065fc83c5188a0f0463043c587920f1461e4bf997f2306c1e18c04875f109c1d78bf287fb0ff41fd83812579566639b83a297a74a1caf483a297832f4c5e0558fa2c20cd47ce4a7b94f6179c53b9666aaf3515c93f5563808205ec04f554f8a7e1314b33554588fa44daaa0c42529f5197e14997cb0cbd36269b7809097a72f4c3cc8bd495e71d046c4842f034a2bcc1e6553f9cca54f6a118e4e9b07013c6c1552b852e5deaa92c033209129060d38a41012a2e42286c7fb110e20b43fa887902ce06bc251850d2cf5486e4158829103648d490d551d8076227aa8cc03b0bb2227aa8bd45711e954260d79266a9ff16cc08b8588998b09a466254ed89ee5932286c4f70a19044601d95250221539693991d6a9af5f947ec829b1fad4526bf2913f05364522a68c05f254a627c144835509dd53169fb93a300be491a6d4c1712a9e496c9e24b6b8e222daa5cac3351ae636a45ca87f89027054cbf38f9e81b700dc19a822b1026036aa5fd60b09da14bc2b254bb84a60a22a5bc03527db149c0ad952aa183136c860481f893e015440f40038e0a49cc00193eca95f11444fc475986961bfc3ac8564865f0cbc194835d069e5e52a52c82d2b69498615d92609b0f06bc6c3478580665c020dec1bd0f09495635e92548b6b10cc2da81e8a93b00d4a1f53e98066057c9f49440903f069c40f45dd80921772a48c1673129519e1ad928328cd5216144903ea8f31e043bb85cc90d3021c0d08868913f021c44f54778f7653eaa38c60128cf61ec3455429857250a2a2dc0af2475293e1c48a4ea8b311dc77b5457810e51fc24b523f8d4e48faa1ac4791dbd4ae623b92b894f7558453d8658851f0d3c1ad828f2e5d50c61af928325c550a62f49250856f18a415b865aa83b36949e85413810e032416f831100960aa41a093d12dca1794a84431d82b6397a12ac20f0426095418e540f89b650d2832c15f02ca4192a00c15f20a14fc614093f0a7ff0d040c49538a7e302dc4a953c182ca4f029f2c16702be41e29e9cbc7207d4f461cf884f2ce14f060af9066a77b059c0b291d287b3136c1ec94348bbb213c22e4463a72a012c23185dd29a14df63a091788a8f149c2a3537b8c5a52929b1c7e922e94d86a118e5ca6bb0ac4a8e535b866a05ac06c5355818a1c129a9c7490fbd1c4e1d98712a6870f8c4d3874326be05bcbd95333a15e48bc82f532d82e25d1a988c5271aa111061379310852b1af42204225806e05bc14a8335044a0a5419a93bca64b1bf4ab0531184d2391a382c0550e094c3e0c9963a8efb12c43be46bd89621af2980c74322f91d5626e95ba8e8b1d54bbf45258a4a1d1297ec36906c6070c4c644d5896214b44c5808529ee065426a94e4a5e310ac41852ef88565a5a114d2b522de10bc8b0400f801e08a296ec743008a599c22f84cf0bbe4b4cbbf49958e86265296dc4cf2efd4b660bd92cf81925172964d275059a5eda962c019295d4aee23c8ecea57311e471052afa55e47e295ac42b30e549562588f3d24aa125a731c16902a2398a957c1a5034e53848664083810652fa356c6ad05621d34a7e52a98736051a953c72b0a7d27a60d189e8a53f5664bb547058e0a500294bc183019e53b241dc6250c791216c3784628027004c242883b044d2386210933305b5207e40f88e0a52b052404c52918e6e0e9a931c8851022036292cc70b2e19491615795468f7b10643de94fa8efb1df46b1523f885a0be2330c5e90cc148de0b8937c86931bfc1c18348a45709649414b9590225a8a5c9d3c111e92e2e0d884a302b650f25c3c62b092d2e165c28b8717260b9c5cc4b85972a2e141748b8a972b0b941788b94a44b021c29e9498a43f1bec99251a9aa5256ac47a96172c864a94c4f517b8a4e235a8a2c19529c60214299823181920104a2f8141291207245f681010216507411880f098b307ccac64c5598aa317c27f8c5898ab145c2828c54a2731e643cf8a9a81bb15642ab83fe81b3037400180d8a247015424f9457000650fa88ed7df287143165f697650391) (q (ReplayFast.packedGroup 6 0x538cae7810894330b7cc4e828b143119de2f78676a08b04648224c098c9e3022332c8790cc94b3ea6a8e4ea07b0644158875f207a260408197d69cff020431394092a4139e6299817f259d1996291866528d121c64388e7f1cd2069c71c4e639cc63aec73e814f1ccd398eb358e631cf109e616e8361025a611a121c27904855aa6228822915ed5a9623e8f608cbf197cc0c8564ad4711f48e3563f832258fa40ec2a51d191e16153878488d7031401b833502aa230c40e881108d54a4694896c527215a6635e968d81963032992c34b09b24c92b45d7a9219951d60d3944b28e95a260d3840aad0f5d3438d568588ee3de2b41c78b30ae13bab3bc1bb2d19453e15282a7229d59ce93d980f057d30367ac93ab09be3034427566b82d20574846564d8236046481b56378f1613bc29d8140ac271fdc40d96b329b5518e293953084b75d3412d48719b0e518a099c13310e157b66168b868e6b1cd4af6535382364d4a5c3c5e72c252d361d1873516992396c5288e4928b4dec4a28b87109d517629c945c93d3146c4f440cb89ae032ab18d1352c4f4f748cb559f9006567c84153018e7a4c02686cd0d24fd584ea0d9456abff133cc324171854e05c2afdc4791eed57de00c845ea8334fac2f49418902f5a8440b9442a4c7058c931977eabe3135c26f9450a5b314e496c413782ae04daaf6c737092d4fde9fb973490971a64c0682cd114e212c9934d6b82d216a46b552c98d324b22a86c5392a1935ae0d78d6b06f5156e22b85230ab557a69d592f8815702ac52d4c4389ca310a3e5c05b08e61f2cb0b4bf7866a13945fb41718dce121c0b8422b8bc208aaaf3c051297957960198b948e831cfc3a091baabc7056c84d55d9ace62202ae3c649092d4da614d9368a6bf0cd40b580d494d71d0c535935eab6f0a7c028808ca8a7029c966c2cd1ea926ce4d99179053e3da2464c8c917fa3d4a028c7fd00a21fd217bc29b006605ac17b465d8e9a197293cc2cd230d36b69378dad313d42d693792cd24f249a4a294c87990e141c85a55af8bc24f22ad6c16d0e7a4ebc6d387fb090e5c5aab8c767073e1d82914c2cd23212cd6267957090bb4dd45bb47e388de56c459a43ad8fc61f9c91483870759202e3a184570a4e2174440880a918f0a7c463808e8427048410955998a4e156aac9c5270a4642faac6d51520d94f2e05282f500124f2c42345fd807e585c47a805b0bce13842619139091e11ba242d5a7090a17f2ab8c5df17292bf6062815515f955bea58808e818f05fc0635537a7c223d2109c1890425531624585c88ae315c45954051909222c491a8050a97b0a7ca5e54639c5a06a471554619b0e028a9fec5ad27e94fe6a528806a7ef5224b2d9690a7eb128c294814f24365a9a9ccd4891519031e9cc9489018e07222b9c35d06b654da1a6c46d2a760d322adc55b24e9002e2b9800aa77b11ec8ed53a380b6038c07498a8a727395c08b8e82a6a704648214bf18a3a2fc26c1c02d1b054d1e711932f88fa3e2a366c6bf0d9915ce4a88573292d4cb671d85e11c5d4afe1348e86a52f2c0473a528784d21784c3f5259961a1474648522b9c2204a47068117139d487e0198e4ea273016c26384c3116e00a2885c115106121ce977803327f220aa234c87308d140e63938c7081ef1e2cb6780f682e305c481c50bd807e599cc378b92a073564c91b4c138d8a620a0dcc1b90736304a372d61711ea49ec9d190390dc942d62828b14a0d306bca305039846e531252bd2832456295a554c05508750a1e0b08aa884a7094c143502d8a465242815c2c1137d3e0e1c9812c9e4f2fb4ac64b9582d62e52788d5d92c99379e5138505145536b695188f494fb273c2838a7c990f2c1428e8c869b3f00fcb05845c8693040c1a48078981b49f46064ccfa65e2dda655c1a72d4d324e2e893be8ce7016c95281093151173e01f805b27ee2414ab8931886ef0a748ba434d8f16518a127c1311821014614f86990c4e0b342528b771a9e493c4a89275292e0ddc339824f0b9e0144208834c9017151c28585488ab7202c2ad4c718ed249b49c94c6b82424ffa330c2ad0cc1317e8aa91cd066a41c2629c8f50dca585a628c5e70cb1313eb11926908b531366168de6969f31345a78f0e989b054c7c081571e49079e0f387870e62125a624c9a711c5311664996c718b92d2e3a08b4a9883333c92d932c8f5712940d895212bb202a2287c50f0f551bb66498ba30aea31fa1c8c6ed0721304e0bb8142969f41e40ad903294db5f645368c13169d29b653682e5147930be2f88c2e969b5664925929c952f2a5c5a6815320d12766b6289d8987f122cc3c481f82a2207a61ec52f252d30e6c4e902c907f022441f441783ea105a61bc14d0dd510d6182843496af14b45ab4c1ba77a442a120d26904810f1638483c498231c3490f4b7f96fe585a607d7632071301642a90bc8c2b021c30a400b8102002a079c04701e51a262b48688946318d4518484d86de2132307c4910c1d22ce02c88b28ab702042ad4a15942a56aa4d5c08713552dfe9c18dac96b30d9c5ac4b5b83fe07ec03d4b5986c60b5492c4b4f85ce28ca5a6ca9702b6054c8154a9d953a05c40ae8f1a969705c4ab74b478d861b443b24a9d9ed242d40ad91c895334a7431c4a979ee63c140ab8f1a918b10544624a958c52) (ReplayFast.packedGroup 6 0x2c6e35b960c843b08747054ae9922e079c58c421dadb6129c10e84a50cc62ba4589c9051ece138c3c5847d039a3e1478585ad28e651640a481610a6603345de81451eda0e6c0e44ae99c42388c70985e1094e073433189051ece04a4706811715d22c2635c963895d3387c71086631c4e180c388876f163649a4589421f960a51b4562421d8b7212a42968905315e4dac18a86b9061e073409496ef2e3e046c23e8f8f0b6e2b3c48a8adb043e087424b8b0915d21bf4529571f839a04a47108e231c4e38342f085b70e22045c587926916115bbe89b847d1c255b6e95c8e1b08fa3dda546ca8d10650bd6134869d05320bd400088a89def129cb1284bb0b8a1aea546d49f039a198c0828f4a85eb09a4166869d05320bd2210c465039a00fcb0b936b2c1611dc7b08f85059a06bc2728a3513fa10845464ef58cc63bdc0828ef4818f14cc0634b538b722d4ab6cd49f0176198c6298f4aa93f11dc7a854599e163e144118f20a84f585c2ab84c0a71f11dc7c24801809e4ec408d803104ce20029aac47923b526662dc936713322d4a646d2ab021a57223d5c0550f551e8e3cc8c5509fe1eb43d18c8ca0eb599c2ac93b29ee70b347a34f339c3e11e47ba4c158b56305263bd6ef0b312a2e0f795c885b3171cb8782d91b6a083a0aac0c502aa62b4a1388c29067198c4198a8b22323ccc23e84771cfa4434a4f91a895fb01d4ad880de951720cc3318afd16fe02cc0c38a8b1d9e11e4b8991d8951720cc57e8b7f030e02cc331971310662bf45bf9805271e3dcc16681870166011493d8a5b312e0a4c5458e511d9a3aec63b8e669ee72bf44198b7f030e02ccb6d8f732b1234327b9c47d1d5d2dfe7bf847d1c392bf6419866301723dcc0c3962b305660143f1818d26aa2dfc8089075219247d457e91ce96ff198c0c387e3271e1a74ad182930cc6061c3f180390172585c5bf8485009a2a44454538f88ee400a548c2650c46184c03d95dd15214d5641996db2db13dce7bf84772e1a3dca94fc69b271d20ce4199459253e198c9aa8e8108f25c7c88853558cc611dc9aa971fae3e12b29aac47d1cf54a7e057962b2b3622bc9b58149211a55cc94f91111f9a41049aa911ea53f02bc45795732b364234b15819926d64a7cb97973308ee3f1ab99c2cd08ee40ec8878c7722055cbe23b90faa53f58ac0cc80af26d622bcacd95a30cc65624a43929f2c2e23d42ae855906da13041d386b9061a576c5f9c78717e512b6253808524fe01147b3845d0df61c34ad884d3103213bc2dc84ad2c1a191452985d3024e1aecae893ab291e1de43a581832b9223ec67b871b0fc15c7e05a9702a8b3198c79b847d08ee38447988105ab562414b0b88f52c861744082989e90675844482883328b25c7c705cef708fa382ab8fc5c70cc65c5c68c8f611e16346c710804f023200bc9d88479100620147bb880f0862129c7b38067097262749ee939500964be435d845d0bca133c60893770e961724b2b8f6d315a3c82b8bc47d1c2951662e386632ca202e4a2c8f7726d6585c47a8f852c16569c2728a810a32145c4e495dd14fd3bd623b8ef4a8b3594423b8f4a906720cca2c8e212bf6549605e95a8a8b302f423b90fd094e11f470d4847a8b23bd2419d651017a171c33188330502211c7bb936b2df601ec47a8f851f1e5dc4ad385ab1501211eb2880bd0b8e4dacb7d95db08e611dc3888f750b562a12419c2df062202f42e38663108e4dacb7d8f8f2bb620ca423d65105be0c4405e85c70cc64dacb7d95db08e620ceab686b72df602f447a803f17260db43658787246610e43d8447388ee3df2084c05b0072021447a95250bca08dc11d921d021211ca17ac8a905ea002441988469cff12942d58e7e895b12b4be25713ac4a049cb84570daff646a23f1c085094e00e402d982b0fc55c2693f8f67008a1174127d86f049d5c0e2539860ae03021c29986472cad5bbe16c8596addb122ca8256e5ac56585c2ac8d98adc711dc7b956dbadb646b49f78f72adb75b6c9f79164adb711dc7bf56d9adb25b548d656d9adaa11dc8dc56d5ab1242f294cd2992a0d5b3ead8951cac8f0694ba44b8daf7e2e3212ac449299a5bfc12a5287ac8e59b23a0d1610e8245ba456c533115939fe2948e7e906720cc9434adf89a25e02151cadf054522b60c18562887b0aa4140835306a210f4be8427b895e489c2fc805b263200fc042927f2cce304489c86bd254a22b413d56cb942a460ab62c1a72ddd5adeb9281ecac03057cc58526389a20cd408b9262aaa745548e690710f962e52a92c9052c2e23d4c4f85e502090eb6b2b83aca96b50441a584d92aa522de78292ef1ed11f2e01a9524820b00fc45b94b52c0204141a985ff0f9552d602d847308de4f8424796b6916f56c4a5a88b6ad7f0d241fb4247848e590caca56bdb06a4662b5cd7a330695ade1a98a64a93f016c256846f09ce489c042927f2cce1becb2184e112f203a4075949f2c754d963fb94bc99d301249b24ce599d238e467295e71ca54b3e0ad816d259e397ab59c9af1c91002e91a800aad63174c93f56afa20e2f6c82056ad8262138431984c5092d5aae14982eb2c760524124566b80a24cda324c6491441036e06280daab9f0a5c743552185be0b5c51082cd2345538e7f682cd233d502606585371819411608d90448213)))) (q (q (ReplayFast.packedGroup 6 0x55405b8b958ebe0ac4547d6550d6e598a05bc2df0622285405b908d151e410489280bb26d60a94a11911e951f437c0a9975d08d711dc88940b7942a02dc2358a8f210641b4818936b08ae5bec83e8e7f210d2a3e0c8843f016e28540a985c72c2e4daca038981041e5becb05926f084a315454791a088d7285423588b496ab11dc83748b588ee412a235c191087e02dc50a803f0cc6054c2e388f513025bf4b7d90fd1726569c609926f01a2123c2ea806f10a505569958541106605540cd80bb0cc623d4b0b8105296a4dac2ef84cf08d61adca1384c10b8a588c5ca9041116a2d548834b95a1be054c8768b55866a2d5487c446b806a11ac8208b95220d11ae84690df02a65d742359178a1bf11dc81d446b82b25d74235912082ab59442e380b7006a198c47a961726d64b84b7d95db0982133cb05855d02922c1c35b811303f20db43c387a322fa437c86d920b02aa421a86fc11321be483e23b9072a1bf00d4bae90df02aa483a995c2df06221504419938f016e4cac29993870372171c81e9407807e2e4c3659232a65702dc995843f0322171c81e89812dfa594405b9137007e23d4b7d90fd1726295c6099269091e1754068806f10a6054c23b9048a71f44dc331810508ee439a9c3c17925c14cae99592e18b8e02dc47a8c7309825becb8792e10da2616a995d6510b8e02dc89b866311ea585c9b584c12df6576c269855d09da1adc583836d03f21e1c3d1847722ad491605a951ea0eb20cc06d821c9def16e4baf4ced903213ba470c1cd034e052c55088e1154d310e018804f04ce501a614c11b288a142ca3a4b8d82c251ca54cc11b022e391a143c117050d1c6621582cd0e32146405040db81b620063319589039a04242568a9910024e1c71d48019532198cac481cd0212200254cc6632b12073408484ad2ba2010c057962b2b464dacb0b88f520ea582c11b807700f6015caee8d3718aa2a647fc842b20012a663319245085611dc7ff47198856069c0a787188ee345142548e788e334caca4b4109839a198c08487192b1212b454c82cd171a4ec4404884908f257446f191cb0ee2602c8f44b8daba233b475e8ec50ee24b2476f4a99ab12323238cc109039a198c38c82df095a3bda38cc109039a198cac484ad2b1230a2375c4771d590c362d686ea82130734331963d02120c3416680af2c56568cacd936b02920a4c12881c505ae2e32186d63d22d1042633181cd061a0b34084963d008602bcad1961711ea295c11b82d715222832186d5d12c7a458448281cd00860214057962b2b46566cb0b88f5047a157411b823300ee01ec02b8a651a6e0d4454c40db861a1c640e6866301b6310c71d84ad270f11e48034c438cc6073406d8801895a38c423d8fe681b7073433180db226e02bcb158105120a4dacb0b8199200e4c947d2960b202a41d480085ad1885036e3318801039a4914b15959b020a2414b0b88f50292066426785df08ee3e847ff80db1f6949160e6810508ee3fd2400c1cd020a11dc7ed4719861a07343318719095a3bdc89b8c8d10023a8a77bc47708fa3a7277ac4791d4532367598479236130a623b847d1d591c6661480af0e3130a605796e4861b586c1864aeb822e0cd455d430d861a02d4a8f81cd00e604a4b81932524f62c1457591791d4a046c4e19185066a11ec8414aeb95d645dc751811b13860cd48284aeb8d2a273c5758aed88ee3ae24e7c11b04da273c18489bc95d717843318e491d3a045c19a85f115d6569c5764b05960a44da5f9c47d1d252c1623e8ae988ee3a32186c663015b02b4457803924be5254922951126d6585c47a94b520ea15741b684c1074e1ae4186926917e5087610e8f4c92e7129cc3b8470843b20cc06f821c92e324f4b6d496f834a572249ec4a725f2012c7b3845d0bca243626184ef06ca17fca9d40df81be22de70a884788fa3d42265d38f1ee90ebe9c083b7075e45f222ac5c52eb5037e0e680df1de910860d78ae881bf4fcc423803d039a198c21084a72a5256ac02d8ef7185a037c04381c705ae0b3422a89710b7212dc9658973127a1a64b4444558a16146428b896f121a57744ba40df88aa00a41bf84cb0b7214b422a86cf16ca5e342eb835306be0964a47953501be097a210cc8d108e4be448296172c1a1794269960b08423d6c6878d111ef23dd478282cd0c4e1a641bd85ad10062024403881b116220b4a469387116e3c6c7be95cd2e551086b068905084211dc7b08f8b1f0a3c2c1668699035e139408b8b051852542c5ce4c8d908e323433186bb0b8a049c25292f9120a585c26995b508ee346c7b08f8b1f0a4eac96485ad09ca1d2c7b696d728b156d62f293951eb634447ba8f0526ee4eac0d7837b0e96201c2b1882d029256d2646c6630d76049c546c5c5095214b44c592f92c2e134c9d58779191a165a423d65f108e597c14080bb007a0734331890526d6490403d801b003a01340898a65087a3d2c23b8f851e163db40b0944e843b20cc5468eef043a073405f8e15094a198cb6d936b1627129c589546d920a04a47a0c2c1142226fa705d13708ee3d0258dc2f51c41087610e8e0a95d3069c78f421d95d20874b6d86b72c1a129c252866316252ba610e96db1636129c35b81cd097224142e28e0d022e388470f86631c4e1a6c388876f15d2555c937878d1951) (ReplayFast.packedGroup 6 0x11dc332921521b61fd4152815b0121187e05e861f0f56410c5d04c49817a172c224929929992e860248d730f5f129c22e845f192631ea3d5c0bd136d187e090964b2ff623d4b0b96fb24d2582c30f86b71916321c34d918c8d132e848a8461fadf623d493481212ff6592cb0b960b160e02f49c5801d09ae137c331940730420db41b184390f0e1d84193853f092e12cc1db8c8a89f30b7c18887ab017a1a2427c86b72cb2589430f8ef52779187e27c847d017a1adcb1290ec89f302f4b7d89b70c3e00d427c935b277a5894349863f0f5e420c5f9c627054a5f723d7c4d12a2a481c15295ac8c7f482ca8a908689f31294331847708fa1ebc2538f670976138c2d18bf31892395c72982a50ede13e431f4c4982da1344bae8ed90a461dbcaec93c497e7396cc248ee68f5f4e1c34d8da68c3f44dc23e87af17e6391c74885b10e221a6c39e816d0ede187c62487b2a6b74aec9ad869728694ef6ac691e0a6b74aec23c935a9b4f3b1c6d38e4ea70f11f4765535b9dbe39546d3c627054a369a95dc4791dc51ebe23e8e968d130b7c18880bd0cc6112cb8697fb11ea585c01f86b72df6576c2f38a570d9a04c4b0592330f0e10e48ec87af23120edc34491828f5f139423b87af234147668ca91ab88ee4602890d13708ee454c8ab8689076d1eae3d58e7aa0871adcb128e8b9d02358623e8d609d032ee47674e7b9d3e397623e918c9ae7363c6b992bb23b1363eaa28e8e9ae72ee450793bc977311dc76047ab817a198c225970d2ff623d4b0b803f0d6e5becaed956d090a179c36681310b4613849198787098e10e45dc8c8b076e4bac344935d274e476416487ab2191322e8ff847723bd2ee68fa847723ad26d616f8311014626d45dc86b7017a5894b6d86b7017a5894b2c81212c2e5becaed960b190e3d4434d847289f3148c44e88a310f2221c2bb84f917892ee605e804917725b6c22e89b708be4efc2e88972991335ccb884c5babf638825dcc049017a198c090964b2ff623d4b0b9821280e4e2cb7d8b932bb60db452b86fb2c160d8c21c801d0ec21e1c5838327064a125c2598bb9076e3e3a4dac9b518b61adc05e96252db5316e4da80a305be0c4435b80bd2c4a596433188f52c2e00fcb7d84850bce49a436681312c1648cc3c3843917723e147bb8f8f09ca1ebe3b78c8b18b61ebc6444bb988e60edc23b86891ee926d6051821d136a112c05e84a51f163c2c710862709a257ecb1286930d7226dc4b98f8f1f0a17bc3b7978b178926d610e844b017a020433196db094e58947b386b9136e12ec30185a312e65fa423e8e0d1c46389c70f84d10c4e1c4439e876f136a2ee26c5c73d177135ce4a48bc49a2b626493a4cc79d5a3b1c66d8cd72b6d2dce6c78d8b224a56dc88048f791ee3a02599c6eb1d652ba657491368cbf11dc76540a3920a028a005d57f0ffa1fd4458800a85ef53e422f400ba46a12944a8800b292e1db44b78ce485430464007c2a11ae61ff43fc883910224d6cbc2800f1a2902de2d589028147150441980b701460bdc89b865f20be410472a8297235657142e384790d26199c836465f9d4604641d6cc4322d10bde05180b70a8220cc17b847d1c8e25dc72542f788fa150441980b70146331c17b8e750516198c2e383ad03221d7c3f9975f2e1e054c24584930a42197c166826905ae2cca32fcda319a63ac473081b10cbe232a1d6cb732fca35cc3fe88491d320b3434e97d285ef3a2473982cd0d3a171c17b87f32ebe3a440a9941f1cb90bde2e38e8b05ee109c2168e970ea61acc1d64cc788fa00cc6618a0f1d49330e7448e93198e330cadb40a3814639ec64c90f29cf7028c05b847d193239d247bc4771cf5028e05b88f70146410c8208e552a4a11e483650438a8220cc8908a0f20854486890847b141e54948375121aa4a11dc72740a3816e23dc2a08833224243cc05e93872b52171c21f80bd0322083c0d284a51d46013c0518479100647a49e5c7f7131d4e1e05e95a926be4e1c9c7c47923d14e1e23c96fb239636548f6535f9dbe3af46ca96fb1dc5448647b854110664484995ca0f21e94486a9290ed08f6283c8c250ed88ee3a7273fc4771d8d2bb60b58aec9a2b00d49af4c998b8e326247bd13711ee2e5623e8e7291ef549458240b78a8220cc05b88f7172a43cc2a08833006a129433188f5020a177cb9782cd0d3a09a459793ca972b198c2e380b918e6130468a819117293456b0b965101724dacb0585c7098223d401f97e51cfe43b405c88f50bbe0b1cbf286631a2a45a273fd7e52c2e594405c936b2c1623d42e384c1007e39fc876c6530d660f94aa14e7f8172594447a85df058e11dcbf2866322c634565bb952091ef23dc331938f0322171c05c8c7309822e56612970e91ef44dc47b938f0b8e02e4b2888f52c2e4dac260960b0d66194c93484772292550a47bca1502ab44dc23b9130816f02dc0aa8b95007e061429982df062239fc05d88f526d62e4c2ea8d1511ee007cb9c50df88ee43ba73fc5330372501a59ad5dd0fc9055605b932b0a8220cc0aa938721e64e1c331827d807e14cc04380bb11ea585c082936b0d6e569c26085c52c4615642cd828504fa0cec68a8a65278e5ce20aac035270e0554820910711ea2cd4b0b4155a70e285486f8a1508d65d740b58477220502de99585411066)) (q (ReplayFast.packedGroup 6 0x24f462d8f751ef23da429185a50c4e1a543a1815502e6032412d85cb30d61d9c7be876f0e2226c43d9425b810e3de410e8f690e8634447ba80bd0a82198cb22825b0ece3df43c6856e84b702f422486b92a0e5bf412d831e82ab3da42a08f1b153a0552239c21d08f2081c28480bd0cc626dc711893d08e6386a284c0bd273511ce23984772572346c19344738c4e1504252808108ee3db479085091015095605e85cb0d720952103c20700c6198c3d58970840f150433182070f5624f449f8663127a10fc1548481017a23d4b0b8281248210f49f895912df617ac93486cd0262582c9c28683083611cc3b083fb16b61e8a103c5410cc61eac49e8207127f388423b8e1a840f198c49e848111ea585c92096fb0bd6179493486cd0262582c00e844508e61d9c3c396ad076e12cc3d1415583625dd42a340a391024f12009c2070026028c0aa8a2b127e4a5c33191a92c2e133c5bd8b95223e44446d4910717ca34548804be58d6e02ecb2a84c1091a1ad42e64b958cc646a4b0b84cf172a1adc05d9655098212342e686b508ee443c6d49102945728ac49f4b9592ee5cba515d32b21e524fe331913708ee439c8d48b9482ab081c0098f3714563cdc33191a902a91efe01a8a690f7d081e1038013014624fc94b49edac4a4cc425d493fa1c624fc875897721e524fe8719617099e23d425486630176595462984bb097a112cc10836d2b4e168c2df8693261a61ac5bd893f2222444c88b82a50e221cf46528c210c260c245f2493f806a1294040845708ee4494a808627054a122449f8521249627b25bdd11908ee4432103c01301463cdc79482071e5a0b341348a2b1e6e340468184a90cc623d45bd85e3295211dc79885fd2b562514a87964312ad2dee79b8a1502a9081e79b8207145711f470849b58d722dea103c6630176314c0aac4771e61029623c90588027028c10380a50026129464982cd02aa26d414b8977133a3a8a3ecc2cd094a2c1414b942512ee26743fa87d91d89055633180b92e1a23d4b0b8bc91342582caed8cc302aa0a5c5159515284a25dc3fa9235249e49d4026959d20d928ae33195a7059a322c34f8a2b2319333e259849694571c445d086531455330e661942512ee1fd43ec91e0998744dc23b91529927081c64983ea995b3ac423e91be9927198cb868c89a2c611dc8b44c7ba35e2f5623b91be93431accb7b467788ee46b2009c9a1043a31ec14588470cc6387c70b8e210a46169416682690d3a004c7118bd50b96389c3b784771c363d9c4b984e30ced2f5670f8663179e2ec435995eb1c4e1dbc5ea40138d3a09a4252808105321784a538005002531ee331970d1893527c7a54ba18e222e842cd9523186511ce2398f8e97935c34b0b960b007e23d405c844b06da0484ace93c700f6007402c94bb254650841a88383160e1e3c078973f0b9606241d286bb058e0eba5e0cf61163711dc7ad49a1adde198cb868e0a8f7f61b48b740a589525fec2e0820713421efc58d8bc1014a0f2a5e0d7fb178225dc7514bc1aff63a6258dd7fb136b44dc23e8e86814b6274052495b9d12330c749802b199d1efebfd828b0b8226d4b7787bf12b66274621851d0a32144c5e88bc92ad6588a4add7fb051626d4b7796a50f7f12a4bfd85c11c2e388416682692ad612e471385b10e222f444ad8bb12bde49c49bd87bf178126d6bfd96ef136a2c6c534932e96375fecb7796a5136b5fec70b8b1b1c45268625480a3043a025c6c789a122ca029602784a5059a0a5cabe80a493433abc4bb8ece89f3025c3318f0309f200d44d089b5052e57124dad1b9141e46ea4d0ceaf1da2338c66f95b689f345648a08da11b3a59ac7474207936a0b7c18880a3040e13e230fcec71d963224761423592925c42103c61f017a198c11a87ab040e1adcb128877134261ac62091830d6e02f494f9188988311dc77a49a18d6e02f42e584492532258618f8939ad0e30d243bc5e709be4b92103c7ab009202f410389a130d61ebc6208877226e47b48f4869712c121de94f89388f6721dc47187b2988301243d78693188244dc4b0c03512c1310623e8c40927324e48ab4c41b0d60124331845d08be137c9df836d0ba21e1c3b089730cbe3b1c76187110e7a1dbc65649a1817a129404086630b96112435c8c4925320c7cb128293059226747628ec71d1a3b0c31385e10d2a58242d2889d134251a261ac7e5186a1f9a103c7ab0092198c2328c412df661ac23b92bb08ba117cab684df2c160db43c38761076e081c23c8c870d2e3b7a620c4570f56012404086b908ba133c23b92bb0b6211e45f9cedf1dae189c6c54961a3da2fcc8f44939941e47c211ac049017a0484b2597fb2c2e4e2cb8c807b2df6582cb11801d00b20a144b086b7046a31ec649918918822e848e58de3087e4d7449c9850992747845d091e698f744dc8ab8ba18d36321a11ac6b72ff6592cb0b960b02425becb118b070b4602f426784a50102115c23b91950a46139464386651102150c9e2873b02922a3c158823492c35fecb2596172c160484b7d9623160e168c05e938b003a135c26f804911ea295c2528663280e60841b6836308721e1caa683270a7e125c25983b7174247b48f8959322ae479c8638627054a1a540ad81b1273e25825d0cb070b4612940408457224200d49a584e5190e) (q (ReplayFast.packedGroup 6 0x21ec4438951278a31ea4ccd80512a525c6c4e8a0c84eb60343a1827492d7189cb2749618d3a3b7a4a9c1cd004d24e625489989193018c50c487582fa4fda40ac04b18e105560bd8154901700bca6747e7806a61b23d9c4a328c11e969a993928f1b00f485a472d893652aa07fc6d301fd1bc6255958a84f75eac13d46c785be2fea360c2df11911afe2488c3e840f1b1c10342b78d560ada341c4ab2749187e784808702a64c74042814b1e3e06bc775461582d22bca2adcc2d0c290f063f083c0846313645ff4155810e08c207fc6c92449014623b91c4804f004c0aa802701fe01449ee8663127a156c30589050009182eb0b960b0c3d156e331893d0622081c26d893d009602e447a9617271a2414090912d2c16007c03d871b18d608e458380f10b96080435d916f0ece1e92002c005276211f440187f7266e4e3a002c0051dae3b1476f855b1d9d001616684a5010211dc34e8ec31d823b1c663852316ee353c002860b10e9187e05c88f5271a048400f807b18d608dc9b489bf0a0e289a028c0ff27ba53544d797fb09521704025866300a2117461692f9315e177c2f28693024e1aec42787790a6e16740d2861f16ee197e752863f88fa467230fc4a51d3200b49a288030fee187c31394c30116578c523461fa1625f6c8dd4051935e5fec26d805125f2177c5bb919c897f11e48b1405188ee11f466b8cdb1d824b3c763829f00a2023a07fc0ff27ba198c49e84bf08c6136e599847d191912fe331893d11ea177c6448b7704b5123e23b916288c7198c49e92f90bbe2ddc231938f1dbd118e23b847d0485106e23b8242877747ec18cc47723b50b761218e99052301549278477100639549b28ede81ff03fc9ee86630b8212a435d84b88487487c66340ffa7ba12a42e080ff024e12e207fc5c10096198c07f92f9136e11742f2824304fd03febfd85c10096198c97c89b708ba177c2f280ff04873d9c2398c110a5a1d2c3bc8a8b19f503fe5998b77015339fc76f402782aa004c025866305be02f418880270a8202a43d580d101fe17a415693eb0d6e198432d9419048618b41b193d705ba4d7207fc6630f5624f428480ff04ff11e413cc47d230507d653c8a8481ff198c49e804b03ea16c497c845d0bbe133c07f42078d7e1b1436084df1eb102a69ee8663004e1eac06880a9009624f404092f908ba177c26782790b62081a13cc1f508fa18fa12bd62324d22352068c93d017a172c22486b901a22354148929b0de22582068c5eb01a102a602585410cc624f424280bd094a23d4b0b828127e644f400d97152df601ec2f585e524d2133c09886cd2c160074026844502261e1c3b092332d5a095c11f959106320cc42fa84b305924e9c3d1896b04f24f144408885246a204405480d9036240d213cd34b23cd095eb7d8281052608543d1825708ee60fc8434257a0e65dec8f342158966166c1db91a081ff020407f420781fe11e423e93bc81ff187c22b847717e64aea030c0ff00c107d632f8ee2804f012c01387ab03ea1172068c5cb01a107d6331893d0836136c745402788361eac97c8663127a009c22141b980aa013c72740278cc624f4745804b004e1172068c0bd08921ae449c971d046e0c7a013c0270b8e198c49e95a70bd202f4025960b09a65bec87e9623091e1e348e880ff0e5a09e4030827f12a600a40688179037211e423e820723d106e69af8aed10a5009e2e385e90cc624f405e804b004e08bc119821504f2254c18c845d0cc6569c2ef80bd2c165bec63996230f1a5b1c0fc81f50282054c42983bb04ae3d0c0dc920684f35d3413c4291817a012c2e584490d7212fc24686830fca1f9c14882ad055240e2148d6ff186a1f943f3831f0e4e0a44231478d960e171c745472d81fe04b2341c5cb08921ae461a971c8837198cb8685090836110a2b7cb552105110e45a905088370a0405e807b0226012cb7d90b52e2a0164b0b84cf0cc65c3447a95a70bbe5fecb05801b227a4fcc22182a9087e4fc4b30823f2bd60b74349833108364e9c0a980d9102a22942b7868323f647a490a92070b8e5d12341c85308ee06448ed456f8c4e18ec39d8bf50913463423b917e8887081c12dd18504ab11dc8ce4207adf605da0dcc6272df636540b588cf0d261a54ba591fe82ef05cc6ca917108ee45da0b9d18908ee46820aac01327ba055410e866302e605dc0dc893d1e9506e67a897fb2e2d05de12a817708ca081c23b8c5b017206de635801f271905dea6a825508ae11dc7b095991e4105ce10e854100961294331825b02e615bc49e8d0f1ef23dd468886272db602e447a9617225a17ac27084c5088605dc0dc81b71af9110e78284d10a822a5c78d93c503625dd20b9c25b043a05cc12a845708ca1294040862708ee3e147858c5b0a46169427284d1017223d46c98489225a17ac447873b0e7a1c6c2bb8f8f0eda172c221425b82aa08742a0866304b615bc49e8f5b1ef23c147ba8f690d32189c26885230b4a29aa2b7c6632ff65b6c239c04b1ece117497c84e70bd6138212dc21d02e6081c12ac4771f15081e10384771ec1081e22b8465094a020426584770a465b247b64173aff64ae20aad3dd090208742a0820702aa0aa421f8189220a5d5412a872d0ec21afc36286f71eb1055610e82070a1212042a0804b094a020433184730f56) (ReplayFast.packedGroup 6 0x4d4bb980d500a614ac168836f0e4901d603a81770162022416f80270cc60c4435b8111094e3d9c6168305078a012443b845d08be135ca0d949b056210f44b984ef06ca4f8221ec04908be30b4a54894509d60074434964329650ac6158865c878b1adc25384b91ece597416f83110112093cb94801508e2116422d85e72c864f8491083530e3629540d1819d056257b4b918afa860b01d435b8111094e12e42d186631ece138c616965d05be0c440588027120a2c24b06897304fa178c2f3964327c248849bb836506a60d7c9ef845d002e0884325864d2e820c6c22781851d4239244818e5e84fb129c616845b08be534c2a680170441044603a80b1004e09f487686b705be0c4433188f52caa02ecb0b89050bc6569c25484d72c1613045f281110b9a0f14547838b25460c143ef8de1109e1dec45e43c5899e0f143e687d514a211dc6cd8dd11bb636a46ef427d80ea02c4013866304fa43b435b8089007e595405d848509522f9460781a313d218344f3427d80ea43b435b80b102ee009c331803f2caa02ecb0b827d091a12a4260967d2c1617142ac902913c60f9418fc50513d50c5e08b9641288501d621e80b102ee198c0248075142a129c4828f6708ba117c37d84d706da4efc2e885d308e254ec00e84ef044215fc2c78c7309721ae418b986b0fb61d842db879880eb10f4058831f009202ec48288f52c2e304c9df98210baa038403a87ed88ee4612070d61701c25994aee8a1711fa01ba03ac695016205dc50786270176009c03d8075254600746bf8b0708ee29f425991510d72125cc4585cd0a72426221ec0b102ee0b7c013866306221fb450a84a71ece04a421e8901049e005400b8471139e12e422c845b18265ddc1b693e104420d942bf8d670a7d116622c986f290648745ec490196121f6c2db869b0e22313c4e88b0f096e2c523f6c0b1004e198c142831f88ee0c7a142c0bb007e23d4b0b844b26d6295cbbb93bf2c1617543f695dd142e0a1453288fd91fa14144804a1791ea00fc52b838b2c2d1fb6b0b803f00ea01ec00e84610fda2c1c2a684970966183453e49cf8cc61ae43ed85b70e22273a127c45d049e117a4e7d7e913a212dc58747db9dce283c74b443d9532283c3d2438b952201ec50b95dd0c22286a18fcec7141e3a32154c95314f105de0bb8027160105de0138e75063e15040588089002605dc103804b05be0c4401386630502597c05d88f52c2e006c2f295a700f603a407695dd047e0aa41c5885321e50e2e0448f130fb60e1218fc177004e0c7c4828e7c863f05dc05880890026009cb2f890516f505de058808900264f740138e7501620224009804b004e198c140965f017601ec00d9397003a29941c5843d2e9a0c7c35c8177116a41020bbc02702ee43d2058ca472c3602c209bd3dd002502c652380b1090204dc4e7854100e6198cb848768939f41d48c7413781622a14545811b016a009c0318073025216cc4e593b3029251cc93d82af0526562409b912f144e1a5c4e79176826f16cc09b4a8b816201cc240907500c6198cb848e8a950b1204058883300e6150401386632e1229e6879847b21dd0d2ea08834b0dfe55821b4d4132d220da41ab812e80c3021c030889e94d714e495b966c948f211c0584a2b82a251d2513d88d22f90e16a2a9405291102c60588073070a38524ccc4a9167229624b8c151034e5dd4b50438580e65b6219cc17d073652245258c7330e25c1a041c08310065322058c66301620ce42a09589070a5b6c4a9c47312790e1601386630a8202ecb2f8281007a562447a93f32c2e17ac52b8131248201ec00d8bc7003a29941a88385071610f40d1851b24da214c1d183b31ed90ce6ac4821c816302c419c84811c2a02d49f7927b055e150401386632e1223dc5748e490b66254c23b8ec724c63ae24a9c5b31dbe498c75e433981760b7c1888541004e198c01f88f52c2e029462986fb30de04c424285ed182259542548be51c16504419c8f050fc711dc7854339804e15040d1801319aa3d2c5a8833508ee3db209bc62725b902c610e90751d3e0296a4390bc81374f649e240278672073401386630162073400982d70166061c04d806312a615044cc80452e260a2cc4b87e322ce029409b90af08f642a23f1c2cd12e1026e19c81cd0fc6009e04d80268fc7289c3f18663039a004c059818712a615040229713312e397c72498391d391f8e0e68013067260ac33181870fc6568cb1580b312a615044cc88f52c2e194c3268657026236644d0840f0f0e08041db9057214e60e48c44a2793323a8419c81cd002626644a985410cc6061cad1962b016623d4b0b86530c9a195c0988d991342103c1008787076e466a058c1cd0162562401340b1867207340588012943319dc8dc4953839a20cc044802692a31a7c63a476988f2461219cc66312a6061c05981cd011220cc2a09713067209fc1d3d0ed1d450ce64a889530cc6061c3f180391b0245e4c1581cd011220ccad1962b270602e44cc88f52c2e112c2f58237047a04c43b4807b16b60e9c0fc83390b4a28369a691e29363134413a4951839a254c04488332b4658ac01c8d812706061c33187e32daa189c14981490172266433188f52c2e112c2ef85eb046e133c098912d16b61c6c3b4807b098207e434986bb0c7a1f8444e88a30eda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53b4c1a47bf807a071c6d183ad2c2e133cc1a91671b4a62da32ec1c71b461974c5b84a91ad230b48918dc48cbb585c2679835215a46a489191ae875b00f41f540df81be00f4482916481bf00f47a3803d038e368c002866301be0eb4103865d1d6a373485888f52c2e448cc4585e509ae46cc31286dd235214dc110465d8c4e622c84d43ad81be059c2d9803d25f245ac2f285df1b461fa4a0e916081bf00f40e386630092117c22e8a11099e60d4a4880df0a4212a4bbb849685531fa48b040dfa286470450791be800b001406f88330a82009c33183ad055211f453c8d8d2e110aa61d682a901be009c331847d14f236446c6877a8553001406f88330a82009c33187bf05521efc32e93b110060f8c1d6800501be20cc01380d308fa5abcc0691248f7f197406f80270f7e438c6218a6926a51efe32e93b110060f8c1d68045000a037c419802708be177c3df90e9301a490c8728293261d1efe32e80df004e29a487a477b808a021493f84a708ba3d9cad884d71032296427743ad81be0014031803d004e198c05f80131e6e11dc79884a72c4a24f425d93dd2661037e08d803d0cc611e423e80df27ba0eb404280452cce49fc89b85e31886368c8d884a71ece56c460884c310324dec27743ad88fa046c002803d1ec2310caa240df800a0eb43bd880101bd1dee1d6877b2762201c41688050862200c025845d099e4be42ef847d08f2046c02780630cc61efc3e6895320da3a2c8f4802f02c616cc34c80672d5658823e6d3b110122124166847d007a198c5ed87cd04d63c0c99391ce8f9b2f6c9d88807105a11f423c811b094a198c2d995bb1456472c85c84a7135624f23dfc3ad0ef64be42f2847d08f2046c00284a50cc6087468c8f771f16346c2d9884b12a628ac7b693d11e411dee23e84790236001401e84a50cc63d848d88109094e254c49e91b9135616cc51590ae875b197423e811b07591c9600a824e8cbb11f4306c03d22d110be2a09074875b310c89b400581120014009803d004e00b423e93dd16e500160028063007a009c04480bf26d611f408d8905075a4f7489b8c43237e583c82f43ad920a018c01e8027011202fc9b5847d08f2046c33183ad08c624f48d843ad80c6022405f946c82ef0b5c4e04005811205dc009806308f211f49ee800482ef046c01e847908fa05dc1d6802700c604a408d803d011202fc252800509f244dc2d98d831886272c8e291bf0b7e1efa0bbc47d023600f40bb83ada7ba0eb489b417788fa11e408d8063007a009c04480bf0cc6001416b8a11058226fc5108ce9059a276c0b39164800b00f40138089017e198c00280b189524ce2002c03d0cc624f400291b0811b057c47f8075835e52943fd403d885e01d4025860d011a00f405881770cc611dc482845d1d3a392426784a71ece045c47f8b0909c61fe4754887f0b6e1c4428f460d80ea4be42ef93dd085e11dc046803d016205dc3318e9d19963a7c752895302ce16cc3f486271d36622ca098e5e8b1f177c3f4442f811a00f475142cf861e08fa135d3dd23f5023623e808c82e3139caf4408d811a1294058817700ea013c1678533010e012c16f8311005a198c23c92f9120a11748c185e520a224f47b382211822057c397896f2879023623e84a5016205dc03a8171005a013c331918d02ce360ca1e8479232a06949ee92f9230650e42f2928712a501d603a9545011a02c403a8177094a09ac23e82cfa1420534614890520a109ae135808d016201d40bb847d233a4304828815f054251cc8bb8ef7232909ae03a95450162023403a8177023600f40138a0f131e11e415287f5230648d425389052c522c240949195234216e4b06936b0b6e557a046c17700ea12940468171823639742d98a2b1875023604380752a8a023431f81711cba1adc16f831100ea02c40bb84a50cc6360c23c847d230636dc8ca84a71ece139c52c875a82e302c40bb80752a8a023431f808705be0c4401e84a50b1e05c4745918b1b5e45cc2538539054225148264171871a11f48ca91772ad610bc8d0408d894a02c40bb8075059e1214164808d075609ac507918d0fce26d48d0408d8c6a046c016804f011201f4162808d0ff211f4218918d22ee019c2d9838d02e20994213897a8b1f360ca39816522e510160079174859f58a46c18803279644ca135c0b102ee01d408d802d009e0b7c252918b226a36cc6d8816729ba0e3415287e7287a1fe44ce81ad035610c4167806704d6216c4368404871b046c2d9838c8a5711e423e91e0890b2674152954486372b6c4df84b7063500f6031803d00e90f160478305a45a582201ec03d0176597c14093f3142e467201ec0b102ee009c18281670b6602ecb2f8281007a23d4b0b85df248201ec00d87e900ae285c8bb89ef279d0c160588177022302ecb2f82812482013450b918d26d624148ca843b20a101d603a81111d4602c40bb918d0176198cb0b8c53099e460cc1a9123232a42842548539010e5954c10849685a320b4b00411180ea3a8c05d9137016205dc0138663120a585c082936b2c160b448ce86b72c5a130424685592cfa460c832946f02210b4631a96cb20a22aa48ca41358ff620b4b624111a0fa45d408b800e81ab00cca1f405382be12943fa92352b661fec41687f9102248c401a81a7018a53249e680a703c6) (ReplayFast.packedGroup 6 0x9a414b93fa84fb0b34252904920da41ac14b869d1989001e08b80068487198c013803d001602fc0948053048621b41bd88030fee50949ee8b048487001401e8b3280a7129c7b38c2d2c4a12ecae186b312e6173413e85e70bc619149f0937704420d4c1af92cb2652114c47c400b801623d4b0b86fb00a608742a084e1098654a462440538486002c47a85df00a60b3401e80270cc62ddc14882dd075a118c23b91fb1bfa23f2231d1db1bca23f21d6cb5730422d9416b8c9d0582257a16ec7d914290a4647a85df16ee585c37d854109c2130ca94918508ee567c93a4243801623d42ef80530cc646a4121821d16ee0a4493a8807105a11dc903960121050a468f1906f035e0dec0af93f88487002c33191a911ea177c02985b30486132c1bd8719100e13944168f0502c662c2121c84316ee2832005c005007a009c05f800b0486087416e866326d6254c27c42438016009c094803d017e014c00286630b66090c7118e0d0d32045c91593311395090e2548005007a198c14889ed0485002e01e8027017e014c00283ad043a118c4ad84f9006a002a1d6c027025200f405f8005094a02041d68e231c1a387c313811702c61344474947a875b00144218ce51db1002e00587a528d9014e01e81c71b46009c33180530bd612a41d68b57092e60843ec88f311fb583454686ba91e700f450c47d9820a254a2f5c053043a11ce01e8663075a46a4201811702be458c02a944f17a9100e82c847720bd014e01e81c70cc6150420184a900a6106e47a9617089617ac2f296ac80a7100c2a08005007a009c3318e17017e3acc02984730835100e002803d0cc60cccb0b91a9099e2f04c1a8c7a8667385c72595151d6104cea5894f280a7001401e80271c2e3ad46668cd11d1204a472594f3054a045c0af8053137e26e473082c707e60fb41f383db030a274c4e189c7138a3abc39e8333080604ca17ac25f05b604261b083510255037e06f81090fb20bd2454d61525b1212e064945c8fb30b3401e80270cc6212c34487d9120a227cad1962b015e23d4329817b2b4e0b5c0e2958304a227ca44fc0051d01212e254884b2b4602bcc0888f49097001401e866310960e9e00283a690970214254937b008249fc22e8f670bd2178cab58c11051661ac0938ceb0d9e166a3ecd615059a00f433186890fb258ac057961719d2582c16b89c10a0e28d23ecc5b3000a21b46b5871909ca3ae2344c4a71ece30b4ae1877a85eb042406f82f527ba087416680270cc61f6448283bb0d1255ac8bf8477226e212c8ff468999860decc4c86888fb30874166803d004e198c05f824705e61f62436c0051dae11dc761484b852e10cc4a842f582120bd406f484382ce16cc0d7837b306a1c64403882d09ed1c6625281af1e220dea17ad3dd0a820b34013866305ea0eec38c84771e961efe23b897722611c663318027059a150417a83bb1ea244dc14b95d30fea48d493a91828777585c26b88f50092129cad5805b235256c461686cf2442590c4bc8a59113e33a4aee8957124a29344ba42f5859a001401e80270cc602fc12382f305ea11dc74689771c350bd600287d91c410bce02484a708ba3d9cb1295b1185a117c26b8819024e29649ef424785ae23ca084c24701be0b3400282f317b604243f382f51da245e42d9842b1ad605a40508ed91cda12a44d542f58fce04245ed82cd000a1294331869905ea3aec21592c9053a575476081a5034e24f4a708e6685eb212c2d9862717b6010400284a50cc63af423b8eb9094e117449e84cf135625c472f42f3848e022406f8005085e0bcc17a8ed12c5605240bd819321961c648bc42f5848e037c34c82f52b4658ac057829319d25de403d804d04ca22a217ac0df048e0bcc044842f000a3a3c17a8ece85e70b3400285b307761efcad1962b015e0a4c0c98ce92ef245e403d804d08560994179924e8f7f00142d98ea507771a641dd95a32c5602bc47a9617052605242ef84cf2ef258840268803249d0eee75182f51d0d091e06f8247043a0eec97c85df16ee24148c743bb848e087401e87bf0bbe2ddc4218905142a0eea421c03d0f7e177c5bb8005120a3b423dfd2fb11ea13e2123c5b310da23f447a96170bbe1794267884312023d4cb0b84cf11ea17943319835232e46746dc8dbb095211dc9e891850f7e56acad88293048d2406252862716ee25c46838d0527a23c52421c5b3059a00f433182d705861b045f58843144123f643685b3059a001401e80270cc602fc16b8a3711fa28f434c896091fb012435d87d708ba16fc51f84d70a0a24f42768a3490db16cc166803d0cc60b5c50882c10c1a2fac421c4b717de1a6434e919c8f7f524429390a28c1b0b5c508884281bf037c3df803d10da02bc372848f891e1832436c03d1b4600143318cd31d661dec37547bf81be1efc01e8005120a3abc400d5a3015e23d4b0b928b00f608dcb3947bf81be1efc1d687e7ab4602bc47a9617046e4a2c03d47bf8a8200f40e383ad2c5602bc47a961702f6064c94580ef01c6458403d88b306da4a84144942106a20e9431c40df81be1efc3f3803d038e368c33189051b8e46e4c5b91a90ced1f9e01e8005120a3aba3dfc0df007a071c6d180050cc61efc6848e17316e46a45e047bf8f7e037a3edc4a924991f363fd882d0fea21e40b385b3035e)) (q (ReplayFast.packedGroup 6 0x16cc0b387e9306a45840be812317266084a5d871b0ba21f6c42991be854f03d400282a7062223d448285df0bca0ce46e791bd27a216cc0b382a8867313e447a85e5040e02ec140807b003603846748e0107090a9e07a8311010e001447a9617120a133c15391bd306a470cbbb87da854f585c26b84df120a23d401d80c9010e022405d8b930d960dc402b8d7f2e3622f41a883390e360b146f340f581ea0a9c1b48da301fe136a1b4c2a701ea0f644378089017e12ac2d9816706d23a2475982a50bc25fcc39e931722dd0da602484ab0e32132cc3287af08be137c52993c2854f03d400296a31d6d03d607a82a70d620c441b480ff0dd612ac02385b309965cb4ae987fb110e163e0b3845d0972133cc1a94932efe289a07fc2070956619407f8c2d09ae3032265c1670b665374a3987fb110e117425c84cf2efe132a153c047000a0da4153858f281e3b4a2c7c047054e0014482846b88fa47f2153c0050b66059c2358ebf054e1fa4ae985df0ff6235444392da88d7059c2d9800508fa117c2c791d481eb11ac07a83110cea1baa030c08700c24f0c35e862f109d03d62358049062219d438c879680c34b9402480c9278618bc2f686fd01ea629419d80608f2f1ac433a80490a8212ac91c84b908ba117c26784df09ae4efcc1a86cb0c5e1744a288d630d163b5c2e687c10602166a38cc16728e614ac22e845f278618bc9df4675809212acc328c2d08be137c26b9451304625ca265c1670b66046ca6e87fb105a221c0f28545292606942909735144d11ae002846b0cea0f6426546eb920a3a2a33ac049010e001422e845f099e4efcc1a85d30fb617be2958eda89973b4c252c47923b911ae25380871ece0124c32845f2b62135cbbb88191acd118ea798e9529ba456a166c05b095e11bcb0b84c3293104de0b385b3022e23fc26888950ff620b444381ed03ca2b7ca49854b06de244c0d6934e807b069cb09882b2d89009e152902a8027365c060800b8a8216cc0d181e507b65922002c00b000a004c4198089026d0016013803d000a002c26580131066022433a866311ea177c16e82cd16ee11ac89242cd804e00f4002800b0996004c41980890cea198c16e84628027132c00985ef004e1294ad195730cc600f416b800b11ea194cad38463059a43bc879869d185d17be013800b000a129400984cb0a82198c0d588f6894b004c2658541004e198c13e85ef0949039607287da8bdf009c005800509961504331895311ed1296013800b000a3a0c01e8e77059a32f400984cb0a821294739829911ee011493f84a7049e177c23692430bde227443d896a8ceb39dc7088cbb197e3a0caf38e448997004c265866308e6002c0138649a1de17ae23b90f28997004c2658027000a002c6608cbd0cc61dec47b44cb802600f4400800b000a009c73a4473815e58ac0208085094e016c57e40138016004c265847289f3129c02d96ce8997002c002802727e639d2239c00b08e6001401384cb004e002c79544cb9cea217487a448f82e23d9a239c027001600f48754463ae5e4402217c14d02be409a1d3c54102ce34b21d1c4a9115109ce13984b70f2d091e1238a370b7e08a2123ca37146605de2df845081bf46fcc58905e8017037c01e80270cc6002c044804502ee0e8cab995a3015e23d4b0b865314ae179c21782d709c2130c12382cd146a560c51d846723050e8e00580050cc60e8c06d8ecf03562ee21d1c00b0cc615040d583a6852313440b181173076000400341ab808a49fcb84845d0bce06aa0bbc0df0016009c331817701b609f6b0b88f50df609f40d5c6db09c105de06f800b0cc605dc06d83a3113d05de06f800b02ee0a4400286630a820e8c05484d101be002c93f85df03550e8e022927f2e12254c22e837b8db24efa148c005007a009c3318e55196a11dc0298e4e835716cc08b8163059a001425286270d323a7402a92750cea200c40488070e06269c4079621116220b42a580d9053225ac0f281ed0be606ac4264177801600f401386631b4605dc06d827dac2e23d437d80af2c56568c0228085217a61bc366813109c20ad41198237098e5ab40cf807b095229941a88bed07465be2121c4a92d5905de01e8da30016001401386631d661bac029c4ad2e11002e0058177043a150402985fd1891014e0298177043a1504013803d000a198c05f81291c42383413e811712a60a2c70982691379014e0bb821d0a82002c01e8053095200143318da3038e342470b8f6126f623d4b0b93f30bfa51f42f395a7133255ac26187150c8a45bc7b9869b174105de005837b02ee4fcc148800b02ee090c9f9837b0f7e460a0bbc37b059a090c013803d000a198c0bb8e4f08ee39520bbc129017e045c0bb437b8486091e01e848e8487002c013803d00a612a400286631ece30b42738243059a091c08285fc848f4f742548f67017e091cb1284bb0afe125c16b95cf0c91090eab584a91b46071c8b78a5911ea116c05f81291c963accb11811730b9014e005803d004e198c121821d0a82014c13e961727e6133c705846308ee3c2c7c2967f06f5118e7828f7502c60dee01b800684fb001449f4053a35202fc09480528487198c00582432c2e4fcc8d484cf08e609f4148c47724ea44dc4018035052e1fdca00809084fb0b343e5827d02be001c8f091530d3a) (q (ReplayFast.packedGroup 6 0x9c40e949085a70a94b3a420786220084005871d05a60b740b382070d620124255960708be117425c84cf09ae60d41819803060230ac65c93ab24fa51e46b2430189ae081c0248c2d181a49f4a3c868d06020bfcb4c8025047e565407789d90ece0de2181ce6908fa4342169c2d305bb308c73342d38d620124255960708be117425c84cf09ae60d40138111300661ac1b693bf2a9a18bc2e88d650d16162c16983010606215c81f90da822339a423c90be804f1bec25586b109720c4461693bf24fa174434389730b0e11b2010c00b000a009cb0b84cf0042100c16e85830a82121408b8033022242cc40691b48b07086c044800527ca06742c181a70dfa418409b91bc8dfb02ec14089d71d5601ea2c1c005206604dc86644038042009cb0b84cf000a01d42258485022e00cc47f808d0ff22044a2190b321aa098e05d936a8043009c00284030b0605348b688f50bca585c26b80bb24820a04b2f802104c635fc03d8ce901c2278c70389e68b0742cc86c80bb24820a04b2f802101c201ea201c027120a585c2678005080642cc41f91bd228e16cc293858088072414b0b80050176314cc108403034e160c0e2960b08c627f42d68507186d160e0d380bb095212ec25e85a30dfa044c9c5807b003a0c2424b85832e3627c237ec1a7029a00f426d82a522b5118e8fc912323c9100e0028c82804f00140138797029a069c07993711d4d03ce23f88d720a9009e4828089000a03cc09480f527ca067401390cd1da641e40d38c2908fe235a013c00527ca16cc013803d1562118c18a90330ff60a1426888870b7e100a121c00521663adc12191bc81e7001437e846b000a03cca6e8ea681e716cc04487f50ff648c44438797007a561cb5081130182133c07946fd800a118c3fd88870dfa16cc3cb87a5abfe5a823cbc0050e3339bc23e90d88807524c8704285800a3b6c8fc90d50487046c036c5b30079002e036800b048612ac1888087007e23d4b0b96690df60a1420185e50cee3694118467789c246e489c8676880723d4b0b86fb2cd212ac1888087089614cc24b84d30c5e49f46648b58850b23d4b0b86fb2cd20c4404385410d9a61bca0282cd00ea086c09b84028487002c0368087000a23d4b0b86fb050a179416e8243022218de8e384772369132e15487da8487086c26780050a8260d409b824321010a16043800500ea12140468a1530421f6c8e18285241112160029079020a037e842847720e101d62a0844a801701b400580750112037c2658637022e023424286b10d5e02fc7588eaf1d6645bc12b85b91269121625588ff0ff620b43fc881102be00cc025845d0972133c2d180d703ca03040d284851d3d18de2658311009612ac0438e51196e14cc24b862f04621172265c21b026e392206fc04b0436022408d82cf0876057c47f87f90ff611f4408882d08ba133c40580c1099602fc8dc936b01bd132e25586b10972168c0f281a5231a12162ac8bbc887711f482842cf8236013c0b3813729ba51343fd847d20fa221c22e9803099e524c8434075800a03d4753802700960014027802d0996057c47f808d0ff211f423c84311022117490491fd23d6019c26784a92c1a4dacad8826501b20cc416791c6804f086c0028541026e254cabd8e58801701b403a800b004e023421d84ab010e39447238533092e3954b7986250c42396a21dc04f2c5210ec40187f729e6411a013c00b0252022424280bf0c6e392c7448117004d18de145811b137a025c79785b910fa24bc4e544858d621214255808709723a843ed960d0b7e18947678e8f1daa18863508f16890b1ac423e91952c1a463218dce510b72394a005c1290112002c05f8f41061f045cb268e4a80170c540b385b3061e002c08b811b0671002e35884ab0252002c18a81670b6604a418d8338801716cc0b384db034a574c3fd8887105a1fe44088087011200cc26895311b2e152c29080c10e76125c0a0800b0c6e18bc9df8ad88673391c72a8e530bc2600cbf9873d1cb50c6eae987fb105a059c2d981ed084e136c0d287f9102210c4044804f005a019c23e826520a254c46cb847f0a420304242814100160b2418d431582ce128ca8a87cd28e653cc723430f854a04dc823407580da04a4044800501ea01d483080bf1d6e451c019815f11fe51cc15289b90ff21fec8e189bf102220b429c946d002646f203ac00501ea04a419c83150dfa0614b8d84cb02be23fc03a830e89970014abb430f93722a94183830f15462accb06862124110c5600293c1229e0c542d681af09b50c56002914f0dfa021c04484cb080a1ae49b585b90fb60b14bbb831515b62b7456585b70c36485a37ec00508d711ac76944dba5ae023a265c0052782453c04787f50ff648d441684cb2c1a1014b1498b11cb11016840840522b9132e83c915b001e474a19cc005010e1504231850d070a1f6cbbb8338870b00141b4cedb08fa482219cc45b055361bca4042a7800a17ba07ad045022e3962036c0f5054e0aa4188966911ea241407f8207143217942ef83110192021c2d981670fd24584b48817d27a22f1c3858dcb10a601b411d42a9854e03d4255803b06220324043966911ea585c48284df09ae0aa48a08dc729e6514493e87f5236e125c91a9405288201341b842a9ac2e137c26788f50bbe59a401d80c9010e) (ReplayFast.packedGroup 6 0x9ec48280ad0016159413d830f02520afc0e287b3038a04a418787a10fb306bc34585c50452114455f47b3838e368c0cc93b3062a1a2c3d0ceb1215a5ea482e468b8b5a06bc5614315895612dc18a9666857f02b42b2800b095609ec3458183038e368c8b0963b057e4e543d08d5719a62e346e447a18a66125c3178231187a49f2345c1c7095614cc24b862f2ba2599c2ddd3bf24fd159613d800b0956298a242c1992ba251ac2b2421faac2060ca73969b0b7651acadc9380801702b4005868b04f602b400580051eca12ac68481c71b4623d4b0b82311ec2179450a8b1a815b09ec2428b9b090a087c13d80ad2b1201cc05a924502522eb40e28005264a4ecc0a487a128e612040d390d48f43001476d8e951d7e39640d78aea815b58f40564485843e09ec00587a1000a098c24247a1800a1214372d1a90cbd0ee655d8ac907722af210fd801043d120608d89ba855f069c0d7825108ee42fa10fd66904f6241400587cd025209ec25586b12de612e4b0685a3055e0714210821f185a24242408a2308b615f656092690a222b1a10fc4210f9a04a48a68f3309461ecca278807105a22440f5821f1e36052c78242af84f61ac4b06800b2db60abc372421f9e6611e42728e270afa1e8410f47cd822e046c70646e58956021c29984970c621ac424084b9185a288c22e845b002a012c609846f30b25a0a157c85f0956021c29984970c5e30b411893a908ba116cae6804b182509ee0058005055e071c37291bd1eba1f3450c827b30611c7642796668dcb0abc38e87cd015e1b943f396728dcb1b9413e8303815e12ac91c830325a11b96b0b88f50df6138426785df015e1b94ad182932c5605240e384a916724b4425e86250b7e1a4c8b787d900a246ca3ecc63d1292524a3e6c2af07d50d36255804524fe30b422e8c130df64efca4c83250ba205ec2ad898506991efe39588148e3b0abc0e38da3001600147b2868b0e3a3d8423b8f5b047708ec50a471d91ea585c37d84cf0bbe00147b284ab1ec616cc0e38da301020e9c098986f09c230442629529092e3d6c3128457093e51ec7af9803148645bc2a58889114a18ec3508f608d175a9470b42af855e002c34546fd8f1600fc2778985021a627c6a994a115851a36a2594a28d171a2c052c0732b120292345c0bb000a59a4629865f9f1a11dc7bd42af855e197c05a800527660524752947330020264906465f855e002c9a342af80160abcc00800b0cbe3852343cca71352326a33bc6a1190d197e0058846888f1d0c39e8a26855f111c2c08099810a01cc05a80450132497c157819f0b071f6c15496668b030014242ce2508ff11f47c64447800a111c7c08ed323f202d4022929528e5111e00285b3085e562403980b5008a026492f8149055e111ca398e951cb2498c75f44478b664574840926322e910be0028f891c4a111c23c84e31ece3dea19cc4b125b104de0af80068017002c09b916a82e354a40b88a1485a70b4c909431b88fa481a09bc00b026e02ecb3480052426314c169c47723dd04de005865e81531da405441359cda11f486b4013902220b40094027a3f611f47684021a42611f4772400b804212ac0058311004e00fc47a96172cd21bec0e3813505a604dc2f2831b0462355c61680d51b890c6e0d381c709c219dc89c912322f6416209bc00b0042009c09a81a7029a59a40e39617095604dcb79916f0b6e6084a7b8497038a15342a98b26862b2d6451142d3acd2071cb0b88f50622241409b85e5047628640e384cf0622448cc1a91af1b8a2fe211dd61709ae23d401f84ab2a52016c6169699130a1e2c11d8078826f585c2679669142a0b4c2d9813685a74504a4e91ac826f053489185270b0244fa09ad669038e585c26783111ad204d4217902711fe02343fd90ad110e600c97f916f292642aa09ad6691ad2071cb0b84cf11ea1bec18884ab120a135c855883f24fa16ccc1a8497215a148429b956727560a9484b4027804212ac0058089004e04dc0d38135017e081c725808d22f63ac49b58eae840f618c1bc4135801600840138137034e053409486b1040e04d402584ab2de6583425c845d04ae07142ac8b2d0a3a2a8209ac54109561ac418084b90b4604d40a68e4706365594a79420789561ac418081a7029a0c4416982070096093c237804d1c9200cc46b847f28790b4e0d382d3006645eca1f8ec085a739448918e4e840f12ac180814d0972168c1038135822e04d447f42079ca2391c18a82a5067104de38e81370d62081c721808d2c1a39a2103c137040e057c167c47d2061081e358947308fa58348684137825202240ce88bb040e086c02582cf1cce04dc72142cf859e308a103c2071cce390c2d9831509a2045c47f8ab11cd21fec2df8887292639c2103c02d28e6022c23e87fb110e40c486490d109a2600ca4990da804f241418880210016081c01382d310de022405f81c7062212ac2d9912306f23ab466996252d32100e25d83038d5e1732169c4ab0d620b4c74f8301977e0de2169c14d0b66448c1bc86b1009212acb03845d0972133cc1a8e9d1d42600c1804027804e21bc0a685b30a4e0de474482d330c9009e02483030d6212ac22f845d0972304c2d1802706f23a3ca4e8ec086f3053408d802d2e4a5b12181c0490b66448c293803d0236117c22e8c13099e)))) (q (q (ReplayFast.packedGroup 6 0x58c26881112cce600c0548085096249fc37d84e1098a130c59c846d26323434342804d0b42069446e82468817093404280cf000e12c40668117001604440948ed12f52432c3ed980326aa480c0228ded05be49fc127840b1a1a49a48fd8b07096e5fdc35396a8849b033c00380cd022e002c8c7816330060934b7391a4849b20ac3fb95131ea5033e00380cd022e002c0678111025209342d9816309a2162424298032cce09ec2dd45ed95662abc2828ab52fda4a8c55582f1154516eec3785bb22fa5fdc86d847d1ce109367458045010a12c408b927f08ba600c37d84cf09c213142618b3908da4c6468692690d0a013458385a10b460694123882b105239ec4d3923502c62102123c1e503d60524adc92b48223021435e804509620b7c031962b015e568cab992d111ea585c43e95db0526575c69c844b0b46295c11b8b572472086cade8497117219f495a8247071629cc5378991049a284a067c0070962033408b800b05be044409480bf11ce033c0b189b9033a14e43ed840b2db600cca5e8013853e1fe43fd8013137d102eb1281270cf211b43928470819f0b7c08880bf022e3a2c09488e70962589425d85a316fe057c14f84db137226fc0d2819d03460f6c29c87db2d3a051c45c8679003e033ca5985a08223045c47a96170bbe1bec267980309c2130ca9481110b66058c13d81630b66045c7ab9189297a0a7ca9887f50ff6121c91a882d119e48f417481ec822304440af8f4c8223045c7a69193297a4b54aae410780160b7c05f84030151001e0668007231e0a448cb4007819a045c00580070252102c04280450dea17b42b988090b66058c2688589090a45d40888045010a5fdc0c08aad0d9a61bc93f86fb020e1382404d1d708f23b322f6c4ab008a021408b927f08ba1bec267986f09c217b426284c3092e11b433c84b90b461c1c0b18589090a45d4bfb909e8e0f3b3423e91f48deb002c06680070252102c14886f51d15041e26394053156050420e81c906ca086408346f58522011408b927f08ba1becc3784e10bda130c98c804d289e05240b095b90de73aec36cc47d239d102e08b82df017e100c74585b30815100e25584032c49102e4e583158b9a1abc91c4007819a0c0c0668117001623d4b0b86fb09c213142618007062a22ec0ce81c51542069c0d7909e862b54a447a85df0956021c24b86251892057c18a400780160334b0b88f50df613842619529099e177c20588bb18920c54019829f090e001ca48918a88173c9cb0b88f50df613842619529098a131c36d986f0d9a177c2558087077a125c0a48625062b312414f808d0de90336066812909561b644048815010a045c00582df0e0e071437997a921a6102c6ba868b062a26ea379c1171db239b42d686f290131b640668129022e002c16f80bf101216e443e89cb0b6e4692404c0cd00160b7c05f86d90252045c4048533038a5a244dd4809819a04a408b800b05be02fc47384ab092e1b64066800b05be02fc2b280a88db312ac06681290db2202440ac52d0b72262cc03880f824e5832404c00b05be1c1c0e2811705be2054404880e902b052c61d8e5e901f2034550480983320ddc3ec81a710111c1e0228085095614ccbcb9495092e0c5431794e704621c343838b0686ef26ec16f8199012a1f641bb8ab88db30334094811700160b7c05f86d90b7221f44e585b7234211f475446d9819a002c16f80bf0252045c36c81c5137620360d381af1013094423e8e688db3045c47384ab05be14cc24b85651892057c14f89b9137e06141614565ac4a19e44b940cd8956298c255811700160b7c066852d0b72262c47a961709b2134cb79960d0e2a049c97f821f0f65033636c8117001603342b2880908ee3e2c06a90d69013045c7bc91e32186057c1864565ac2e23d42558117010e14cc24b98210436159402a963108ee513c0af8f8a819b585c26788f52a52285406692a50ce60714b4489088db312ac53196f30956045c00582df0db214b42dc960d1316049c10f88f52c2e00fc1f284d325fe1ece278878127560b04508870f92ca145c4b444f18b7214b427895c8843f58342dc96f32b56087c33f94f72786572475588fb122a4cec38747a1835e13945c746d9822e1e8400587b3038a1b6423b82512946200c3fb881b297a3c84a468f848db35bccb0b88f5095600fc1f2960b05be46040d786d91002159451846d9ac1600fc2d681af10021594c108b9305821a4436c8a231721159626984cf0bca159436486d5046120064a38505129d1eceb0b84d3099e23d42558117010e14cc24b86313042159402a8477232a513c0af8f508f4312ac00595ab2a52016c61685f92b8623d4b0b803f142a133c952823100f203349658909046e108414f890a8deb233c35191948acb1594019815f000e37746ef93aa8acb343c68893aa890b10acb68427b88661cf4af0421fab5619e433340cd8956021c299849705be56ac05696f30cf2061433386c105864ad42288559180102b6a9480cd0f16522cb1b400b84f602b4005821f000a0afc75b8479095a46d215fc0052c560654ab98636843f09ec056800b057e071ca7b862f0d7a12c42968da3043e4bf411885b92ac2133424293810dea25f43578cf711f61c6cb5d421fa9ee18bc35e84b10a5a087c97f85b913150c3e2dc84d4857f) (ReplayFast.packedGroup 6 0x3d3c8348f48804b070c31f800b000e00945ed8041032658ac197813d0386627408d804f061e027c1498e5d0b66551407d87f10fde269c91a824900c211f485097f5230501860648b8300c20694a518daa849312acc32927f0196133c26f8c2d3006177cb5094512c3e429a0e1c025000e064cb15800b05be2f6c020832f027a0a2c0e180a9061e58ac7688cf11dbe021435e986524fe032c26f884f3006514438a85d11cda054442941c3804a001c0c9962b00160b7c5ed8041065e04f4145830f013e0a4c74f8e871d4616cc35185e104d2587c75486af0b7e2f3a09ec025000e064c020962b065e2f6c00580cd17b604f4027811b0386092413380fb0fde48d4b14852a849344d47839130838724146b0413d832658ac09a8ea11e0e3a7209ac9051d3d0336042890506990096255800700160b7c01285410b6604f405f824902ce0b3c43e8273019a04d40d383792c260e7477340cd85be02fc0be94ad019a36ec0e1427382ce16cc16f829f2de2023c13987fb110e0b74103831588fa436a16ec7a51ce1092609e934700160b7c09e80bf004a0b7443e8541000e0c541a083e908661084124882b105e269c446934112fe5b0a210c54125e50fa623e8f8e8683383c71381a7004d0c5616f80bf02fa52b40668d0703850b7600582df017e0b3e2a0831484e703240be8b8313b60694160972109b504f60128541000e002c16f9617099e0b740b39835027a09cc16783413006428c0d391232c2647c41cec82b0b690d06869912323c50b3ec1a829f2de25244293909f3006429a139d617099e60d40b38273059e600c85181a72c2620ac2da91a4859f589c50a4273ac2e133c14f96f10b1a5244c018527214d04f6b0b84d709be23d425580c902fa52b4167812328a214e45c193c330061c6c385870913164bdcc10957116b20d0409e8273096e08dc1c58e0285bb001cb0b84cf004a150400582dd073a0fa47918f79034e0544293849f1e0e486c7c385b530063e4a1f4c5b307d2600c78a81a7004e5a847be988f11010fa62d9842107d20544b508881246a49cca518f7487d33c6c7838f1e873b002c00380250a820b7450a83411ea616cc2a0800b073a600c78a81a7004e3d5a1ced529142a001cb0b84d711ea00ec00581c50806108407b86fd27463d4425b86a312990b76b0b84d709be0b7c0be94ad059e341ca2842cf88760c520a6c17d00765c1c9cc9734804f05449a088830b6900960038025059e0e74375800b05be02fc2018b7f004e12ac25d85a330060b740d3814d2a4e081c3fd83e91da90e76167800b05be009405f800702fa52b406686ea83874f0c317817d295a4f4403040cd8956619461695f1080500960038905231e00940058007019a24140e1829f073a600c6338fb90ade16dc8ef456f853e069c0a695271f721fec8ef83e9905a26b21cec29f18ce0534a938fb929ca1fd218ac4ab062a12ea0e1c9051e9900960038905231e585c47a86fb142a001c02d89830e3654a400580cd120a012416f8f4d053e151c2c6980309d600941ac86d51ada4eec6f981c308a61d840d3883c804b54a42c684eb3006585c47a86fb142a016c4c1871b00be12ac61684d7120a08ec606927d28120dac3c0839d0e72009407483f30add0096012834119fa044c038959507d216ec0d3814d1266145c26d45bba19e4324219871113111636b0b88f50df6285402d89830e3654a4ae192a50476627c2c4c2370adf242c28e89688a8f12ac61688f5120a01249d09239080608dc09388f12d310336b0b84d711ea1bec48282df019205f4a5681230e36033421d8daf28a110ee043817d295a08ecb0b88f50df60324091871b09ae012425584ed087660849df86cb06e217449c28069160e12dc971443b82fa52b4037887509221a42066c39f02fa032425584bb2472168c357930d0b9a292c5c1945125ee03346fa4423934e1d0c3a282fc882f5fd4403882d25825a9a1f0c17b01920f841e880f1082e581210bca2514521e9c516406f8192021c02493d106825a442f2821700de0912205c547110632aa167c905000d091e228811185861b0451240cd8f3a163454340078016001c0668247059a044408342cd89562052123c0cd000e033c083c43b1c91033e2558a63060503360039053019a001c00580cf30063bfc82696f120ad033e066800700160b7cc5d84ab0a5a16e44c582df11ea585c37d84d32de6583438a812725fe1eccb0b84ab0a5a16e44c5960d024e4bfcb7988f50df61c54913867f078e267c82b40cd800e033c786907f019a041cb5c9076819b001c067800b0ade0334841847d1cad033e003800b05be033c12380bf0806342c0dc8f07049b11e472941b983723c148358e4f02ce046ca27424791ea585c37d84e1098654a4221423984be01a410c8a1e819f001c00580cf08860b7c05f8129095630b4b1285650976049c06e81c50472069c47689bb1446144c4fd4239859e390a06ec0870845033e003800b019a033c82587e3053e3ee481240cfac2e134c27696f3007e12ac0438533092e0f9431780cf160e1d1c6aa8230819f021c79396e12e6208c2066d6f32c2e134c47a86fb007e12ac16f8a15185a54a402d8c632b8613bc9528079059a2d7411c823703ae037436092b512c5013628695d2800f002c08b80cd000e033c126840b0b66)) (q (ReplayFast.packedGroup 6 0xe243cf8a1115c22ae45718ae50dc206b44494025800e002c16f800500c23e448448033022e009486e81a7287e47bc0828129017e26ec9b581c4804b422408b8f9102be1154012843324310186003800500c203bc82a800b0866150400382df000a045c046936b017e04cc14f88ff00661fd43fc92351022091c0d380f31196510c0538487099e0ba42794247800a4292099c00700160b7c0028d1d1f2a04149668a8d075902360028007015a045c005842908660b7c0e280c1026602fc120829f011a55bc8d491e48483001405681171e4a0c347c4413387560b7c4dd89d705ea27cc17089f107da0f6c1f989f513ee281c3918397119a0e62077c007000a4154030800700160b7c0028117015a03bc254852d0b724bf49b580bf01ee0a7c47f87fd0ff62124416955d03c606940d395c90b3235dc87087790eae133486c84c30d460be447a82692756425207bc005015a045c79281a703c620ac414881b246a120ca2940ef815a03040f1882b10521fdca5e8f2524e63e22060c1a7035e4352056c15f02963c92030c00700160014043885f0a66061482a811700c210cc22a8f951c12023447f803324221fe425485b926ce1f6c5a9881118ee133c37b872909861b740af808705be02b405f80d7007e23d46bf80c106e102b60c282df13725a7c17a812b13ba0e3c4694061830a001c00582df000a045c012815f00c202fc05685b916a61d5c7ca85b70d4a309462e40ad800e00147c485ad035e07ac414923529463dec25380ac80c30b7c4e382f5259a28ca012c18505be277c55580bf2d3e01c417a812b153e0e4c25b8060803f05a42d9811709a21212003c00b05be009400f8251000d039e163850e800f03bc08d8063003e0094003800b05be03dc95a8133010a0ce416e86bd0ece090412385b718c22bd407391790e7a42dc6ea8dd3034e2e5c47d88e4848f4ad408d806322fa039c2d9847d23fd039e6308af52aae0e946258a45077e039c5af42418016001c01280ef05be007c03180f702660ce416e80850d7a09043b380410ad212ac25b9667099e137c26b986b061e168c08d8a2708fa226490a848523fd09063b392b50236018c94489c714e2039caab83a50c7245e48be873d0db104ce005802505be001c00f80ef00c603dc95a80bf022103de35785bf048202fc26040ef803e0094255800700160b7c0998085067209443038295256a1d9c1978e6301ee091c5338b5f012a49fcb3398af19d249a40778b070d020f02123c4ab0c0e021414a8767008215a41a084b72cce137c26b824730d60c3e1db87090b160c3c2b9927c848f1d9c7738a27048e0a7499043418ece29c4c358861048e1c44537432fac5602bc674986b138e147453742958d5e16fc14a4319888e4df2187c58b0b0e1a1423642dd810a065449c42479dce111c76a42418082021435785bf052a065419784d4826b19e41104133803e0094003800b05be091c09982df120a600c95a84510482600c9e18135304104ce25582df120a600c61692b508a20b3c11d86bd017e5894093968d0d8e0b1c09942cf810e4c140d08928848f02fc43e92b5048d044616f811084a3600c228424183423c6411ec2df0d82499209ac2df0d820b0c09a8241181504d628285110a3a300c600966515ad04ce16f8133017e21f495a97f882670b7cad5805b30064ad4228951903423c645a140f78b6e16cc76a40cd83423c644ef406196c6145c5af401f803e0184066852a803f002c003802500c204cc48280cd22ea10ac042811b00c612acc32927f049204d43df82cf038a4a4400f809519d203bc07b83b9053a5a2207bc11b157211f4128401f838a0104031809f047a03dc237847d003e0174128889901e2488c59142cf808205ec19780fe84d7053c59193031541033600381330082018408d8063004a002c2d681af2c5251cc4038149105a0cbc23c81eb085611f448291cb019a03fc44c413380c2018c003800b05be02fc09982490a55070e03182df13f24d5c240413380c2018c00582df017e046c01284ab0b5a06bcb148803100e1fdc416847903d610ac95a91790d5e4cdc9bf84031ed1018609980cf1d42001c0308133026a033c012800b0dd63c1c75c90691d8d04d6c32927f06f60332099c061004a001c00582df0d8e0b1c09980bf04d63a441458ed704d2282a099c00b004a001c48288f5059e04cc0e191e3026a47da0e1d1750bbe462c2d981690fd23d3a099c00b000e009416796172c16241416f8061058e1b1c0999179038610ac16e91da8267002c16f802500c21b1c1638007059e585cb058905099e04cc21582dd20d245fa16ec7a109ca4cfc6014133835e04cc78398351ed104ce7b591c90266452a135c2df017e06bc4f881c5267e09ac512842b1c32013475d426b895639e2030c025000e002c030917904d6033c76c8cef1dbe16b40d793f508ee39b407f8ec684d70184012800700160b7c13580bf1dbe092473f426b920a0b3c13581c3026a478a135c31904d50b3e360858c83873c1c4d9804d1ef104d6783919680c3001c0128061019e002c0e1813480c30094003800b05be018405f824900c2070c3754249920a100a11dd30b0475018647a85df120a1b042c684890b660184124816726c509ce0d393fc849341a4783917083873a848348e9a827b574c286917480c3) (q (ReplayFast.packedGroup 6 0x2c01e936b0b5a0b7c59d91750856044201ed36b0026001c00580051e4e00940d7908122ea3e24906842b2d2e4b543c2402585be27fc2e292b5295d004e003800b000a00940098047007a064c944962b029a07d42d98247034e054412281c511f608cc16f8ab1011a16fc97b4245800a2a84119c11b1d4d07d60029190829b001c00582df007a004c0208193013e0b5c149962b25122f6c0238025000a555cc5295f31bf646442d990a5034e29040a88b1f096e2c741738b2a807b011c0128007001600148c885b30286091c0a6803c83c316cc01e84a3306a13f4b4a41bfa352118a0a6c14d053e468a0a6c5270a2652420a1c005000e3d52099c0051f023b4c866812f094e081a097cf81067243347dc91dc824700147aa40ed81da05440b38f2481db5d9c7c040e181d2585a037c7c90f8a27e41748a02808f004c012800700160b7c002808701920e7c0be804717b64a24020962b013e0b5c1f080e101e20cfc1f783d728be292cb02814529e216441298f67070e03b493c806f0f321f849148f07242103b61c38c3900de2ec2070c013008e0e7c043800701c21f6cb58863281c3002c16f8047002605f49448bdb2c5662946fd95570082027c1f08007073e009400281450f1e596cb0283d707ba225c070913b1d4e466413381af17110386aee806f8b9a12dc3ef4069953e12dc5af8b4905ca2cda023c01302fa0094003800b05be011cb48806f017e01a2037c013008e5a440be94ad0192021c012800700160b7c002803b024603c416b82c1142201bc29c8a4b170652241e781bf01c203b40b392cd15aa076c5f440ed9be222cc1b540e1954a2d0c21981e1234e16fc5a2406f800e002c16f82d7000a05140378b4115aa2fac0ed8be904e22fc2037c005259a48a4026919880d30b7c1608a110c1a276c96681672451011e009817d073e0324043800700160b7c03480bf00de292c5c181bf250a04bc2cf833f01c2011c3ed86330bb6174c12240e185be0b04508860d144a0b94505406f800e002c16f80692aae629416d80bf002605f401280052cb601bcb3884cf01c24b34b5e922881c300144f989dd035e07448fc8f89071a3b6a037c2df058228440a189f080d3004c1cf8087000e23d4034977d0fb501a6b0b88f5002600ec0be94ad073e03240438025000e002c16f8005028a04cc037806906e2213c68f81671be101be8d49617254a051407688f502fa52b40a686bb2bba07d43ee87d107fe0b04037823301c23802099d617254a23d401d817d295a0e7c0648087000a04cc03483711b7e213a099c17d13ca278c0a685cd0fae0c7a050c9db16862d0403882e51661004e003800520aa009400980ef000e001405084a902660b84a7f871885c35a2c7694133810a106a050c005000e0b8408b80ef001607140608145026604a44dd8ac3096e2b1455081e5012a20a455c923505de0b8ca8180a11cdd0b860b1814b219904ce0028007028a045cb15957302921a3417040ef800e001482a8007000a2d3c0ce800b05be045c09c80ef021226e447a96170df613842618aaf09fe2ac425b85ec821312a416f8b4f033a04e475588f52c2e1bec0988b5709c2130c2d085990b7e04243c440ef80160b7c0038005169e067408b8139038a03040a289d715422c9c346806900e20bd425a84b705c211bcbf580ee802700940038087061a160c003800520aa0c3c1868025000e002c16f8005022e04cc0098427065e02fc09c83e7137e0ce42d984d1139607b42df882b0fee544c7c8827b1f290ce6900829f1f01004e0028007004a04cc08b830f061a14e400582df065e02fc09c89c7086611ac2d989cb0b7e3ba47ca9219005e004ca6e430f861a001c0948087004a0c3a197c087061f132cb0b430d804a001c0029055000a46441489198811b2ac455584b701190b8600291e50522477216ed1a911ea01ecb0592a3052b272428289d0835b2d74bab41458b5a16cc8fc4143835e466209cc0bf288d04ce9f281631f0103ce002907921123c3c840829f009903be5c28a9f035e4f947c4408d9566023417887cf1545023655382e91565009648280250332001c00582df011a12a429685b916a64d9c3ab8c77098612b4077408d811a00940cc962b0252001400380f52ba2002c16f81c5018226ec5508133157e04e45048ab701e616dc56184b7158a1a94173908911c2437209cc0050eae17142b3868b099e420486a94451db504ce21981df15861714079d08b02964382046c025033258ac0948005000e03d40058455234e10cc2db80f30b72023457a40f388aa00940cc800b05be03cc5ae8bbb2d1e2ef41e880192a8d03ce0058005000e00940cc962b01ea11548d38433025201141f282df05ae11540028af915ce469c38894e281df14b42dc84a918ee13c4a0692aa804b241401240619f1216b45cb85c5096e3e543528b98804b001c002905500c20094213800700160b7c002811701de3e4486e8033287e20c48f7920d020a62ea077c005000e01840568117004a109c00580f7297a1fec41681e3034e091a030c025000e002c16f80050a66061422a8b5d02725d5c0468061022e4152046c455030a14cc42f8087095216e43ed8b5326ce262c63b875d07aa130c61881450ba657da030cb5d030a14cc2a083ab2d8e2eec0a18bbd07360f441ea83cf08a6) (ReplayFast.packedGroup 6 0x9cc76d40ef818e002c0038013019a028400280c1038a013401e82df01ea04a41bb87d91dfa2a82066c04d007a02140098007001600140c180cd16a624e43b880f5025203bc21580f115560584abb40f18fa65832077c0051d7e0014070c47d23a90336026803d0026001c00582df000a451407a8129018e10ac06681612102018472c40cd83062aac2288f01267e1714b1b88ad15622abcafa85011569031e002804d000e00f4009800b05be3afc23c84ad2399013601e80af26d6002c0038013007a566c057962b02920654ab9804d08560b7c00281c5018227e40128b3b0b5a26ec08b9080809b001485d9067239a03143828bae807b004c003800b05be00f405f80ef02864da40708f19034204cc06385b3009a10ac4f2828502ee0332070c1430016001c009803d05be02fc070816526d2023c3fd882d26d6002c215814301de0b7c01e80bf0026001c00281c501824b0c0e185ad1db503be00582df007a02fc0098007000a03bc07880c7085603cc900838d1dc903ce0058007002600f416f80bf01de03c4063842b000a306c9b4808f0ff620b407b80f30b6611aa079cc1b011e1fec41687fd10ca07b4961811b034a03cc76940f7800a05140f692c3023606bc76d40c7a6d200148e99179018e0134b7884a9144e12ea078c00b05be00f405f8013000e00147c88f811c4a3dc42d98743023656ec215829d02d2085caf0882b058e133c17e85df11a903be00582df007a02fc9b581430016001c009803d05be02fc070816508564da4002808f0ff620b407785ad06d103be0b292c303da06944c980f481c3001475f9179266e1fd491a9629175d018608d85ad035e58a4a2481ea807b004c003800b000a00f403080e126d203c4077920121ba16cc0d39613105632aa077c00b000a001c009803d00c203849b480f1085603bc01d8f1905be023c3fe87fb109220b407b85b3219a04bc0d3805b03c63c0c49340f7800a32ac86693750fd103c68e990bb0a4e5e8ca4840e1800a3e447c08f251ee216cc2054061920a018401e8013000e002c16f800503364d9c26780e1278203c421580f70216422486e8117034e2a8467b8aaa8217002c0038013007a01840709369000a4f040cd8b530e76023c3fe88a511ea177cb74960c81ef066c16f8b3b047903c683390bb22f2045ca5e80330ff22044a2140e1800a3dc4787842b01ed01864828060814300148bc90dd04e64832046c00504823c3a01ec013000e002c002803d011a12a429c80a101c2032407893691836042c90091790b66574c3fe87fb10ca20b430a9267243206942df8a6a8217001407893690076023c3fe87fb114a21944168887021610ac08881a503d255bc2d984f923b90446002966d072a0f343a19190821712a4043800523a616cc47a858f0fb6177c349883a81e33e447c08f710b661d0c14e816901e25e8c2a540f182d210ac444888b10ca13741e696472b2d0386070936901e2480484491790b66574c96a92ee81e3146c0d18569011e1ff43fd8865105a03c4215810b0b6641e408b8aa51556078c47a8435034a4b145c1410b8856146c977926720f20694079c7432d825432078d1d320ce16ccb788117144e2ac2070cf911f023dc400f8f0e8143023425480131cf2002c0098005000e00f404680a126d2021c3ed85b90a7212a49e080e1211238148bc8117006610ac04887fb105a078c0d295c90b321cbc47a96170ba63042070c0050026001c005803d011a02849e09369010e1f6c312808f0ffa229447a85df27725832050c4a9010e1f6c73c8d1d1e1e045c05085b71f2a0414546982081433e447b8829d0b720b7c847408d8026001c0058005014202349b48c1b018e0384900804d241903860028145011e1fec416888724ce06bc8fc97a32efd031e002813d23a502367c8808d1f01028601e801300c200ec064817f13262db406380f117da042ca0a822d00f10186003800500c201a62d6919880c3004c003800b000a01a49b493c100c2023c08b87fb20ce4204416950880d3004c003800b000a3c3c7b88f8902c235bc0828f7a807b004c003800b000a044c01e85410b6601a405080e11f2245e488493691e3a574a070c0c90b66150408980f326d2306c26d81a501c22e0a079c5b31ee205a4bd184848143004c003800b000a02840468f90814316cc2a08013000e002c00293692ba601343fd9175105a10ac60d81ec811b3dc48348f8880d316cc2a08013000e002c16f82f5167633540d1808d014201c403440a193ca277c2df92b4811b150400280f3052245d400f920c807b044c00980070016001401e811d008e3e0419c91d3183610ac04787fb105a07b40f185a3028a06942548a6a808f14cc0bf909116da52244338b52807b004c003800b05be001417a8b3b007a37bc19c91d30346146c21580a113be0b1c47a961700e201a42f28131182257742d18c54807b002c16f80131676001c17a825f010e001401e8071008e1f6cb0686250d260b0c0469369278204448bc842b1756484cbc68613180d0446a65808e811b00147c88f7108560a749668be8808f002c16f80131676044c0038f27008e02342d185ad22ea10ac08296172ee2577462a408d8026001c005936900c300149e084db011e06bc3fd908122ea20b49774047800a3e447b88f89085606bc030403d8026))))) (q (q (q (ReplayFast.packedGroup 6 0x4f9406e8055289e0e12013c0130052001c7b395c3094e30b47b3824f002a11c401384910a7651fc6b3845b06ca61bc2ff4027894e3d9c127801508e21e2c6168087044218b4315978d06ca0d4c1af907b09de072436284c3077a051c38d845b03460f4c1ef86450fbe009a035c005085e3e02014c3d9023a004c0108029000a001c09480f500d6001406e811108f233d208ec35d06b20724b70411181ba01549ee8111023a5d7c3af81852ca6115425a9623297e0a5208ec0052782513c76d908122ba0a848ba411181ba01542998005010e125ca6996532782513c2f740dd800a3b2423e91ea80d7001c009802127ba037431684a7185a001407a812900523d9cae194d308ba594c22d8015080a37a4a3e864d08e206bc2748ab919465e32014c0051c4a3e24251847916263dea010c0070026021c0028021022214e447a84a90fb655acb2a864b0c8a49a425e80291b7a62dc1ab8709131a382497b83b68053001c009811d11ea19142f1961727e600fc0438005009a131c11c88b3043200a4035903f233d047627c85fc8223008400980052c2e46a426780e101de466407bc005306a03ce23b91fc81df4794c1a91dc81c3001432f4021800e021c01088f50fb61914b064021800e004c002802127e6585c8d48905099e4664064c005035e032423b94a3210a0b4440340c9800a41c43e581368043004c00286e48027021c00386290d5612ac24b853b0a6600841d58013008a50a4029845d014f55a462884e080a718a404384ab092e14f4a1d86ab019205ec5e980e0802700840038629010e12ac24b853b0a7a1484a1d80530b6605a400980a701e654c407780a1049a06e2077c629010e12ac24b85330a7614f4a1d80ef01423574af640f3800e50ec31480870956125c290853d0a7614cc029802102d2004c05386ab1e7a345ca2b80ef8d5618a432c845b014255a2053c00728e6031c14880a11c19004e31480870956125c299853b28761aac02693f32caa23d4b0b803f002603242f184cf069e0d6c0c593bb0c0252ec2cd8d19306a37da029c0210756001c31480870956125c299853b0a7a1484a1d80530e0e001c2d681af014e0284414851b316251cc7284053807e014a063c1af0b6660d428680a729b620a400084f72b49029e25186ab246a21e4053857b05921db43414021800e18a404384ab092e14f4a1d86ab004203240639615008205ec5e9942901c358141e490c4818f00840038629010e12ac24b853b0a7a028402480c909561aac04393f32caa004c1a7835b031652b49dd94bb02fa40fc6eb40a18c5212ac3558f3d2472526c041c0bf00c30b7c18840538c52021c25584970a661aac9f9965500260d3c1ad818b277652146f54021800e18a425586ab1e7a50ec0298021008a3bec8ba82911ab255e2029c053000e18a404384ab092e14cc01080451df61bca010c05300420b7c00384ab0d5617ea029c0070c52021c25584970a6614ec003804d91ea585c2f384e08043001c010803d3002458201ec2bb1679008601080070c52021c25584970a6650ec01e804d22ea146ca3982911c9901362d980070c52021c25584970a7614843558f3d28760134188945724a21d6c32c82931ebe417439d925c809b001c31480870956125c299853b0d563cf4a1d831128ae1d6c1d380bf28e6100c599403d8042001c31480870956125c299943b007a45d428d94731d7500f60038629010e12ac24b85330a761aac79e943b0622515c928875b05263abc7ae91b720b6013c9f440278b9a12e2010c0070622004e31484ab0d563cf4a8b400b8c5202ec35a85cd2ff9001e002800b000e004c01e804d00420184013808303ea468c0b485b3000a0a7420580531cdd020e0058007007a020c25480af05be4cd4968409f8856001486692af082e4772041c03d2c560524003806108e602bc0058013009a0084013842b000a071406080a1028a27fc4fc92670b9a1f544148a07246a1d0ca5191dc804f00148e990bb22f203840d380270b66021400280af08e6473422b849f00aa207c78380830d1e45d45138625151212a44ff8593092d0186010804d007a004c003800b05be00140cf962b01ea04a4030842b019a03bc555845119ee16fc5508ab1034e16cc8664061800a474c85d94ff20cd008601e8013004205ec03084a91095018601e8021008205ec04f80f70016031c215804d000e00140a2810b02aa14840798ee500c24832079c00520d2265476d87551115008607b80c7009a00f4003800b000a008483c90891cb216cc0b4829d00a756ec211882a8043001c07b80050042031c0058007009a03dc002803d05be007c6f780531d1503be215800501de042c00f80f282170014769806123f103be83c80ef211103de026803d000e58ac0bd827c81e70a4490640efa0d24202063c013000e001406380e181c23afa063c04d0026001400391d30b6645e401e800b2c5602bc0a4817b2ae6419c8e6811709a20a44346827b22ea069451384a90a7216644e5966514e9013601e8013018e12a4303804c819b05843f5404d800e001482a800b002600f40638007009a033407780f111a2091a078c0051d4d03be25480051d7e42ecbd4860720cd031e066804d007a004c003800b05be00140e280c1018e10ac07788af032a03c408d806104d64352078c0051cde) (ReplayFast.packedGroup 6 0x3704355952900be161c03695fd0d0502b631484ab0d563cf41ac8a9528f901b635586290b164954a5c868280d325644c382ed12c5013635595292cba199c2bf825104520b3ca15400b804a001c25586ab0c520084005813d11ea4fccb0b96691b82135c0858d630f7600a615e94fc80170094003862909561aac79e802100160adc47a96171b82135c0858d6328f2519ca4d4025920a00860098007000a00840148025009a06ac82a800505c253fc09b8e6e809b004c0108029004a021400380452c3612b402685730159013602680290332004c0108025000a03d409481c5018226ec05a87d91db64354840917511a2470a012c029009a004c0038025033e0aecad140258052001ca43808500420afc05795a3004a12a429695c72c5d00960098021009a00a40cc8005038a03040348024805301340098007033a03240148013004201340a480c9000a03d40948007033a066c3af81c5018226ec05f86b72cfa1984b40848d092218b431580cd01ba01b40e5868c819b0b7c1888f67161230442be40c9800e004c026819d03361d7c010803f11ea4fccb0b8105099e134c2a9806d09524dac131956b2c1a4bf427881270ca651f46028a590f060074046c34907ee293c67c897880db001404680c921aa420406a91e4809b00840098007000a01340229793019a01b4b158132822306ac09b40cd819a4dca036c007009a02140108013000a01b409480f50316203c056c4a90a5a16e497e860f092d01b6b15804d8042004c00280ad0222013407a817d027241e4036903282730014010804d01ea004c0568129000e044409c86b7031612a40be810929fe1e5a084c005219a0c04769404d8026008400280ad0222001c2fe804d11ea4fccb0b95a7098605f40bf84a92ad65954b11810920f240cc8919070821302b408b810902872ad42828aae8213097c084924710a6471a056c0ad262904460028021028603d40948007002604e448382df0622062c254852d16a6125c3af8110831707140608aa08287001c0108013000a23d49f99617020a569c0c1808d028605fa0c1cb530ca258320bfc4cf0042004c00281c501820234b058b2901922c9423391e48273008400280f5027105f60028f251e1e53fc7c04143815a4c4a010c0070042050c0bdc0450c5212ac04284970d5614b4063845c82870114a2d8129285218a42558085092e1aac0a186bf176e17641bf817b018e1734281417b808a18a42558085092e11742a68dc0828718a42558085092e1aacb798a7a818f131405340958c5212ac04284970d5615442aa97fd012a53f2010c007002600840ce88bb018e05ec094956b176e05fc0be80bf02865ff20becbb702f905fe3558629014e130c1da8b3882fb0b7c188862909561aac79e847517ba116a0bdc6ab0c5217f402688f52c2e130c59c877d269205de49685051265031e00981c5004222ec0ce8007095618a40bb8129101a247c5508497022e046c3e685211ca2031c729417789561aac31485fd009a59a401f88f527e6585c3698d6328623704262928128ee125ca7e82bd075200741a483f8829b0ecc8be414391d612ac31484970afe278209ec5cd1b81015695384968043001c09e8029000e004c09e96f3025212ac3558629038a051c0cd8055017e1144bfe96252046125c2a785310042196202acbb700aa050c00b814c82ab358ca1894fa829b11742ab8dc080ab0b7c188862909561aac79e94fd0cb2178c2f389d926ee125c91d9555060e250402a8857234245f41d88a54828f004c0e2800709561aac3148a5f0ebe02fc32c9625028b358ca1882af11da1bc20a1c4ab0c52153c6e0413d800e18a425586ab1e7a004cb34803f11ea4fccb0b85e30bce5bcc91d8dc12c1a134c2ac8bb70a9a155c0e2849729fa007415e8349004e1b740858d632862582c399899b10020fe430f8cf9120d042eb0b966929a254a2010c0211ac50156494861f1285009e194832b069e0d646c283f880430d1435f835f2505004e00380130042011477d8027286e05ec5d9962b0746001402a80838056042c09b80051d923c1c76d4027800e00840098005004e020c099c1ab026e3a9a085c00523a610ac0854083804e001c01080451df6004c04394870bfa4fcc47a96172b4602bc02685e70c9a194c32b81311b32131c59c85cd05ae00ac04188b300f60a24935843506a221aa041c25f248e2cec536402b800a18da013c0070042011477d8013000a14cc0c1982f004e50b43ac8129095a04dc72c8ebf050e3a52013d59b0043004c0438007000a0084013802b009212a43ed937b0c56020c2b9862b00924f74ab5845d08be61ac427864506ae0d9c700828d207d020ec328c2d05e6020c427402b802600840158005026604de23e847923d504ce002812f9dc211dc764402b80260084013812f0b02001407a80072ad612a40028f6709ce00ac6ff847d19e500ae7b384e3000a4f9412795ed0056116c267846b0b66536c3fc87fb10fe20b4443851f03da152c3d48ee908fa485a097c027004200a40034111895216e44c594d327ba1334a638de90c9e57bc2874029a6d6583435b80be804f00140098021000e00a4035802700aa0a9c0888f070dd504462518ec91b06477202ac049094e61946168f6708be135cae18b86804f004c010802900d6001407a8027000a)) (q (ReplayFast.packedGroup 6 0x3760038e1d0b8e385c6578e2119625bcc71385ab0e220334709828b0bc209a45e8926917990336b7984ab00964be412b85e508ba268c11840cb895602e487e8d131efe5b8c064c03f2c96093ca9440b7816e001a060c2a5284502de25586b12cdd02b604394e90143004c3178230813f613c92d9236801712acc534007800a001c00590f6810718a42558085092e01143558f3d24fe117425c8d5f28ae0334063406d8d7a1d82005c00b000e43ca015c12724fe599c37d8045010a12ac270824f098a04d4236400b8056001c879800b00da001c86f8dc127e6516c35586292cd2585c47a84ab0bfa54a426b810b300615fc2c38dad28562a0c462931f2bfa627c0568ce9260a21a4983912880db59a4005806d015e020cb3990bc810712ac03680af097a1a4c005830330064b442d195a30526585cb1581490ad223d426785df000e0ad405080830a962224452864321e9020e18c8447225501b600390f300da285400390de80db001c879800708ee01b404f80b70106001c59786af11ea49a4093803f0956002c91395290cfe093c11d858d0a8e12dc01490f8816f001c79540a18016001c878406d88ee002c00390f11e56027c0038b2f001635e403690ee813f59a48754083800e43ba036c8f50bca585c267803f2a52093c60880ff0b1a18c484685270cce4f0c2d196192119002e4828007010600140058e8508fa449a005c083000e0014005957300d9020e00582cd120a001c04f80630252002c53c84ab185a020c23e8d8c813f24140058007019e32f46608129010712ac022808524fe1174b79926909a608c45118b0700df1754676406b81923702005c00b000e0014893800b000e0014035847d1d0901b688a8477224d01ae00280070016449c08284772229002e00390f3001600ae23e80071ce900969b5960d00431ac405f400b800e008401284ab11ea585cb3486fb2de6134cb11800b0a5a16e497e960d1b82049cae090f900521e049d582c1145e27348794029878e267a005d6f32c2e588c269890509560714005862927e63704085854d0ab2582c24b81770c3e2002005c1c52de6585cb119669120a001c846800b2c1600a40158477223d00ae003908d1b0e13945cf851708ee240c8204029a1f6443c81d8b2f2845002eb799669120a585c47a8007211a00fc50a805b2a52138c9528673001601e45978588804b001c04385330956585c01285b92c1a262c09392fe804b004c3178087023a35ec1184021800e340c6808f37095623d4b0b89050df65bcc26996231e7249f43888013004216e4a7b89a30a3211dc10f8f308043001c2558d011a06071479a8d870b56253c5118ba48027021c29984968017001c81b916f016e43fa003c005000e004c010800b00520094015806b0ad212a438c81a700da16cc0a880f102361a3409b847d189a37fc3bd406dac3658540028def1be246f48e9877b029e027a035c0052c36585434480828057009401480070016004c00280ed005612a42c08797034e01ac05f824300da584c103882b0b6a55ac774406d800a081c769406b8026002c0148025000e008402485810f2e00ac2548877000a0b7c35b83110212448c1808cf51dc23b240658f6708be506ca3e82b1087900ae00280ed018201ac14294731cde3b4cb09888f03c100a601080070016004c002802500520214b0a94872c5602bc23988f527e6585cad18ce901c6366403d84d70ca6195c45982d7051212f41ab834f06a223ec254947d253a030401585cd25be01bc4f94029804a001c010800b0026001407693f32c2e133c014806d2ad642940d380a101ba1974b098527105652442da829722bd0376ab593f323fa456c8de9205052e1a9c219922910890286ab5986b000a347c68e8f8d1eca3e54c5b871105ae4b344ba406dac2e133c00291a901c203bc07b81bf21a900a601080070026002c012961709ae133c47a8049000a595405d965d0952295c0e280c109da03840778a0108ce27f2001c2970005002e0038dc10052001c31484ab0d563cf401085b90b7e21dc00580852c2a01cc35e858b0eca1a0c67094fd0cb252e4c5e400b800e00a4010800b0026001403685350a6e0282036c5bf176e012422f94f5009216fc2dc862909561aac79e85e3247602fc16f845d0622213c38f86ad0f02068478c806d126e24c449993071252102430e82768053002c0038021002600a406acdc1019b12ac3148085092e1aac79e8905064a01040668573316a51e438e40cd8c5212ac35589050b9a21dc042849700e6619402f84d70a7e51e43a4868305aa145446287de819312ac3148085092e01042a6845c8053001c6e080070042012443b8013038a002c31484ab0d563cf406480bf049200a440685cd11da125c2b98325316a1ddc3e0884f0dba28144fd84c909f627f2014c021000e002c06480bf049212ac355862925f650cc2e28155028e00a2064c0210092001c31484ab0d563cf416f8311019a241422f845d0b9a178c42794790e92032434140cd800e008400981c5001618a412480cd101a173435a81a11e32275a066c4ab0d5618a497d85c50289032617f94fc80db10542279559070233f2005c00728b6001c0108025001623d4b0b88772cd2178cc0184d7009b032402680ad00d903262f1862909561aac79e8d630f02526c1ad947080db) (q (ReplayFast.packedGroup 6 0x1a603480dd12aa0bbc4ae40e38f7a2312070c3a12c16266c48c8911121e10dc48d40dd80d20bc41758966818b076454140a9a9f655041b08351025a082a028c3b702de0532021c75109561aac31487b70e362a0c67098548057001c02880430166061c2559249005602a4045c0b32492061c22580b324f64ecc47a92d1046e2d6a015c02b2c49010e02880070166492402181871a1901be01c962b01664f540fd95f88087014400380b32636061cac48043251a1c0450e9897031e0a4c0a4876704ae01bc04580dd0e86038407797a12ff61a4c062905130d2415a062c5270e861344062854926862214471881110163aa4751842d01c503be077904f01e2415a077c5270e86134406285491112220444692311186466c8ca842d0d4a038e2d887b481c31d0c0038187204a429c85084d1085a1a942d8871126864d4206ed17d0e7a1a94988909c811745bc3a0909b0a4e45a43508d5080df1d9c00380b322e646348c9871100dd019e8ff847d1da90146033919d08fa014400380672ff63a92037c73f153501b614f831d0e7a16c404787fd0ff6229444393ad276d019e033800700a2025c070806d01160374037847d266e1fec443918d0cd64282037c02d08fa42bc03791b881bb022c028980308fa4682045c06d00a2001c2e09803189e019c04b80e12ff6022c00397fb012e12c42e084b901ba0a7cc018c4f01c603bc3888e551cd63b3cc32815b0b625f22077c29f1d3e1cf42d8831d192a2dc46fc8c1881c73a7c72f85b128c50376c018ea8811745bc7598e611d5e1c440ad873d0b62149c5b88c952a621d9c0c48e4a80db014400385c100ce5fec4239803189e388470e8e270e22037439e85b118f232544d186f700d9019e0288007135e025c071808b009e11f40779051266e1fe44088431005a054c08c8067313a012c22e84cf1016031485040ef81c20f2a045c0073006313cbfd96b3000e14b4070960d024e1a4cc0184b10b82262c04b97fb0066054c04587fd114a21247548e99053e3a8c38880ef1d361cfc91f861b0c8503beb1f819112664bfa071c051108e001cbfd8e14812f1704258808729aa06ecbe685392a361af44c681bd2ec2025c00c824e81c31ac4066c0bd26b1032e0b684d12f124eba037c15b0e7a16c4690405180a201bc18d805100de1da4028804f00de4cbc01680cb08fa37f48fd8b8b2a2a435c84180ff0ce9032e00384ab185a171c48280e108fa420c91790d6814702f4c04405180de001c0288ed901da2832028c06f016e12ac00380cb0146033407180a90956001c06b80510c1611dc8fd95152105038e255800710c602a2066c00723663b1c06b88630c16476ca8a906e8147001c0768cef1d6a3b7cc3a8ee70b561c440668ed12a2a395c0249865099e028c07f87ae814739b418e974f01450336c3a8c4f01da171c07a8f3f05162f42065ce231f1603b4b4240ad88fa4652037c06f23b201bc13f80ac818311e48c140ad816e032c03780ad0956001c06080cd01ae3a8a066c0071d4612ac431860b231a545482840c1816e032c03780ad0956001c06080cd01ae43b2066c00721da545414f88f52c2e54cc30585df099e169c90740c1816e032c03780ad0956001c06680d71d16001c25580d7053e030423b86eb2a7d035e01f88630172112cc108b9302424e3403d801d00b20a2424b83832e7e0c92066c0cb00de02b414f800708ee035c7608cd90b8e030406640d78956218c8bf40cd99ba3994637953c818312ac43197911996025a056c06f016e322204bc4ab0b8e02b2037c007016e03b4065806f012e0a7cc3a80c1019a4cdc23e87fd0ff6482c45288870b621cf49e493b70bbe121cc50845a819b0a7c76b8edd0d4616c40668e9101c65092066c73d19ce012c97c845d0bbe133cbf995ad063a03fc72940c1895e001c04b8c2d0182013c016933708fa1fe48fa8df7086220442e3890501c241f4868811902a6031403380d70a223cbc28580cc818303b47504097800e03b4656406f800e03b406580ef012e01bc14f951501ee11f48d080c120a103de14f8ea901e2030472394251caa038e91680e281830124c3280c108bd03c602592f908ba03062ef84cf0b4d01be04b85a50a4603bc2578c2d019602dc188916f0182013c0168b8b169654548b0847d215e417c043839f0092619426b84df0bba117c037855a818303bc05b916f000e0c4404b80ed01960cccc3284cf178a2204445974f0ffe3984a7980ff1d11025e0778007016e032c0608097266e1fd491a955108fa46342578c2d0b8e038485040978182313c00380ed1d523a8c2d5829f000e03b4257871101e2049c07b828b0212025c50d84b717a104262578c2d0b8e24140708bd104d24d8422040f7800e3a7c07ac4af185a171c06640f1800e629c74f40c1800e45bc060847d095e30b48dc85c7120a038499940c18b56001c18884af185a03b47578eb30b8e241438880e11c96033473080c11d1103bec3a800681db594406440cb9892032c2a08007019222da071c2992b5d037626784d130ca3832064c0b92c4a049c06440cb9e9e02dc00380cb01ba5b6a070d7910159037600380cb01ba2dfc2558c2d009e128c00385c7120a5bccc538127015a11f47b08f0b1f1e3c8401781190b5655440d88529100a201c218889100ce15e4c4e85050199) (ReplayFast.packedGroup 6 0x471c89b92090006436205bc0070172008cb86802727e601a4002914918be0d0a055d1b520e24554a9591e480a3014401386b7000e02f4b128023000a04bc01386b7000e02f4b1282df062259640348023000a5954b0b803f091a5d2c26786cd014e48cc26380c5230e11dc8429137241260e46d490d9274e4752034c023000e00140558069030e11fa034c0b70a8202ac0138023000a044403440b78156008c0038005016e02cc23f40b7800e031c92480b6818f02ac0318023000e00147c095a92db502ae0118007000a02ac0c38e252e1a197a055c00500463a9c0638541000a001c01180e1004e5c3447a96172ff62684b1181310f0e197c055942f305649ec6cc93d70402194c1db9211211647ccc1c90e0818f00140038023018e038605980b91c49031e00280070046038406392490cbd038662995a91da501469ee8027800e0144c02802680a3008c01380e1008a0142070c023000a037e8cf8477230d031e0118005018b47f423b91dc81530a848e640a380460014abd409f8046001425284792a2a4792013c0270103008c002806788fa467a013c005004e008c7534051927a1eba013c023000e0014b8697fb11ea585c05c960b0102009c8f7920d21121394090807b05ba4a8cc1b4027800e008cbfd80052332019c0518005000e008cbfd88f52c2e133cb86960b00a2020405492ad0df602e45e4809f225a048438d807b278e2c1c84985a30b9654e435d8149004e148cab340a98bbe02e47c48f0f1ee23d947c08121053a169c03d8f952546172c5834027804600140138a7c814702040338051000e008cb8697fb01722f240db809f8046001406f408180a2585c26780072ff6008c00280811f2248049068033013705b404d4081ac2e014403384cf000e02e4bfd80232e1a001404080690152172c25d8499013e115c05b80a3233102de01181f48153585c00380b9099e5fec011970d000a1aec25e84992332008c0028081013e115c07980a382da5deca3d829f2d69027e0118005230d01a6011812280cf001c011970d000a0b4c00280070046014403382df06225becb8697fb2c2e582c05c88f500d21d9c051844b02424e34c1095db280e0db400e8b0706c610e43c385a3064e4de424b84b3076e3e54902921122be45f4291809e81475bec3b382df06225c34bfd96172c1623d437d80b90a120a0492085e50f1a1b34098908b2b4e007422287870f460854b564069800a001c011805100ce0b7c18896fb0172585c47a843f00d2112c090818930a2084caed940706da01ecaa5841d2a9a0fec18483b7234d01a6284905480cf0b7c18896fb2e1a5fecb0b960b11ea1bec05c803f01a61b34c378131089648cc3b08787050249043c684392b4e0074b56806701720a0400d96fb0f1a44b40698347047e0a4c32f82150f464814bbd921080cf10e4b7d832109661e8c8d34051800e008cb868005120a037c00380232e1a00141698007120a008cb8697fb2c2e582c002805100ce01a4a5a82c7014600140118905000e5c3447a85df2c2e133caa98477226e57948ea40a39ef63e247a28f7105462fda034c0070b8e008cb8697fb2c2e582c47a86fb0172001489695a70e36197c956806908ee48242728a810a2e29fa034c6fb000e44b438d80232b4e00148f59543046e0e2a033c0070172171c26088630046531435d4051800e171c011970d2ff6585cb0580b911ea0014b7d95db160e047c028865f00ce4b841b6914f02f2157469b87870f464844a1190e080cf001c011970d2ff6585cb0585c72df602e4aed8b070bea0494431848b120a00fc0028281248244f400d8059047e0a4c03390a528464662033c1790ed50146b8697fb2c2e582c2e396fb0172576c58384c1024e1a4c431848b11ea177c21f8191041e5c3c39d8051280e040c88d841d07ea0a4c32188a70ffe40bc32f405190c6122c0c8970f0e9e02e42e384c1024e585c26988f524824eac9f8805906c6494a015c0b90899009e8de86a52409008e003802b0c521aac2558023010a02ccbd0960300aa58940518658804700ac01180071b821aac31485cb081d008e0158dc1004e00ac25586ab0c52001c2e385c10b960144011801d002e4f7491d845f08ba02f405c820903fe08142f1865702aa0a2c034846f0622093c9ef8c1106aa1d34a0b40518b9617042e384ab0d5618a424b872b247608240ff805100ce028e25586ab0c520272028c6ab0d7e18a42558f3d0bf20144033c45b08be012406340518bce195c975970b280a51f49bc84c913a9009e0158dc100561aac314865929fa12ac31a8007039a171c2e085cb004e005c05b923b08ba02e410481ff040a4db442b80a900a203846b1405190ae45bc043801d0956017c23793df06c20b5454f80c500cd009e01580070b96170435586290cb217a4a7e84ab013a028c15e802b0c521aac2558f3d000e171c2e085cb092e196404e9625041207fc028986509ae133c05180ed0a42168ca7e8293004e526caf68731076e019c0549567018b056c18a831c81530fa471340518cb217a4063845d002a11bcae184c909de51f41aa87310e6e4af41fc8050813b358ca18906280ab02cc04e86ab09565414b0197a1030e0214314872b25d24bac5e9805524a2625c0ba982b05660064071813f01520f2406240dd816648ea021c043176d)))) (q (q (ReplayFast.packedGroup 6 0x3bba0edc0031f4907660018fa883ab000c80b41d380063ff20e8c0032041073e0018ff08397000c7e841c98006404a0e1c0031ffd06fe0019000837b000c7e441b980063f8a0dbc0031fd906ce0018fc08363000c7f341af80063e6a0d5c0032009069e0018ff68333000c7e5419780063faa0cac0031c71064e001900e831f000c80c418b80063fd20c4c0031f8d0606001900c82ff000c714417d80063fca0bcc0031c6105d6001901c82df000c71d41658006407a0aac0031fbd05460018fbe829f000c7f0414d80063f6a0a3c0031fdd05160018e40827f000c7ee413d800634d209cc003196504de0018d4a826b000c6954133800634f2097c0031a8104960018d4c8247000c6a4411f800634ba087c0031a51043614d85ad10e5040601f84610dde2f1c03c40f98dc6523201bc5b3022e00dc268881680cb1dbc25085af106d011e07f8c8709861c3426792ab2c160d741b2810d021e040409192590afe161407c80470a3a26a40928ca72c1a170409784e1207e25e45f0804900ca125c22f927d2836177ca808ee10dd63b8c76f81cf01c5011e64380ff25560434080960b024649642c38047082203e42b48b15122e049458b811f0ee6236c976837d15a204be1b284c32c1a1384024881908be08bc19d4125ac1616142bf92ab06ba130c3868557092e506c64d41238a2e146458a4101974e147456240f9800603fc643960b0b0e011c38186ff0dee1bec36186df0ad24aac1b2836106aa03e420881010f2a047c28e8c47193e329c19183730e42048c3ba86630c0a185c650866f186604940d9882510b617cc2e09110824b0734524892a8247000c1b988d911be4b1c41382230366307c0e681cf167e2de208fcb170f262c52080c41102022bbc58b8b1516221dcc1ba861907e1040600184110a3a311c64f8ca706e61dcc46c88df258e209c11181b3183e07340e781d516f22cfc63440ff95fe14442898b14808f32a428e8b188003000cb0685410982199c05d80fb00e2011c00080ff201a13942d68d9f18fd000626080bb008e150403884b90916199cb0680010ea6157cb0585ad18fe14142838c912bba2c3207fc66308661dbc2d78c448003150403880fb0b8a0002023c0032c1a199c80284770211000626080af043a12e4245960d0056130405784990002052446380030cce095480440018006199c2b185610e761d5c3a5811f01fe00040238eed1f8a24147cc400196de16b400040ff8e76198c0808001024603fc5b0400180063f3c7e38eed165e189ca97896d08ae17c403f94ef113a00042b58468824704040e981dd02464cfca788b3515ed047e3a587570cce198c08f8111008e04040e981dd02464cfca788c6d15ee15b4b328c5682472e645628db52cca2ea42b68b9c820331746da933f1e0213d43764047800610ac0ef81d103b63bcc5d18b0d2e6e07140808046823f2dbc08ec5ad022103fe6da933f0ae22df2038c0f101f61a4c07f84c10cce00acb06869d0cc604240888d9f00e104460018fcc8213000c80a40718d26199c08184e500e1040e001900680e316b4482800300e22c0c08b8fa480e30bd40388c2705ce2f2a07fc0030d3a1a7c2e2901e81f703c433180fb01fe000c29684a926d602e47e181c7092e583435d864511e903fe001936b01723f0c0578ef12ad63fec7fc80ff08aa1d5c7d884cd16a6133c0cb8f9d00660c5a07fc003141e3f5c8b092ad02ca58741e240fb8cc646a464440f798ca1eb465240f580064042079c8a52c3a490a078c0031fd10386070849681df036c41940e3846a524a070c8c101a2165a06bc6d30a6e03446e1859681a314dcc4d409d8dae18cc59c40558166061c042805509561aac314817b2636027432c400588e60012063c0b91341014e02480532935031625981e6809b585c26b890511ea178c37d9803009902de7b384e705be0c44127801509d652cc00b84a7185a1adc52c845908b502a62dc810a8147194c25c409f8006406a048c035054a1784182809081035dfc4a4980c80df1a64c06842b2d2501a60a581a91541014e26b845c80a312acbfd80d6809f18a479e9456804f0604b154023ac2a0104ab182b900a5001e1149320800b01bcab940038102008c0028ea7009e009c0018023000e585cbfd80b902422684b0582dd30d614742838a7e809f000c0248069004e008c0038005094e5c34482986527ba117c0558cf31da6133c26b8e951dd257b401a85b1063a39bc29398b30a89000e0028023000604dc02880690006013c0138023000a4f74aba8119013e11f48e3913723fa6274a89936f01f5027e2538007004e171c0028023314e5c049ee805100d2000c016804f0232054c23e91c7226e627414b8d8901f501460348003004e008c0038005013e0144054409f804e1adc00380bd2c4a59640018069013e028a054c6b7017a58942e3903d08f241c4054915480a3009c35b8007017a589416f83112cb201a40018023000a17a49f58661055a03441c893090cb6226c316950527ae027c21f879b2115000e0288023000a000c75340ab8d66172c25c400380d2009c0118007000a4fccb8697fb000603140558477238e421489b952b2411000e00380b9004e2684aed97fb00465c34b0b960b11ea4fcc03480050b8e31cc2608b070ca6194408996572e1e05240c880b708ee) (q (ReplayFast.packedGroup 6 0x8c11a96eb26d60752011c1912d9a14842e4970f006e2472002c005095602143148497007a14ec00986ab0046034c0539666807b00f4002802301a605ea01ec03d000a1aac02a802301a601ac0e68075008650b4c1685df282201a40f4821f027e08140f5811525e101a60e681c501a601a40b0833516420204aad8870810307340944069839a07148b081fb047645d41338115029606a4410883105de2caa021c06b039a01d40e2803d000a1aac31480550046034c9289881008604a40fa828703f608ec8ba811500d101d601e80050046034c04a819e80d7001406e81b2807b00f4002802301a605ec00286ab057653f43a6862924c212ac042954f092d00160028175000a015423e827a80ab0014a2d81ce80871aac31482bb0572500ca0886588047010c02a80850c52008ca7b80f08047010c02a8023049a01ac0c940438086008c02a824d030e516c14285410105010e02a86ab2f4202142a0961b02f6585443b8251023e1aac3148b3909564dec79e8bdd0dba19645a380430b7e53aa02ac023000a07540ec8005010a12a49bd8123026e014a011c005004604dc0ec81230ef6037a011c05500ea0734011856928b6035203ad45b020d01563558075048e02ccb12805480eb061c087890528b6020a002d61b000901be04281dc800b0014ad1803182f2003623e81b6800b06e415c81f5000a0034059866305ae0ae49d9927f1b320a2c0db865304022f7a006c00d000b198c00281b108ee06da013c541011203ba006c00d0126198c0428179051a047c0db847b0362129c93f8f6708ba178cc5e890c801b0ae40fa82bb042a0ae43318085001a09ac1458219004e0bcc23d818a804f09ac13681df05720aec12282ad069604540948acc801b0034134826702dd003615c82bb036605e4215828b036e284c34e84510d662322004c07500de003414c80270062099c9da9243114210c441a822700124c8a013c02702f100360dc8075039a036c2a086270c6a198c05a8073001a0264040927b049a090c14985a925b9003603a81cd01b61504040800d0cc6189c01380db00ea01bc0728163016a07342a08635013245d429180fa801b01d4331802701b601bc0728115039a150431a800d0132065a006d5851102221400688112ee503960e685410c6a02640408195056e07ea037c06f03ea036c2a08075039a020415a8bdb008a009c14780db004e198c072816f0a825c2406040e581b61504013866308fa5c248764081816a01cc5e18a5c80df01d40e680db0a82189c31a866300de03940f5820502d21d0c05a8099027e148c04040e5ab1206e2037c02702f201d406d81b7042a09bc03740b188fa06fa03ac075008a625c0d94075804e036c03a82390a82189c07280b30162296c02295bf029202cc293916103f603ee040873d22fa1ae4b128479038503960ef80b500e62972058c0db02ba1d0c29386270166020693d8293008a117c6a896670bbe1a4c2679727059901d606d8541004e198c03a822d211a088410e818708f65c241114075816201d401381790166036c0ab85270102039452d81be81cb036cbc38274810302cc06d81570102149c2a0866308f6296c4d8813d2e12070a058c08101b615040138663048e05fc0ed80b308f65c4c1094081830e01d694b80278112568c04082ab004e20cc03995a3055618d403a4081810249fc2ef9667099e58ac0a495a3052602bc3138085016203ec8b087430c82228c44385490a96149c29185a3046603940d340b18cc602bc31a80b124fe177cad1829301b6490c45188872cce133cb158149278a065a06dc08901b620ca040d62b2b460ad40c68027036500de34a869702c9009e06d927f0bbe599c267962b0292568c1498663000a02bc31386350a82029401392431146221c9ed8037044a103403d8265053a04fc0d5917508ee020214ec0af016108962a08635217900de31380270a82599c93f86fb0bbe133c05786350cc60214c07813109c2027411240278a820294ad18293015e08142d992dd22c2009cc078233006e0912112d62b0292568c14992431146221c9ed819681b7036c0784081808a60344508811106a08940ed8187022216cc040406f853a01ba168c4ab314e02fc91c42cfac4657bc2664011a952194c3228955092d0036008800d2da50b3696985428153585ca948a150986129c431810501523702163c165276e086215fc29f03710af6354967a856f16a4931400380065c12159c0032de90abe001932c855b000cac742a78006204a151c00329ad0a860019742852b000c77c40fd800603f2148c0031a890a360018d308513000c6a34285800634fa13fc0031f7909f60018e3c84f7000c71f41b5800606d213bc003201109ce0018ffa84e3000c7e7426b800638ca12bc0031a65094e0018faa849f000c7d3424d80063e8a124c0031f2d091e0018f98848b000c7ce424380063e7a120c0031a4508fe0018d24847b000c805423b80063eca11cc0031f5d08d60018fba8467000c7d8422d800638aa111c0031f6908860018d26843f000c7d6421d80063eda10cc0031ff1085e0018d42842b000c7f2421380063e82105c0031c6d08260019002840f000c69d420580063f5a0fdc0031c6907d60018fd483d7000c7ec41e9800638ba0f1c0031c5907860018fd283bf000c7e141dd8006) (ReplayFast.packedGroup 6 0x6fc0c296d726122dd2009c5b9002614b42548077011202d44c5800b2c1a0094b3496f3024e585c16792ff09a6071c03c802902f901e60938dc101121e04af496dd05821c3a009c077011212a400580312c2e134c08284f100265834093961709a64dac131803f11ea12a42dc852d1316002c2f48a59170e55ac051818328fa1944602801d03361e0c04640138952585c269800b2c1a049c08284f10a5a098c01f86bb151a1dfc3dc87c730420b045a98013092e066c97a801d2d7d01de2dc84a903ba4b44018405f876e215c8314039ac2e096402c803901721be201cc05f0072097a02fc05904b225e201cc039120a03c201cc259019a016401c81dd04c2097403b951d007628e403c95dd01d203ac490817712662494b32862300be538c10c407780b2560201cc039015e01da066c35f06a60d6c1b38365017622fc03d40cb82125d140b240b79302064421f926f041e552464b40b5801606ca058c6b90431029e09f800b02a102760e182131b2a0602033c06702f1026625584b8812f1cd41d4409588ee0062049c0870fb5010e643960b01fd006623e80050a8212a400c96550272010c10540198a8211f400281dd0016023c00c8095026a043c0c4911d1472024a00cc00b000a082c05f93dd257e006204ac54108fa023c0d8800503ba059c2a08093aa52139cad586cf095230b402d800b007e17f49f988f52c2e29641dd9643256201e413480e91241023e005826b03be368c12b818b038e62dc2fe408383c6314c0c44043aad6313c7b384e7095230b400586b7016e012443b805308be506c041937b2bda4c140d089310c3a24ca00cc4a927ba30b4b128f67051655ac09384e711de313c52c8a9280230a5c9f6400b81325fec00c817900861eac00585c10952023c097821727ba0a2cc4e91372ad612e4a128297189e059434987fd002216c4424845f17a2572c02487a90196076a047d7fb00db11f40bc4043aff605e43d583ca80330064bfd800b012e010c0ad8c3b0639010ebfd87ab07d6170400c80432ff6002c04b80a700da4b9c0a24043814e0a7c005808f0ff6221c00c80970b8211f410e866b25ce059200cc0190c7e010a00cc04300ce010c00586270126025434c86e70162021c3ed94d500161504b1982a90032117204ac00b0f56024ca6a824502da170429c84a90376167404387db0e5e262cbe68219012211ec102848f0315024e313802d00161eac2e098af0d26024c11997db0ffa1fe44528811065a0914024845f0bbe0afc31e4093853e4cdc3fe88a52486177c97c8093043e178410e40938126002c14f93370ffa229492185df08b61704c5781270a82117c0248131095230b400a846f09ce61bc36e86ff290611c497c87f524622124313802d0d2625b439e97fb039a15a409d815b0a4e62742ff95a105f2092c8e882cb15e21c4c07e939d0481024e049827900164cdc3fa807f08f65b34293821c81271eac25f4043aff609f413d86272ff61eac1358699053e002c2e0809329aa06ec0bf816d09a200ccad693af119e53040a287f90bbe07ec10688112c66010c08991d1251e5192049d7fb0f5609ac14f800b063a023c3fe88a524865874021400b81e2025404980f1016a03345da9161013a4ab406889af048a05ac3c287fd114a002c0e980912c125874102409d819a024c05a809d04e503460668093016a0862066c00d013a03c40498bb526d2170cbfd89af04fa07ec0b7817f019a4b9c13d40cd8f0a1ff441c822b01e607a2005c0f101261abc00540b58d72033204ed56b0127024c0784099b00a0772049c093012b58440ee4093a6d602f404c852d0b7a12a44c580890972049c04982c305820644b1f970f0e9e027405a84c3012902d61678b06813b16f425484b9024e14b44c581f30b32130caf44093816a02f415f80b9012602642de852d013a07cc49d81f704065724b87933d10aa1c9c37b85f707ea1d8a04ec5bd12ca146448540958e9e0224af482c0812712a42de852d092e024c31789b70972049c33d95c90b2e07bc06940938b7a12a42968497013212e40938095012618cc2eb85d305ed024e2de84a90a5a03840498496812b16f404c809481271b44068809301a50256254852d01c2035c04e809481a714b4254898b01a902d604c80a7813e5fec23e827c8133026405a81ce813302643f98215095216f492b81b90536029cb3b823902b205f4216852d0cc61a7c06980dd12c6261c93b82cf0e2d03762de81f103fa57246da85950801034eb8789310caa248a04cc7f3042a12a42de925703720a6c0be842d023e14b44c584972faa4dec460862b039e1a7c069809901ab4d9c261948e81a712a42968497023e262c06994d30999034e3238c08816b16f46e040a7895230145a6841d2b910266254852d03fa07c4a8295c9083233fa04ac9a509e20d843c44093ab9207bc9b5408588260f4c5a640838d6e0ac2040c4a702e501d622b849b28f501ce0d480f880d7171c3e14041b01e010403994de80d31e4439e86a10e221c5434340558b4a12a425391d8807b171c35d8c730b91008e0c880bd2bbe549401e8023113a010c320863d0e761a4cb76970e8087177c47a82ae8047008c45387ff205e115c021822d02fe5bac4d781948087218c9b5890509320934b3c8248807b08f4081814d012224140a982128047))) (q (ReplayFast.packedGroup 6 0x321463e8997199d005e00b81ce804705240b68021ac56077200bc5a50a4600c4b0b800111ea1bec27084c7098a46a400481dd00fe005c0a4816d02b6084c1248d930282223c0d2872c802f00240ee807f0c4e00c4b0b84cf235201d40d84015853e490a009c0890a4605e4010802d0b460af4a968246801f168c02a84ba800700d415e4001801e110c000801502f25bcc00780132c2e582c001801d11ea0404b34986700de021c0a981770aba15645838025035a1c5a00ac479001e09e2001c003002e23d40364003801e0004255801303b6000c43180148007040c08484e50936085c09784ab022216b4411821d0142585c0014015802a05e200bc00f002e008c00084ab09a613642a684970c62009a00bc001095612ec0078017004600043579269005211dc0c04029802646ac3888127000212ac23e85ab08ee05e410982070172298c530818903ba057c5b840278c5e11dc1504023ac2e01b200bc09900010056060800f800212ac616800f000a18a43558dc1002a50ac2a7852f0a62318c32c82d100c251f200ac001001e48ec25586ab314e37049ee800500265bcc627801d002e0094237845d27be155c054836100be53f418582d0801f003c00a806e801f003c97c85e50096117400980012de6313c2558c2d004608c402d8127024a0a440978d712b8619da00ac00f0096117426992f90bca004c00096f3189e12ac616801d08de11c4ae1898527be30441b080150b8e009c2e7980902f2376495988ee804f0004255801d08de004c025845d27be171c2ab8361010e5bcc62784b7004a017c5ae966902f211f4088821d03b604240a58072804b021c00981e104a6063c13f829500e5005604384d300025bcc255801309721ac433f80150aba573493b8bfd054e248a00ac4950926021c25585630e72021494e81d7133e06440f0400f8026000425580152cce003a00ac01508e2008c2fc80171e75005600a805d08be4f7c9df85f908d9008e616846f08e2570c2fc8230801f000450a80132de6313c255845b08ba304c00a801708de11c44c284ef0bf20d84a359063001e008c5ae80bf00da1e740b240238002285400996f3189e116c60984ab08ba0054237898508e217e4a35801709de0d84831800f00420d5495e836d03ba1ac4c0480232752025c012830b076e0fe40f08253031e09fc0a48072804b168c0008a1502f25bcc00983fd07ee05242a8842727221894012802702a204443108270804f00b408d96b6804b0784129818f221609fa011c2c5089e2d341d74021895612ec01084b8801f07742e395df2dbe3dbc0734001802600048d48030800300040368001000703040bc40018002040c00082130006062408b8013035616b4b0b960b09b223d400780272b4e07740af8023004a156401495dd25362c2c3098ace8053000c0008189001e585c00984d9035616b41098117004e07740af960b11ea569c01180250ab2154c58385051e4e06240d585ad191e2e9430981a90aea2f441118c97071e4f8cb4e812a804b00945588505178e2dc2012c1ab0b8a588c0c087110ede1a6c4998b81018a2de2011c0230b8a1564b118b6b0301008e5818c7d178e184464040018026585cb05847703b6003c2a0800101b60772000c00f093a000c009810909ca047400181112c2e003c00980230ab200040af8109104608740c281bf021a086405886b70049008e0af800f0a822d9c01180bb13c5008e0388b69096e278a007c01300ce46a406f40038046000c033970d0479000e001800f01da01b2007c0230361000e00180230206004c49e9136800715040e688330046171c10d810301da129c0bc84b90006116c22e801503b611c408c85d1001e616cb6f81be8007000c01181030436004c01481af043203b40bc8541039a20cc08c80ed02f2099c10d800f0b8e129c25c828b1ece1aec0df92a508aa06440a98aa28053129c00180ed02f2004c055821903b604241458f6702ca627430192a502321dbc569402388ee004c0848c4109ca150401181cd1066119400185c70026585c47a80b90056582c6398029013e26849f9865300d605941518c14805323d42ef80030a82008c038802b0c6a189c03b80b90079000e0328003004711dc0ba400380ca326412a806500525d2c34988f50bbe326494981dd0026189c011800300ef076cc1281be8007004c64c802900ca008c94981dd007e5bec1f2974b2a4a23d4ad388632c2e02f42e385f100ee05242ae8091000607e4189807a8007189c34984990bbe01e43b6867111560f8c001960880f35bec03c8281061201f40a78be7183901e604087990c12188c07b4077807e5bec1f2886311ea4a4c0ee82df062202f42e393890d920db491982812c8a0a9c4294023a5260774313974b0d2602f42e38c732df623d42ef95252c2e582c031807f05be0c440c8970f05b21cec065863b113a21ecc2582c927e2501c88d82b300450196b7d8c9925260774a9280bd0b8e004c13b81ab047a040c0c0809d0b561c443b780b68053326494981dd2a4a02f42e3801300ce310413b8065005202740c08191087e083caa487b0805302f422486b90051019605e80650d725bda032d29303ba549405e85c7013a064421f89812dfa3e0a014d3e70fca0d841a88425025a0842012c15f02ea027c08481650b5e01943b78d95043a) (q (ReplayFast.packedGroup 6 0x7740008217025e03d400586b70d6600c410c816511ea585c9f985b10c8a014c2679137006a0a5c9f6821d01260e7c0848da9037d002e003800503ba03d409782170006119403f8001001605d401888f52c2e4fccad38053099e44dc006848b09520424b058da9004a06fc0ad839f04390036003800503ba4fcc89b8035000204bc10b80530c5a585c26788f52caa515c25c8219043a168c008400b800e18a42558001009203d409782170006119400281dd1b8248ec22f845d00a6013c6b2943109ae08743bb878128f2418c276815b176e07fc0bb4003800e00140ee80010006002c25586ab036204bc02489050cce4f74c32845f01ea168c89b84cf009e00d410e97db24b65362005c003020600c4ad580392a6d000e0048007000a0004001800d0412005c036800b2c9601340de400d800601b400386ab095600140ee800100c6585c9f99669097a370426780b90b46002c2b4808f287601340538b2f296e4232005c0070d5612ac25e80b911ea178c000961709ae37049f9862910ee042c2e68d650eee0a82001c003000e0724033823d003246a2001c007000a07743318009001603c401880192c2e4fcc8d484cf029a062400181aa8017002c0768030801700340058663000e00140ee8001031600c434e80c72c2e23d405c812127e661ac0c0938d00f6582c0a68047160e007402c9421052e12cc42c865303ce2f8a006c00700021adc05e96250062031c090986b03021a6c0234007800e00264828000800f03c4000800703ba00c405787e70081001e01880090002592c09080070076003405e800b0a82585c2849669001e5674b7d84cf2c162e4cc10801d30d61b2c5838327064a004c24b80370966010a006c0090a8200c4064825a801300c400480010092001c05d88f52cd22f5c12d4009800e00c403180bb2cd200242f58082801300c447a800701760004024966917ae177cb0b84df099e01fc0b3800908ee0032009c155046a00d415293ec801b05d431380e300ea059417d81088013059c05d823d0206038c0488181029a1ae414080cd27a601ea003c009001a05e4000800704e2592c12d400d8c7e002601880070a820004b0b88f5099e135c26f85df00121e4439e85b1001a043c0ef8135165e4f242d388a30332221c254854b147251440db86bb00d10036b0b84cf11ea0004005964b1912177c14f85a723b1002647a85df0002585c26f800700fe1504004916f03c20a7c00581212c9602e4ace818f00f64f1c0c0960b003a148c22b849b09ca529c0e884ab00a2326c9ff82372602305a004c00700020124b0b81b30002002c090964b0172172c03d93c72c16354c5834007837200a400381470bbe574c3fe88a5002a00c4b0b84cf205a52442439635058e05d4c018108800f502c000c001000e03d40368007000204cc01340078026002c00080070222043c004961711ea61bc0988c112a52437a004c01300164a5c003c009002612a400384bc801306dc00681790002585c47a86fb09c2130ca9488b5001a05e4b0b80010026001c47a86fb09c2130c36d84a9097216fc38a8b570d9a02bc0ee80bb0036168c26795130ff6221c2a5873b105a1fe4408952d0a4e00cc00585690056045c6cb8497112a07b40f280c306621ba4213836f078608a40d284070b4206d44128851066e086cc108d5b17ba107c1fb4007836e01b400386ab002602540db40078026002c00386b90d5e007c0ed8247049e09140ec801b0012077414f93750789007e00386af002616fc35c87910952002c000802311ea4b442ef81dd2a261ff4452801f0042544c3fd8887105a1fe44089617099e16cc08b844b2a5a152c06c81ed04361492010c0130b7e12a496881dd2c2e23d42ef84cf00461ae434981b9053e233c2439490803f09c40ef80150395006e0a481670041001e09380130002585c003823f03b604c40b888b4800f23d4b0b812700260004098986f1822001cb0b962316ae12a400580bb096e1aec58385970b3222e44a58c58800f004c005961700021b34093813102e223d4324844b000e08bc00d4007822e004c5ab84a90016585c01f80232c46049c000986f11ea04c460884bb0056125c31286fb09c2131c986844b0d9a007c2ef86930ad2287c02b8059005a00bc0ee95a3014a56f414995d7088e001a017c1270d26002c04488cf03460674149833d06d60704954402d8026002cb1581dd119e0a4c1418a65028500ae3348176803f585c09380130002027c144813102e21fb2009c001002604cc00f8179004f585c47a813130de3044a948488803f00040098e5c802f59a40364013802e009c0bc8013000a077400f802a8027004c015c027020d004e000801300560774022927f08ba1bec53b402b804e05e400fc02b005e134404d4013895600aca8a806f03ba125cb33802702f218fc013817908f2004c2b282788027009c0bc802b2a2a0774000927f002661bc059847d277e04440b1801f00e606fcbfb821c8027009c26883eb3002581c0ee80bd002500ae01380ad02f1009e000961711ea1bec27084c32a52110c8ec8027000a54540ee4027acd2009c0ee977b00530afc0a340278956022c0674017802e00c48d491d8802f00c48d48443002e00c48d4951503ba001412d4025a78a220443c84a10b4a148c22b84e500ea19942bb86250cda) (ReplayFast.packedGroup 0 0x4800108ee000a000c007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37561 : (runProg 6 (evenMask 217) (s37561,get4 s37561 0) p37561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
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
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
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
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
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
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h71 h85 h98 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s37561 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,(R (R Z7124 u71 71) u116 116),(R u1 Z3 1)⟩,⟨Z819,(R Z4779 u8 8),Z7840,Z819⟩,⟨Z1553,Z5455,Z1553,Z1553⟩,⟨(R Z2644 u116 116),(R Z6696 u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3742,Z7285,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1027,(R Z4884 u8 8),Z1027,Z1027⟩,⟨(R u37 Z1880 37),Z5820,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2840,(R Z6789 u116 116),Z2840,Z2840⟩⟩,⟨⟨(R u91 Z544 91),(R Z4038 u8 8),(R Z7430 u116 116),(R u91 Z544 91)⟩,⟨Z1233,Z5026,Z1233,Z1233⟩,⟨(R u44 Z2229 44),Z6042,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6905,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z705,Z4518,(R (R Z7600 u21 21) u85 85),Z705⟩,⟨(R u91 Z1421 91),Z5191,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2411,Z6308,Z2411,Z2411⟩,⟨Z3251,Z7025,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3447,(R Z7172 u71 71),(R u65 Z26 65)⟩,⟨Z898,(R Z4799 u8 8),Z898,Z898⟩,⟨(R u91 Z1596 91),Z5506,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u36 Z2666 36),(R Z6727 u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R Z321 u8 8),Z3813,(R (R (R Z7328 u21 21) u85 85) u116 116),(R Z321 u8 8)⟩,⟨Z1112,Z4904,Z1112,Z1112⟩,⟨(R u37 Z1972 37),Z5863,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2870,(R (R Z6813 u21 21) u85 85),Z2870,Z2870⟩⟩,⟨⟨Z602,Z4126,Z7480,Z602⟩,⟨Z1253,Z5060,Z1253,Z1253⟩,⟨Z2276,Z6098,Z2276,Z2276⟩,⟨(R u57 Z3106 57),(R Z6928 u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z721,Z4659,(R (R (R Z7629 u21 21) u85 85) u116 116),Z721⟩,⟨(R Z1494 u85 85),Z5291,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2434,Z6379,Z2434,Z2434⟩,⟨Z3273,(R Z7044 u71 71),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3512,(R Z7198 u116 116),(R u65 Z66 65)⟩,⟨Z931,(R Z4824 u8 8),Z931,Z931⟩,⟨Z1647,Z5606,Z1647,Z1647⟩,⟨(R Z2778 u38 38),(R Z6747 u71 71),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z406,Z3860,(R Z7366 u116 116),Z406⟩,⟨(R Z1144 u85 85),Z4928,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u104 (R (R Z2063 u100 100) u102 102) 104),Z5972,(R u104 (R (R Z2063 u100 100) u102 102) 104),(R u104 (R (R Z2063 u100 100) u102 102) 104)⟩,⟨(R u121 Z2931 121),Z6850,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z666,Z4206,Z7506,Z666⟩,⟨Z1350,Z5088,Z1350,Z1350⟩,⟨Z2329,(R (R Z6154 u71 71) u116 116),Z2329,Z2329⟩,⟨Z3174,Z6950,Z3174,Z3174⟩⟩,⟨⟨Z766,(R Z4737 u8 8),Z7679,Z766⟩,⟨Z1511,Z5366,Z1511,Z1511⟩,⟨(R u104 Z2470 104),(R (R Z6446 u21 21) u85 85),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3296,(R (R (R Z7069 u21 21) u71 71) u85 85),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3591,Z7236,(R Z139 u71 71)⟩,⟨(R u91 Z980 91),(R Z4848 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z5736,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R Z2805 u102 102),Z6767,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z489,Z3886,Z7397,Z489⟩,⟨Z1203,Z4963,Z1203,Z1203⟩,⟨(R Z2166 u108 108),Z6006,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2947 57),(R Z6879 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z683,Z4322,(R (R Z7567 u21 21) u85 85),Z683⟩,⟨(R u91 Z1388 91),Z5144,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2377 u102 102),Z6230,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3205,(R Z6978 u116 116),Z3205,Z3205⟩⟩,⟨⟨Z796,(R Z4759 u8 8),(R Z7787 u116 116),Z796⟩,⟨Z1537,Z5412,Z1537,Z1537⟩,⟨Z2554,(R Z6586 u116 116),Z2554,Z2554⟩,⟨Z3313,(R Z7094 u71 71),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3388,(R Z7142 u71 71),(R u1 Z10 1)⟩,⟨Z823,(R Z4783 u8 8),(R Z7844 u116 116),Z823⟩,⟨(R u27 Z1560 27),Z5460,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u36 Z2650 36),Z6712,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨Z247,Z3747,Z7290,Z247⟩,⟨(R Z1037 u116 116),(R Z4888 u8 8),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5834,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2854,Z6794,Z2854,Z2854⟩⟩,⟨⟨(R u91 Z554 91),Z4054,Z7441,(R u91 Z554 91)⟩,⟨Z1240,Z5036,Z1240,Z1240⟩,⟨(R u44 Z2233 44),Z6056,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6912,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z709,Z4542,(R (R Z7604 u21 21) u85 85),Z709⟩,⟨(R u91 Z1425 91),Z5201,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2415,Z6330,Z2415,Z2415⟩,⟨Z3259,Z7029,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3469,Z7177,(R (R u65 Z34 65) u97 97)⟩,⟨Z908,(R Z4806 u8 8),Z908,Z908⟩,⟨Z1614,Z5562,Z1614,Z1614⟩,⟨(R u101 Z2729 101),(R Z6731 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z326,Z3818,Z7334,Z326⟩,⟨Z1132,Z4908,Z1132,Z1132⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5870,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R Z2884 u40 40),(R (R Z6817 u21 21) u85 85),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R Z613 u108 108),Z4146,(R Z7485 u116 116),(R Z613 u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5068,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),(R Z6110 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3136 121),Z6932,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z728,Z4710,(R Z7639 u116 116),Z728⟩,⟨(R Z1499 u85 85),Z5309,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2439,(R (R Z6414 u21 21) u85 85),Z2439,Z2439⟩,⟨Z3277,(R Z7051 u71 71),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3550,Z7206,(R u98 (R u65 Z70 65) 98)⟩,⟨Z935,(R Z4832 u8 8),Z935,Z935⟩,⟨Z1652,Z5648,Z1652,Z1652⟩,⟨Z2783,(R (R Z6751 u21 21) u85 85),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z437 65),Z3866,(R Z7384 u116 116),(R u65 Z437 65)⟩,⟨Z1148,Z4935,Z1148,Z1148⟩,⟨(R u121 Z2102 121),(R (R Z5978 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2935 121),Z6854,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z671,Z4226,Z7513,Z671⟩,⟨Z1357,Z5108,Z1357,Z1357⟩,⟨(R Z2354 u38 38),(R Z6162 u71 71),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3186,(R (R Z6960 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨(R Z775 u71 71),(R Z4743 u8 8),Z7699,(R Z775 u71 71)⟩,⟨Z1518,Z5383,Z1518,Z1518⟩,⟨Z2477,Z6476,Z2477,Z2477⟩,⟨Z3300,(R Z7076 u71 71),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z172,Z3614,Z7259,Z172⟩,⟨Z1002,(R Z4853 u8 8),Z1002,Z1002⟩,⟨Z1791,Z5747,Z1791,Z1791⟩,⟨Z2813,Z6774,Z2813,Z2813⟩⟩,⟨⟨Z498,(R Z3975 u8 8),Z7408,Z498⟩,⟨Z1210,Z4984,Z1210,Z1210⟩,⟨Z2211,Z6011,Z2211,Z2211⟩,⟨(R u57 Z2953 57),Z6883,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z687,Z4358,(R (R (R Z7574 u21 21) u85 85) u116 116),Z687⟩,⟨(R u91 Z1392 91),Z5168,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2382,Z6248,Z2382,Z2382⟩,⟨Z3209,Z6983,Z3209,Z3209⟩⟩,⟨⟨(R Z801 u8 8),(R Z4764 u8 8),(R Z7791 u116 116),(R Z801 u8 8)⟩,⟨Z1541,Z5420,Z1541,Z1541⟩,⟨(R u98 Z2586 98),Z6654,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3331,(R (R (R Z7101 u21 21) u71 71) u85 85),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3415,(R (R Z7159 u71 71) u116 116),(R u1 Z16 1)⟩,⟨Z828,(R Z4787 u8 8),Z7848,Z828⟩,⟨(R u27 Z1572 27),Z5474,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u36 Z2655 36),Z6716,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R Z272 u38 38),Z3754,Z7301,(R Z272 u38 38)⟩,⟨(R Z1041 u116 116),(R Z4895 u8 8),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1901 101),Z5847,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2858,Z6801,Z2858,Z2858⟩⟩,⟨⟨Z560,Z4078,(R Z7457 u116 116),Z560⟩,⟨Z1244,Z5043,Z1244,Z1244⟩,⟨(R u44 (R u36 Z2237 36) 44),Z6068,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u44 Z3069 44),Z6916,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z713,Z4610,(R (R Z7621 u21 21) u85 85),Z713⟩,⟨(R u91 Z1429 91),Z5215,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2421,(R Z6336 u116 116),Z2421,Z2421⟩,⟨Z3264,Z7034,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3475,(R Z7184 u116 116),(R u1 Z38 1)⟩,⟨Z914,(R Z4814 u8 8),Z914,Z914⟩,⟨Z1625,Z5578,Z1625,Z1625⟩,⟨(R u101 Z2740 101),(R (R (R Z6735 u21 21) u71 71) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z393,Z3824,Z7340,Z393⟩,⟨Z1136,Z4914,Z1136,Z1136⟩,⟨(R u101 Z1998 101),Z5956,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u104 Z2895 104),Z6824,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R Z617 u108 108),Z4174,(R (R Z7492 u21 21) u85 85),(R Z617 u108 108)⟩,⟨Z1307,Z5073,Z1307,Z1307⟩,⟨(R u101 Z2310 101),(R (R (R Z6120 u21 21) u71 71) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3143 121),Z6937,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z739,Z4723,(R Z7656 u116 116),Z739⟩,⟨Z1503,Z5333,Z1503,Z1503⟩,⟨(R u44 Z2447 44),(R (R Z6429 u21 21) u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3283,(R Z7056 u71 71),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3566,(R (R (R Z7223 u21 21) u85 85) u116 116),(R u1 Z99 1)⟩,⟨(R u27 Z954 27),(R Z4836 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1656,Z5691,Z1656,Z1656⟩,⟨Z2790,Z6758,Z2790,Z2790⟩⟩,⟨⟨Z455,Z3875,(R Z7388 u116 116),Z455⟩,⟨Z1168,Z4948,Z1168,Z1168⟩,⟨(R u44 Z2130 44),Z5983,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2939 121),Z6871,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z675,Z4246,Z7533,Z675⟩,⟨(R u91 Z1379 91),Z5119,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2359,Z6178,Z2359,Z2359⟩,⟨Z3195,(R (R (R Z6967 u21 21) u85 85) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z780,(R Z4748 u8 8),Z7720,Z780⟩,⟨Z1528,Z5400,Z1528,Z1528⟩,⟨(R u121 Z2516 121),Z6500,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3304,(R Z7080 u71 71),Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z184,Z3620,Z7263,Z184⟩,⟨Z1011,(R Z4857 u8 8),Z1011,Z1011⟩,⟨(R (R Z1814 u97 97) u100 100),Z5751,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2827,Z6778,Z2827,Z2827⟩⟩,⟨⟨Z506,(R Z3990 u8 8),(R (R Z7417 u21 21) u85 85),Z506⟩,⟨Z1219,Z4988,Z1219,Z1219⟩,⟨(R Z2220 u108 108),Z6020,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2975 121),(R Z6889 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z691,Z4394,(R (R Z7579 u21 21) u85 85),Z691⟩,⟨(R u27 Z1396 27),Z5175,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2392,Z6274,Z2392,Z2392⟩,⟨Z3233,Z6990,Z3233,Z3233⟩⟩,⟨⟨Z806,(R Z4769 u8 8),Z7795,Z806⟩,⟨Z1545,Z5428,Z1545,Z1545⟩,⟨Z2600,Z6668,Z2600,Z2600⟩,⟨Z3352,(R (R (R Z7105 u21 21) u71 71) u85 85),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R Z7166 u71 71),(R u65 Z21 65)⟩,⟨(R Z878 u85 85),(R Z4795 u8 8),Z7852,(R Z878 u85 85)⟩,⟨(R u91 Z1586 91),Z5491,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u36 Z2661 36),Z6720,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R Z295 u102 102),Z3787,Z7311,(R Z295 u102 102)⟩,⟨Z1108,(R Z4900 u8 8),Z1108,Z1108⟩,⟨Z1958,Z5852,Z1958,Z1958⟩,⟨Z2863,(R (R Z6806 u21 21) u85 85),Z2863,Z2863⟩⟩,⟨⟨(R u44 Z580 44),Z4110,(R Z7475 u116 116),(R u44 Z580 44)⟩,⟨Z1248,Z5053,Z1248,Z1248⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z6086 u116 116),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R Z3101 u108 108),Z6921,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z717,Z4634,(R (R Z7625 u21 21) u85 85),Z717⟩,⟨Z1470,Z5264,Z1470,Z1470⟩,⟨Z2430,Z6354,Z2430,Z2430⟩,⟨Z3268,(R Z7038 u71 71),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,Z7191,(R u65 Z62 65)⟩,⟨Z924,(R Z4820 u8 8),Z924,Z924⟩,⟨Z1640,Z5594,Z1640,Z1640⟩,⟨Z2768,(R Z6743 u71 71),Z2768,Z2768⟩⟩,⟨⟨(R u104 Z397 104),Z3830,(R Z7349 u116 116),(R u104 Z397 104)⟩,⟨Z1140,Z4922,Z1140,Z1140⟩,⟨(R u104 (R (R Z2058 u100 100) u102 102) 104),Z5968,(R u104 (R (R Z2058 u100 100) u102 102) 104),(R u104 (R (R Z2058 u100 100) u102 102) 104)⟩,⟨(R u104 Z2905 104),Z6830,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z642,Z4190,(R (R Z7498 u21 21) u85 85),Z642⟩,⟨Z1330,Z5083,Z1330,Z1330⟩,⟨(R u101 Z2317 101),(R Z6134 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3155,Z6945,Z3155,Z3155⟩⟩,⟨⟨Z753,(R Z4733 u8 8),(R Z7674 u116 116),Z753⟩,⟨Z1507,Z5341,Z1507,Z1507⟩,⟨(R u104 Z2463 104),(R (R Z6438 u21 21) u85 85),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3292,(R Z7065 u71 71),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3574,Z7229,(R u65 Z117 65)⟩,⟨(R u91 Z971 91),(R Z4844 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 Z1758 98),Z5729,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R Z2800 u102 102),Z6762,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z482,Z3882,(R Z7393 u116 116),Z482⟩,⟨(R (R Z1198 u71 71) u85 85),Z4957,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u98 Z2160 98),Z5994,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2943 121),Z6875,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z679,Z4270,Z7554,Z679⟩,⟨(R u91 Z1383 91),Z5125,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2368,Z6190,Z2368,Z2368⟩,⟨Z3201,Z6971,Z3201,Z3201⟩⟩,⟨⟨Z787,(R Z4752 u8 8),(R Z7783 u116 116),Z787⟩,⟨Z1533,Z5404,Z1533,Z1533⟩,⟨(R u121 Z2529 121),Z6578,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3308,(R Z7084 u71 71),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3666,Z7281,(R Z191 u100 100)⟩,⟨Z1016,(R Z4876 u8 8),Z1016,Z1016⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5799,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2833,Z6782,Z2833,Z2833⟩⟩,⟨⟨Z512,(R Z4006 u8 8),(R (R Z7422 u21 21) u85 85),Z512⟩,⟨(R Z1227 u8 8),Z5009,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R u36 Z2225 36) 44),(R Z6030 u71 71),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 Z2979 121),(R Z6900 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z701,Z4442,(R (R Z7585 u21 21) u85 85),Z701⟩,⟨(R u27 Z1400 27),Z5187,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2404,(R (R Z6298 u21 21) u85 85),Z2404,Z2404⟩,⟨Z3240,Z7006,Z3240,Z3240⟩⟩,⟨⟨Z815,(R Z4773 u8 8),Z7835,Z815⟩,⟨Z1549,Z5436,Z1549,Z1549⟩,⟨Z2632,Z6682,Z2632,Z2632⟩,⟨Z3375,(R (R Z7114 u71 71) u116 116),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3384,(R Z7139 u71 71),(R u1 Z5 1)⟩,⟨Z820,(R Z4780 u8 8),Z7841,Z820⟩,⟨(R u27 Z1554 27),Z5456,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2645 u116 116),(R Z6700 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3743,(R Z7287 u116 116),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1029,(R Z4885 u8 8),Z1029,Z1029⟩,⟨(R u37 Z1881 37),Z5822,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2841,Z6790,Z2841,Z2841⟩⟩,⟨⟨(R u91 Z546 91),(R Z4042 u8 8),Z7435,(R u91 Z546 91)⟩,⟨Z1235,Z5029,Z1235,Z1235⟩,⟨(R u44 Z2230 44),Z6044,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6906,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z706,Z4522,(R (R (R Z7601 u21 21) u85 85) u116 116),Z706⟩,⟨(R u91 Z1422 91),Z5192,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2412,Z6314,Z2412,Z2412⟩,⟨Z3253,Z7026,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3449,Z7173,(R u65 Z28 65)⟩,⟨Z901,(R Z4800 u8 8),Z901,Z901⟩,⟨(R u91 Z1597 91),Z5507,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u36 Z2667 36),Z6728,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R Z322 u8 8),Z3814,(R (R Z7329 u21 21) u85 85),(R Z322 u8 8)⟩,⟨Z1113,Z4905,Z1113,Z1113⟩,⟨(R u37 Z1973 37),Z5865,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2872,(R (R (R Z6814 u21 21) u85 85) u116 116),Z2872,Z2872⟩⟩,⟨⟨Z605,Z4130,Z7481,Z605⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5062,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2278 37),(R Z6103 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3112 57),Z6929,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z723,Z4662,(R (R Z7630 u21 21) u85 85),Z723⟩,⟨(R Z1495 u85 85),Z5294,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2435,(R (R Z6402 u21 21) u85 85),Z2435,Z2435⟩,⟨Z3274,(R Z7048 u71 71),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3515,Z7199,(R u65 Z67 65)⟩,⟨Z932,(R Z4825 u8 8),Z932,Z932⟩,⟨Z1648,Z5625,Z1648,Z1648⟩,⟨(R Z2779 u38 38),Z6748,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,Z7367,(R u1 Z408 1)⟩,⟨(R Z1145 u85 85),Z4930,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2093 121),Z5973,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2932 121),Z6851,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z668,Z4210,Z7507,Z668⟩,⟨Z1354,Z5091,Z1354,Z1354⟩,⟨(R Z2350 u38 38),(R (R Z6156 u71 71) u116 116),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3178,Z6956,Z3178,Z3178⟩⟩,⟨⟨(R Z771 u71 71),(R Z4738 u8 8),Z7680,(R Z771 u71 71)⟩,⟨Z1513,Z5370,Z1513,Z1513⟩,⟨Z2471,Z6450,Z2471,Z2471⟩,⟨Z3297,(R Z7070 u71 71),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z141,Z3596,Z7242,Z141⟩,⟨(R u91 Z982 91),(R Z4850 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5737,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2806,Z6768,Z2806,Z2806⟩⟩,⟨⟨Z492,Z3888,(R (R Z7398 u21 21) u85 85),Z492⟩,⟨Z1205,Z4964,Z1205,Z1205⟩,⟨Z2170,Z6007,Z2170,Z2170⟩,⟨(R u57 Z2949 57),(R Z6880 u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z684,Z4326,(R (R Z7569 u21 21) u85 85),Z684⟩,⟨(R u91 Z1389 91),Z5145,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2379 u102 102),Z6234,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3206,Z6979,Z3206,Z3206⟩⟩,⟨⟨(R Z798 u8 8),(R Z4760 u8 8),Z7788,(R Z798 u8 8)⟩,⟨Z1538,Z5414,Z1538,Z1538⟩,⟨(R u98 Z2573 98),(R Z6588 u116 116),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3314,(R (R (R Z7095 u21 21) u71 71) u85 85),Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3390,(R Z7143 u71 71),(R u1 Z11 1)⟩,⟨Z824,(R Z4784 u8 8),(R Z7845 u116 116),Z824⟩,⟨(R u27 Z1564 27),Z5461,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2651,(R Z6713 u71 71),Z2651,Z2651⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3749,Z7292,(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1038 u116 116),(R Z4891 u8 8),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1895 101),Z5836,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2855,Z6795,Z2855,Z2855⟩⟩,⟨⟨(R u91 Z555 91),Z4062,Z7442,(R u91 Z555 91)⟩,⟨Z1241,Z5037,Z1241,Z1241⟩,⟨(R u44 (R u36 Z2234 36) 44),Z6058,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6913 u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z710,Z4546,(R (R Z7618 u21 21) u85 85),Z710⟩,⟨(R u91 Z1426 91),Z5204,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2416,(R Z6333 u116 116),Z2416,Z2416⟩,⟨Z3260,(R Z7031 u116 116),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z35,Z3470,Z7179,Z35⟩,⟨Z909,(R Z4810 u8 8),Z909,Z909⟩,⟨Z1620,Z5572,Z1620,Z1620⟩,⟨(R u101 Z2732 101),(R Z6732 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z390,Z3820,Z7337,Z390⟩,⟨Z1133,Z4910,Z1133,Z1133⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5871,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u104 Z2888 104),Z6818,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z614 u108 108),Z4154,Z7487,(R Z614 u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5069,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2296 37),(R Z6112 u71 71),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3137 121),(R (R Z6933 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z729,Z4714,Z7640,Z729⟩,⟨Z1500,Z5316,Z1500,Z1500⟩,⟨(R u44 Z2441 44),(R (R Z6416 u21 21) u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3279,(R Z7052 u71 71),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3551,(R (R Z7218 u21 21) u85 85),(R u98 (R u65 Z71 65) 98)⟩,⟨Z936,(R Z4833 u8 8),Z936,Z936⟩,⟨Z1653,Z5656,Z1653,Z1653⟩,⟨Z2784,Z6752,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z441 65),Z3868,Z7385,(R u65 Z441 65)⟩,⟨Z1157,Z4937,Z1157,Z1157⟩,⟨(R u121 Z2106 121),(R (R Z5980 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2936 121),Z6855,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z672,Z4230,Z7516,Z672⟩,⟨Z1358,Z5111,Z1358,Z1358⟩,⟨(R Z2355 u38 38),(R Z6164 u71 71),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3187,(R (R Z6962 u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨(R Z776 u71 71),(R Z4744 u8 8),(R Z7701 u116 116),(R Z776 u71 71)⟩,⟨Z1520,Z5390,Z1520,Z1520⟩,⟨(R u104 Z2481 104),(R Z6480 u116 116),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3301,(R Z7077 u71 71),Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z173,Z3615,Z7260,Z173⟩,⟨Z1003,(R Z4854 u8 8),Z1003,Z1003⟩,⟨Z1811,Z5748,Z1811,Z1811⟩,⟨Z2815,(R Z6775 u116 116),Z2815,Z2815⟩⟩,⟨⟨Z500,(R Z3978 u8 8),(R (R Z7411 u21 21) u85 85),Z500⟩,⟨Z1212,Z4985,Z1212,Z1212⟩,⟨Z2214,(R Z6014 u116 116),Z2214,Z2214⟩,⟨(R u57 Z2955 57),(R Z6885 u71 71),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z688,Z4362,(R (R Z7575 u21 21) u85 85),Z688⟩,⟨(R u91 Z1393 91),Z5169,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2383,Z6250,Z2383,Z2383⟩,⟨Z3210,Z6986,Z3210,Z3210⟩⟩,⟨⟨(R Z802 u8 8),(R Z4765 u8 8),(R Z7792 u116 116),(R Z802 u8 8)⟩,⟨Z1542,Z5424,Z1542,Z1542⟩,⟨(R u98 Z2587 98),(R Z6658 u116 116),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3339,(R (R (R Z7102 u21 21) u71 71) u85 85),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3417,(R Z7161 u71 71),(R u1 Z17 1)⟩,⟨Z829,(R Z4788 u8 8),(R Z7849 u116 116),Z829⟩,⟨(R u91 Z1580 91),Z5478,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u36 Z2657 36),Z6717,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z285,Z3756,(R Z7303 u116 116),Z285⟩,⟨Z1095,(R Z4897 u8 8),Z1095,Z1095⟩,⟨(R u101 Z1902 101),Z5849,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2859,Z6803,Z2859,Z2859⟩⟩,⟨⟨Z565,Z4090,Z7458,Z565⟩,⟨Z1245,Z5046,Z1245,Z1245⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6078,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨Z3074,Z6917,Z3074,Z3074⟩⟩,⟨⟨Z714,Z4614,(R (R Z7622 u21 21) u85 85),Z714⟩,⟨(R u91 Z1430 91),Z5224,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2424,Z6342,Z2424,Z2424⟩,⟨Z3265,Z7035,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,Z7186,(R u1 Z40 1)⟩,⟨Z916,(R Z4815 u8 8),Z916,Z916⟩,⟨Z1626,Z5581,Z1626,Z1626⟩,⟨(R Z2748 u85 85),(R Z6736 u71 71),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u104 Z394 104),Z3826,Z7341,(R u104 Z394 104)⟩,⟨Z1137,Z4917,Z1137,Z1137⟩,⟨(R u104 Z2045 104),(R Z5958 u71 71),(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R u104 Z2899 104),(R Z6825 u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z618,Z4178,(R (R Z7495 u21 21) u85 85),Z618⟩,⟨Z1321,Z5074,Z1321,Z1321⟩,⟨(R u101 Z2311 101),(R Z6124 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3144 121),Z6940,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z749,Z4726,Z7657,Z749⟩,⟨Z1504,Z5335,Z1504,Z1504⟩,⟨(R u44 Z2448 44),(R (R Z6431 u21 21) u85 85),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3285,(R Z7057 u71 71),Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3568,(R (R Z7224 u21 21) u85 85),(R u1 Z100 1)⟩,⟨(R u91 Z964 91),(R Z4837 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1657,Z5703,Z1657,Z1657⟩,⟨Z2792,Z6759,Z2792,Z2792⟩⟩,⟨⟨Z459,Z3879,Z7389,Z459⟩,⟨Z1181,Z4951,Z1181,Z1181⟩,⟨(R u98 Z2148 98),Z5984,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2940 121),Z6872,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z676,Z4250,Z7534,Z676⟩,⟨(R u91 Z1380 91),Z5122,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2362,(R (R Z6182 u21 21) u85 85),Z2362,Z2362⟩,⟨Z3198,(R (R Z6968 u21 21) u85 85),Z3198,Z3198⟩⟩,⟨⟨Z781,(R Z4749 u8 8),Z7721,Z781⟩,⟨Z1529,Z5401,Z1529,Z1529⟩,⟨(R u121 Z2519 121),Z6510,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3305,(R Z7081 u71 71),Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z188,Z3642,Z7264,Z188⟩,⟨Z1013,(R Z4858 u8 8),Z1013,Z1013⟩,⟨(R (R Z1815 u97 97) u100 100),Z5752,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2829,Z6779,Z2829,Z2829⟩⟩,⟨⟨Z507,(R Z3994 u8 8),(R (R (R Z7419 u21 21) u85 85) u116 116),Z507⟩,⟨(R Z1222 u8 8),Z4990,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2221 u108 108),Z6022,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2976 121),(R Z6890 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z698,Z4406,(R (R Z7582 u21 21) u85 85),Z698⟩,⟨(R u27 Z1397 27),Z5176,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2398,(R Z6278 u116 116),Z2398,Z2398⟩,⟨Z3234,Z7003,Z3234,Z3234⟩⟩,⟨⟨Z808,(R Z4770 u8 8),Z7796,Z808⟩,⟨Z1546,Z5431,Z1546,Z1546⟩,⟨Z2613,Z6670,Z2613,Z2613⟩,⟨Z3353,(R (R (R Z7106 u21 21) u71 71) u85 85),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,(R (R Z7167 u71 71) u116 116),(R u65 Z22 65)⟩,⟨Z883,(R Z4796 u8 8),Z883,Z883⟩,⟨(R u91 Z1590 91),Z5492,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u36 Z2663 36),Z6722,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R Z296 u102 102),Z3789,(R (R Z7320 u21 21) u85 85),(R Z296 u102 102)⟩,⟨Z1109,(R Z4901 u8 8),Z1109,Z1109⟩,⟨(R u37 Z1969 37),Z5853,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2864,(R (R Z6807 u21 21) u85 85),Z2864,Z2864⟩⟩,⟨⟨(R u44 Z583 44),Z4114,Z7476,(R u44 Z583 44)⟩,⟨Z1249,Z5055,Z1249,Z1249⟩,⟨(R u44 Z2242 44),(R Z6088 u116 116),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R (R Z3102 u108 108) u116 116),Z6923,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z718,Z4638,(R (R Z7626 u21 21) u85 85),Z718⟩,⟨Z1476,Z5287,Z1476,Z1476⟩,⟨Z2431,Z6368,Z2431,Z2431⟩,⟨Z3269,(R (R (R Z7040 u21 21) u71 71) u85 85),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,Z7193,(R u65 Z63 65)⟩,⟨Z925,(R Z4821 u8 8),Z925,Z925⟩,⟨Z1641,Z5596,Z1641,Z1641⟩,⟨(R Z2774 u38 38),(R (R Z6744 u71 71) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u104 Z398 104),Z3854,Z7351,(R u104 Z398 104)⟩,⟨Z1141,Z4924,Z1141,Z1141⟩,⟨(R u104 (R (R Z2059 u100 100) u102 102) 104),Z5969,(R u104 (R (R Z2059 u100 100) u102 102) 104),(R u104 (R (R Z2059 u100 100) u102 102) 104)⟩,⟨(R Z2907 u116 116),Z6833,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z643,Z4194,(R (R Z7499 u21 21) u85 85),Z643⟩,⟨Z1331,Z5084,Z1331,Z1331⟩,⟨(R u101 Z2320 101),(R Z6136 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3158,(R (R Z6946 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z754,(R Z4734 u8 8),Z7675,Z754⟩,⟨Z1508,Z5350,Z1508,Z1508⟩,⟨Z2464,(R (R Z6440 u21 21) u85 85),Z2464,Z2464⟩,⟨Z3293,(R Z7066 u71 71),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,Z7232,(R u65 Z118 65)⟩,⟨(R u91 Z973 91),(R Z4845 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z5731,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R Z2802 u102 102),Z6763,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z484,Z3883,(R Z7394 u116 116),Z484⟩,⟨(R Z1199 u71 71),Z4959,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u98 Z2161 98),Z5995,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2944 121),Z6876,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z680,Z4286,Z7555,Z680⟩,⟨(R u91 Z1384 91),Z5127,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2371,Z6210,Z2371,Z2371⟩,⟨Z3202,Z6973,Z3202,Z3202⟩⟩,⟨⟨Z789,(R Z4753 u8 8),Z7784,Z789⟩,⟨Z1534,Z5405,Z1534,Z1534⟩,⟨(R u121 Z2532 121),Z6580,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3309,(R Z7086 u71 71),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3668,Z7282,(R Z192 u100 100)⟩,⟨Z1018,(R Z4878 u8 8),Z1018,Z1018⟩,⟨(R u36 Z1828 36),Z5811,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2834,Z6784,Z2834,Z2834⟩⟩,⟨⟨(R u27 Z518 27),(R Z4014 u8 8),Z7425,(R u27 Z518 27)⟩,⟨Z1228,Z5021,Z1228,Z1228⟩,⟨(R u44 Z2226 44),Z6034,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2980 121),Z6901,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z702,Z4470,(R (R Z7586 u21 21) u85 85),Z702⟩,⟨(R u27 Z1401 27),Z5188,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2406,(R (R Z6300 u21 21) u85 85),Z2406,Z2406⟩,⟨Z3241,Z7007,Z3241,Z3241⟩⟩,⟨⟨Z816,(R Z4775 u8 8),(R Z7837 u116 116),Z816⟩,⟨Z1550,Z5441,Z1550,Z1550⟩,⟨Z2639,Z6686,Z2639,Z2639⟩,⟨Z3376,(R Z7115 u71 71),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3385,(R Z7140 u71 71),(R u1 Z7 1)⟩,⟨Z821,(R Z4781 u8 8),Z7842,Z821⟩,⟨(R u27 Z1558 27),Z5457,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2646,Z6702,Z2646,Z2646⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3745,(R Z7288 u116 116),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1032,(R Z4886 u8 8),Z1032,Z1032⟩,⟨(R u37 Z1883 37),Z5828,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2843,Z6791,Z2843,Z2843⟩⟩,⟨⟨(R u91 Z548 91),(R Z4046 u8 8),Z7438,(R u91 Z548 91)⟩,⟨Z1238,Z5032,Z1238,Z1238⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z6050 u21 21) u85 85),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6908,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z707,Z4526,(R (R Z7602 u21 21) u85 85),Z707⟩,⟨(R u91 Z1423 91),Z5194,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2413,Z6326,Z2413,Z2413⟩,⟨Z3257,(R Z7027 u116 116),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,(R (R Z7175 u21 21) u85 85),(R u65 Z29 65)⟩,⟨Z904,(R Z4802 u8 8),Z904,Z904⟩,⟨(R u91 Z1598 91),Z5508,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2700,Z6729,Z2700,Z2700⟩⟩,⟨⟨(R Z323 u8 8),Z3816,(R (R Z7330 u21 21) u85 85),(R Z323 u8 8)⟩,⟨Z1114,Z4906,Z1114,Z1114⟩,⟨(R u37 Z1974 37),Z5866,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2874,(R (R Z6815 u21 21) u85 85),Z2874,Z2874⟩⟩,⟨⟨Z608,Z4134,(R Z7483 u116 116),Z608⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5065,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2284 37),(R Z6104 u71 71),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3118 57),Z6930,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z724,Z4666,(R (R Z7631 u21 21) u85 85),Z724⟩,⟨Z1496,Z5295,Z1496,Z1496⟩,⟨(R u44 Z2436 44),(R (R Z6404 u21 21) u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3275,(R (R Z7049 u71 71) u116 116),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3545,Z7200,(R u98 (R u65 Z68 65) 98)⟩,⟨Z933,(R Z4826 u8 8),Z933,Z933⟩,⟨Z1649,Z5636,Z1649,Z1649⟩,⟨Z2780,Z6749,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z411 1),Z3862,Z7368,(R u1 Z411 1)⟩,⟨(R Z1146 u85 85),Z4933,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2096 121),Z5974,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2933 121),(R Z6852 u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z669,Z4218,Z7509,Z669⟩,⟨Z1355,Z5095,Z1355,Z1355⟩,⟨(R Z2351 u38 38),(R Z6158 u71 71),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3180,Z6957,Z3180,Z3180⟩⟩,⟨⟨(R Z772 u71 71),(R Z4739 u8 8),(R Z7682 u116 116),(R Z772 u71 71)⟩,⟨Z1515,Z5371,Z1515,Z1515⟩,⟨(R u104 Z2475 104),Z6460,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3298,(R Z7071 u71 71),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3603,(R Z7244 u116 116),(R u36 Z161 36)⟩,⟨Z989,(R Z4851 u8 8),Z989,Z989⟩,⟨Z1765,Z5744,Z1765,Z1765⟩,⟨Z2808,Z6770,Z2808,Z2808⟩⟩,⟨⟨Z496,Z3891,Z7400,Z496⟩,⟨Z1206,Z4965,Z1206,Z1206⟩,⟨(R u44 Z2175 44),Z6009,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2950 57),Z6881,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z685,Z4342,(R (R Z7572 u21 21) u85 85),Z685⟩,⟨(R u91 Z1390 91),Z5146,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2380 u102 102),(R (R Z6242 u21 21) u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3207,Z6980,Z3207,Z3207⟩⟩,⟨⟨(R Z799 u8 8),(R Z4761 u8 8),Z7789,(R Z799 u8 8)⟩,⟨Z1539,Z5415,Z1539,Z1539⟩,⟨(R u98 Z2577 98),Z6590,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3315,(R (R (R Z7096 u21 21) u71 71) u85 85),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R Z7144 u71 71),(R u1 Z12 1)⟩,⟨Z826,(R Z4785 u8 8),Z7846,Z826⟩,⟨(R u27 Z1566 27),Z5462,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u36 Z2653 36),Z6714,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3750,(R (R Z7294 u21 21) u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1039 u116 116),(R Z4892 u8 8),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1896 101),Z5837,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2856,Z6797,Z2856,Z2856⟩⟩,⟨⟨(R u91 Z557 91),Z4066,Z7455,(R u91 Z557 91)⟩,⟨Z1242,Z5038,Z1242,Z1242⟩,⟨(R u44 Z2235 44),Z6060,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6914,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z711,Z4550,(R (R (R Z7619 u21 21) u85 85) u116 116),Z711⟩,⟨(R u91 Z1427 91),Z5208,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2418,(R Z6334 u116 116),Z2418,Z2418⟩,⟨Z3262,(R Z7032 u116 116),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3472,Z7182,(R u1 Z36 1)⟩,⟨Z911,(R Z4811 u8 8),Z911,Z911⟩,⟨Z1621,Z5574,Z1621,Z1621⟩,⟨(R u101 Z2734 101),(R Z6733 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z391,Z3822,Z7338,Z391⟩,⟨Z1134,Z4912,Z1134,Z1134⟩,⟨(R u101 Z1995 101),Z5872,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2889,Z6820,Z2889,Z2889⟩⟩,⟨⟨(R Z615 u108 108),Z4158,(R (R Z7489 u21 21) u85 85),(R Z615 u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5070,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2304 101),(R Z6114 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3138 121),Z6934,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z732,Z4718,Z7654,Z732⟩,⟨Z1501,Z5327,Z1501,Z1501⟩,⟨(R u44 Z2442 44),(R (R Z6426 u21 21) u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3280,(R Z7054 u71 71),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z88,Z3563,(R (R Z7221 u21 21) u85 85),Z88⟩,⟨(R u27 Z941 27),(R Z4834 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1654,Z5659,Z1654,Z1654⟩,⟨Z2786,Z6753,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z443 65),Z3873,Z7386,(R u65 Z443 65)⟩,⟨Z1158,Z4939,Z1158,Z1158⟩,⟨(R Z2112 u97 97),Z5981,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2937 121),Z6869,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z673,Z4238,Z7519,Z673⟩,⟨(R u27 Z1377 27),Z5115,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2356,(R Z6166 u71 71),Z2356,Z2356⟩,⟨Z3193,(R (R Z6965 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z777,(R Z4746 u8 8),Z7703,Z777⟩,⟨Z1524,Z5397,Z1524,Z1524⟩,⟨(R Z2484 u108 108),Z6484,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3302,(R (R Z7078 u71 71) u116 116),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z175,Z3616,(R Z7261 u116 116),Z175⟩,⟨Z1005,(R Z4855 u8 8),Z1005,Z1005⟩,⟨(R (R Z1812 u97 97) u100 100),Z5749,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2817,Z6776,Z2817,Z2817⟩⟩,⟨⟨Z501,(R Z3982 u8 8),(R (R Z7412 u21 21) u85 85),Z501⟩,⟨Z1214,Z4986,Z1214,Z1214⟩,⟨(R Z2217 u108 108),(R Z6016 u116 116),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2973 121),(R Z6886 u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z689,Z4374,(R (R Z7576 u21 21) u85 85),Z689⟩,⟨Z1394,Z5171,Z1394,Z1394⟩,⟨Z2388,Z6270,Z2388,Z2388⟩,⟨Z3211,(R Z6988 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z803 u8 8),(R Z4766 u8 8),(R Z7793 u116 116),(R Z803 u8 8)⟩,⟨Z1543,Z5426,Z1543,Z1543⟩,⟨(R Z2589 u116 116),Z6662,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3341,(R (R (R (R Z7103 u21 21) u71 71) u85 85) u116 116),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,(R (R Z7163 u71 71) u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z859 65),(R Z4793 u8 8),(R Z7850 u116 116),(R u65 Z859 65)⟩,⟨(R u91 Z1584 91),Z5481,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2658,(R (R Z6718 u21 21) u85 85),Z2658,Z2658⟩⟩,⟨⟨Z287,Z3757,(R (R Z7307 u21 21) u85 85),Z287⟩,⟨Z1106,(R Z4898 u8 8),Z1106,Z1106⟩,⟨(R u101 Z1903 101),Z5850,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2860,Z6804,Z2860,Z2860⟩⟩,⟨⟨Z576,Z4094,Z7459,Z576⟩,⟨Z1246,Z5051,Z1246,Z1246⟩,⟨(R u44 Z2239 44),Z6080,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z6919 u21 21) u85 85),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z715,Z4622,(R (R (R Z7623 u21 21) u85 85) u116 116),Z715⟩,⟨Z1447,Z5231,Z1447,Z1447⟩,⟨Z2427,Z6346,Z2427,Z2427⟩,⟨Z3266,Z7036,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,Z7187,(R u1 Z41 1)⟩,⟨Z920,(R Z4818 u8 8),Z920,Z920⟩,⟨Z1628,Z5587,Z1628,Z1628⟩,⟨Z2753,(R Z6737 u71 71),Z2753,Z2753⟩⟩,⟨⟨(R u104 Z395 104),Z3828,Z7344,(R u104 Z395 104)⟩,⟨Z1138,Z4918,Z1138,Z1138⟩,⟨(R u104 Z2046 104),Z5962,(R u104 Z2046 104),(R u104 Z2046 104)⟩,⟨Z2900,Z6826,Z2900,Z2900⟩⟩,⟨⟨Z639,Z4182,(R (R Z7496 u21 21) u85 85),Z639⟩,⟨Z1324,Z5077,Z1324,Z1324⟩,⟨(R u101 Z2313 101),(R Z6126 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3149 121),Z6941,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z750,Z4727,Z7658,Z750⟩,⟨Z1505,Z5337,Z1505,Z1505⟩,⟨Z2451,(R (R (R Z6434 u21 21) u85 85) u116 116),Z2451,Z2451⟩,⟨Z3290,(R Z7059 u71 71),Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3570,(R (R Z7225 u21 21) u85 85),(R u1 Z101 1)⟩,⟨(R u91 Z967 91),(R Z4838 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1658,Z5725,Z1658,Z1658⟩,⟨Z2794,(R Z6760 u116 116),Z2794,Z2794⟩⟩,⟨⟨Z480,Z3880,Z7390,Z480⟩,⟨(R (R Z1195 u71 71) u85 85),Z4952,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z2150,Z5986,Z2150,Z2150⟩,⟨(R u121 Z2941 121),Z6873,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z677,Z4254,Z7537,Z677⟩,⟨(R u91 Z1381 91),Z5123,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2365,(R (R Z6184 u21 21) u85 85),Z2365,Z2365⟩,⟨Z3199,(R (R Z6969 u21 21) u85 85),Z3199,Z3199⟩⟩,⟨⟨Z783,(R Z4750 u8 8),(R Z7728 u116 116),Z783⟩,⟨Z1530,Z5402,Z1530,Z1530⟩,⟨(R u121 Z2523 121),Z6512,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3306,(R (R (R Z7082 u21 21) u71 71) u85 85),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3661,(R Z7279 u116 116),(R Z189 u100 100)⟩,⟨Z1014,(R Z4869 u8 8),Z1014,Z1014⟩,⟨(R Z1817 u97 97),Z5789,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2830,(R (R Z6780 u21 21) u85 85),Z2830,Z2830⟩⟩,⟨⟨Z509,(R Z3998 u8 8),(R (R Z7420 u21 21) u85 85),Z509⟩,⟨(R Z1224 u8 8),Z5005,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2222,Z6024,Z2222,Z2222⟩,⟨(R u121 Z2977 121),(R Z6892 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z699,Z4410,(R (R Z7583 u21 21) u85 85),Z699⟩,⟨(R u27 Z1398 27),Z5177,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2401,Z6282,Z2401,Z2401⟩,⟨Z3237,Z7004,Z3237,Z3237⟩⟩,⟨⟨Z809,(R Z4771 u8 8),(R Z7833 u116 116),Z809⟩,⟨Z1547,Z5432,Z1547,Z1547⟩,⟨Z2616,Z6672,Z2616,Z2616⟩,⟨Z3372,(R Z7109 u71 71),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3445,(R (R Z7168 u71 71) u116 116),(R u65 Z24 65)⟩,⟨Z894,(R Z4797 u8 8),Z894,Z894⟩,⟨(R u91 Z1591 91),Z5502,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u36 Z2664 36),Z6725,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z297 u102 102),Z3810,(R (R Z7321 u21 21) u85 85),(R Z297 u102 102)⟩,⟨Z1110,(R Z4902 u8 8),Z1110,Z1110⟩,⟨(R u37 Z1970 37),Z5854,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2866,(R (R Z6809 u21 21) u85 85),Z2866,Z2866⟩⟩,⟨⟨Z593,Z4118,Z7477,Z593⟩,⟨Z1251,Z5057,Z1251,Z1251⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6094,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R (R Z3103 u108 108) u116 116),Z6926,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z719,Z4642,(R (R (R Z7627 u21 21) u85 85) u116 116),Z719⟩,⟨Z1477,Z5288,Z1477,Z1477⟩,⟨Z2432,Z6377,Z2432,Z2432⟩,⟨Z3270,(R Z7041 u71 71),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3508,Z7196,(R u65 Z64 65)⟩,⟨Z927,(R Z4822 u8 8),Z927,Z927⟩,⟨Z1643,Z5601,Z1643,Z1643⟩,⟨(R Z2776 u38 38),(R Z6745 u71 71),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u104 Z399 104),Z3858,Z7364,(R u104 Z399 104)⟩,⟨(R Z1142 u85 85),Z4925,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u104 (R (R Z2060 u100 100) u102 102) 104),Z5970,(R u104 (R (R Z2060 u100 100) u102 102) 104),(R u104 (R (R Z2060 u100 100) u102 102) 104)⟩,⟨(R u57 Z2915 57),(R Z6835 u116 116),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z647,Z4198,Z7501,Z647⟩,⟨Z1344,Z5085,Z1344,Z1344⟩,⟨(R u101 Z2322 101),(R Z6146 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3172,Z6947,Z3172,Z3172⟩⟩,⟨⟨Z760,(R Z4735 u8 8),Z7676,Z760⟩,⟨Z1509,Z5352,Z1509,Z1509⟩,⟨Z2465,(R (R Z6442 u21 21) u85 85),Z2465,Z2465⟩,⟨Z3294,(R Z7067 u71 71),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3577,Z7233,(R u65 Z129 65)⟩,⟨(R u91 Z977 91),(R Z4846 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z5734,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R Z2803 u102 102),Z6765,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z485,Z3884,Z7395,Z485⟩,⟨(R (R Z1200 u71 71) u85 85),Z4960,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2162,Z5996,Z2162,Z2162⟩,⟨(R u121 Z2945 121),Z6877,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z681,Z4298,Z7559,Z681⟩,⟨(R u91 Z1385 91),Z5136,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2374,Z6214,Z2374,Z2374⟩,⟨Z3203,Z6976,Z3203,Z3203⟩⟩,⟨⟨Z790,(R Z4754 u8 8),Z7785,Z790⟩,⟨Z1535,Z5408,Z1535,Z1535⟩,⟨(R Z2537 u97 97),Z6582,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3310,(R Z7090 u71 71),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3670,(R Z7283 u116 116),(R Z193 u100 100)⟩,⟨Z1021,(R Z4879 u8 8),Z1021,Z1021⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5818,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2836,Z6787,Z2836,Z2836⟩⟩,⟨⟨(R u27 Z524 27),(R Z4018 u8 8),Z7428,(R u27 Z524 27)⟩,⟨Z1229,Z5022,Z1229,Z1229⟩,⟨(R u44 Z2227 44),Z6038,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2981 121),Z6902,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z703,Z4486,(R (R Z7587 u21 21) u85 85),Z703⟩,⟨(R u27 Z1403 27),Z5189,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2407,Z6302,Z2407,Z2407⟩,⟨Z3245,Z7008,Z3245,Z3245⟩⟩,⟨⟨Z817,(R Z4776 u8 8),(R Z7838 u116 116),Z817⟩,⟨Z1551,Z5443,Z1551,Z1551⟩,⟨(R Z2641 u116 116),(R Z6690 u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3378,(R Z7116 u71 71),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3386,(R (R Z7141 u71 71) u116 116),(R u1 Z9 1)⟩,⟨Z822,(R Z4782 u8 8),(R Z7843 u116 116),Z822⟩,⟨(R u27 Z1559 27),Z5459,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2648,Z6704,Z2648,Z2648⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3746,(R Z7289 u116 116),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1036,(R Z4887 u8 8),Z1036,Z1036⟩,⟨(R u37 Z1885 37),Z5832,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2853,(R (R Z6793 u21 21) u85 85),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z550 91),Z4050,(R Z7440 u116 116),(R u91 Z550 91)⟩,⟨Z1239,Z5033,Z1239,Z1239⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z6052 u21 21) u85 85),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6911,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z708,Z4538,(R (R Z7603 u21 21) u85 85),Z708⟩,⟨(R u91 Z1424 91),Z5197,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2414,Z6328,Z2414,Z2414⟩,⟨Z3258,Z7028,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,Z7176,(R u65 Z31 65)⟩,⟨Z906,(R Z4805 u8 8),Z906,Z906⟩,⟨Z1606,Z5559,Z1606,Z1606⟩,⟨(R u37 Z2703 37),Z6730,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z324 u8 8),Z3817,(R (R Z7331 u21 21) u85 85),(R Z324 u8 8)⟩,⟨Z1115,Z4907,Z1115,Z1115⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5869,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2877,(R (R Z6816 u21 21) u85 85),Z2877,Z2877⟩⟩,⟨⟨Z612,Z4142,(R Z7484 u116 116),Z612⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5066,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2285 37),(R Z6106 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3132 121),Z6931,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z726,Z4670,(R (R Z7632 u21 21) u85 85),Z726⟩,⟨(R Z1498 u85 85),Z5307,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2438,(R (R Z6406 u21 21) u85 85),Z2438,Z2438⟩,⟨Z3276,(R Z7050 u71 71),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3546,(R (R Z7202 u21 21) u85 85),(R u65 Z69 65)⟩,⟨Z934,(R Z4827 u8 8),Z934,Z934⟩,⟨Z1650,Z5647,Z1650,Z1650⟩,⟨Z2781,Z6750,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),Z3864,Z7369,(R u65 Z434 65)⟩,⟨Z1147,Z4934,Z1147,Z1147⟩,⟨(R u121 Z2100 121),Z5975,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2934 121),Z6853,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z670,Z4222,Z7510,Z670⟩,⟨Z1356,Z5104,Z1356,Z1356⟩,⟨(R Z2353 u38 38),(R Z6160 u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3181,(R (R Z6959 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R Z774 u71 71),(R Z4740 u8 8),(R Z7683 u116 116),(R Z774 u71 71)⟩,⟨Z1516,Z5372,Z1516,Z1516⟩,⟨(R u104 Z2476 104),Z6472,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3299,(R Z7073 u71 71),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3613,Z7246,(R Z162 u8 8)⟩,⟨Z1001,(R Z4852 u8 8),Z1001,Z1001⟩,⟨(R u36 Z1773 36),Z5745,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2811,Z6773,Z2811,Z2811⟩⟩,⟨⟨Z497,(R Z3974 u8 8),Z7402,Z497⟩,⟨Z1208,Z4968,Z1208,Z1208⟩,⟨Z2207,Z6010,Z2207,Z2207⟩,⟨(R u57 Z2951 57),Z6882,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z686,Z4354,(R (R Z7573 u21 21) u85 85),Z686⟩,⟨(R u91 Z1391 91),Z5165,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2381 u102 102),Z6246,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3208,Z6981,Z3208,Z3208⟩⟩,⟨⟨Z800,(R Z4763 u8 8),Z7790,Z800⟩,⟨Z1540,Z5417,Z1540,Z1540⟩,⟨(R u98 Z2584 98),Z6596,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3316,(R (R (R Z7098 u21 21) u71 71) u85 85),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3413,(R Z7158 u71 71),(R u1 Z15 1)⟩,⟨Z827,(R Z4786 u8 8),Z7847,Z827⟩,⟨(R u27 Z1571 27),Z5463,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2654,Z6715,Z2654,Z2654⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3752,Z7296,(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1040 u116 116),(R Z4893 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1897 101),Z5844,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2857,Z6800,Z2857,Z2857⟩⟩,⟨⟨(R u91 Z558 91),Z4074,Z7456,(R u91 Z558 91)⟩,⟨Z1243,Z5039,Z1243,Z1243⟩,⟨(R u44 Z2236 44),Z6066,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u44 Z3064 44),Z6915,(R u44 Z3064 44),(R u44 Z3064 44)⟩⟩,⟨⟨Z712,Z4594,(R (R Z7620 u21 21) u85 85),Z712⟩,⟨(R u91 Z1428 91),Z5214,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2420,(R Z6335 u116 116),Z2420,Z2420⟩,⟨Z3263,(R Z7033 u116 116),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3473,Z7183,(R u1 Z37 1)⟩,⟨Z913,(R Z4813 u8 8),Z913,Z913⟩,⟨Z1622,Z5577,Z1622,Z1622⟩,⟨(R u101 Z2738 101),(R Z6734 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u104 Z392 104),Z3823,(R Z7339 u116 116),(R u104 Z392 104)⟩,⟨Z1135,Z4913,Z1135,Z1135⟩,⟨(R u101 Z1996 101),Z5954,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u104 Z2893 104),Z6823,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R Z616 u108 108),Z4162,(R (R Z7490 u21 21) u85 85),(R Z616 u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5072,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2307 101),(R (R (R Z6118 u21 21) u71 71) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3142 121),Z6935,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z733,Z4722,Z7655,Z733⟩,⟨Z1502,Z5328,Z1502,Z1502⟩,⟨Z2445,(R (R Z6428 u21 21) u85 85),Z2445,Z2445⟩,⟨Z3282,(R (R (R Z7055 u21 21) u71 71) u85 85),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,(R (R Z7222 u21 21) u85 85),(R u1 Z89 1)⟩,⟨(R u27 Z945 27),(R Z4835 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1655,Z5661,Z1655,Z1655⟩,⟨Z2788,Z6755,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z450 65),Z3874,Z7387,(R u65 Z450 65)⟩,⟨Z1167,Z4945,Z1167,Z1167⟩,⟨Z2117,Z5982,Z2117,Z2117⟩,⟨(R u121 Z2938 121),(R Z6870 u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z674,Z4242,Z7520,Z674⟩,⟨(R u91 Z1378 91),Z5116,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2358,Z6170,Z2358,Z2358⟩,⟨Z3194,(R (R Z6966 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z778,(R Z4747 u8 8),(R Z7719 u116 116),Z778⟩,⟨Z1527,Z5399,Z1527,Z1527⟩,⟨(R u57 Z2490 57),Z6488,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3303,(R Z7079 u71 71),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z181,Z3619,Z7262,Z181⟩,⟨Z1008,(R Z4856 u8 8),Z1008,Z1008⟩,⟨(R (R Z1813 u97 97) u100 100),Z5750,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2824,Z6777,Z2824,Z2824⟩⟩,⟨⟨Z504,(R Z3986 u8 8),(R (R Z7414 u21 21) u85 85),Z504⟩,⟨Z1216,Z4987,Z1216,Z1216⟩,⟨(R Z2219 u108 108),Z6018,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2974 121),(R (R (R Z6888 u21 21) u71 71) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z690,Z4386,(R (R Z7577 u21 21) u85 85),Z690⟩,⟨(R u27 Z1395 27),Z5174,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2389,Z6272,Z2389,Z2389⟩,⟨Z3219,Z6989,Z3219,Z3219⟩⟩,⟨⟨Z805,(R Z4767 u8 8),Z7794,Z805⟩,⟨Z1544,Z5427,Z1544,Z1544⟩,⟨Z2594,Z6666,Z2594,Z2594⟩,⟨Z3351,(R (R (R Z7104 u21 21) u71 71) u85 85),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,(R Z7165 u71 71),(R u65 Z20 65)⟩,⟨(R u65 Z866 65),(R Z4794 u8 8),(R Z7851 u116 116),(R u65 Z866 65)⟩,⟨(R u91 Z1585 91),Z5486,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u36 Z2659 36),Z6719,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨Z294,Z3763,Z7308,Z294⟩,⟨Z1107,(R Z4899 u8 8),Z1107,Z1107⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z5851,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2861,Z6805,Z2861,Z2861⟩⟩,⟨⟨(R u44 Z578 44),Z4106,Z7460,(R u44 Z578 44)⟩,⟨Z1247,Z5052,Z1247,Z1247⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6082,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R Z3100 u116 116),Z6920,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z716,Z4630,(R (R Z7624 u21 21) u85 85),Z716⟩,⟨(R Z1469 u21 21),Z5261,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2429,(R (R Z6350 u21 21) u85 85),Z2429,Z2429⟩,⟨Z3267,(R Z7037 u71 71),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,Z7190,(R u1 Z43 1)⟩,⟨Z922,(R Z4819 u8 8),Z922,Z922⟩,⟨Z1629,Z5591,Z1629,Z1629⟩,⟨Z2764,(R Z6739 u71 71),Z2764,Z2764⟩⟩,⟨⟨Z396,Z3829,Z7347,Z396⟩,⟨Z1139,Z4921,Z1139,Z1139⟩,⟨(R u104 Z2057 104),Z5964,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u104 Z2901 104),Z6827,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z640,Z4186,(R (R (R Z7497 u21 21) u85 85) u116 116),Z640⟩,⟨Z1329,Z5081,Z1329,Z1329⟩,⟨(R u101 Z2316 101),(R Z6128 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3150 121),(R Z6942 u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z751,Z4730,Z7673,Z751⟩,⟨Z1506,Z5340,Z1506,Z1506⟩,⟨(R u44 Z2454 44),(R (R (R Z6436 u21 21) u85 85) u116 116),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3291,(R (R Z7064 u71 71) u116 116),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R (R Z7226 u21 21) u85 85),(R u65 Z116 65)⟩,⟨(R u91 Z970 91),(R Z4843 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5728,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2797,Z6761,Z2797,Z2797⟩⟩,⟨⟨Z481,Z3881,(R Z7392 u116 116),Z481⟩,⟨(R (R Z1197 u71 71) u85 85),Z4955,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u98 Z2152 98),Z5993,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2942 121),(R Z6874 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z678,Z4258,Z7538,Z678⟩,⟨(R u91 Z1382 91),Z5124,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2367,Z6188,Z2367,Z2367⟩,⟨Z3200,(R (R Z6970 u21 21) u85 85),Z3200,Z3200⟩⟩,⟨⟨Z784,(R Z4751 u8 8),Z7782,Z784⟩,⟨Z1531,Z5403,Z1531,Z1531⟩,⟨(R u121 Z2525 121),(R Z6518 u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3307,(R Z7083 u71 71),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3663,Z7280,(R Z190 u100 100)⟩,⟨Z1015,(R Z4872 u8 8),Z1015,Z1015⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5793,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2831,Z6781,Z2831,Z2831⟩⟩,⟨⟨Z510,(R Z4002 u8 8),(R (R Z7421 u21 21) u85 85),Z510⟩,⟨(R Z1225 u8 8),Z5008,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2224 44),Z6026,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2978 121),(R (R Z6897 u71 71) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z700,Z4414,(R (R (R Z7584 u21 21) u85 85) u116 116),Z700⟩,⟨(R u27 Z1399 27),Z5184,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2403,Z6286,Z2403,Z2403⟩,⟨Z3239,(R Z7005 u116 116),Z3239,Z3239⟩⟩,⟨⟨Z814,(R Z4772 u8 8),Z7834,Z814⟩,⟨Z1548,Z5435,Z1548,Z1548⟩,⟨Z2618,(R Z6674 u116 116),Z2618,Z2618⟩,⟨Z3373,(R Z7113 u71 71),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3446,(R (R Z7169 u71 71) u116 116),(R u65 Z25 65)⟩,⟨Z896,(R Z4798 u8 8),Z896,Z896⟩,⟨(R u91 Z1592 91),Z5503,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2665,Z6726,Z2665,Z2665⟩⟩,⟨⟨(R Z298 u102 102),Z3811,(R (R Z7327 u21 21) u85 85),(R Z298 u102 102)⟩,⟨Z1111,(R Z4903 u8 8),Z1111,Z1111⟩,⟨(R u37 Z1971 37),Z5857,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2868,(R (R Z6812 u21 21) u85 85),Z2868,Z2868⟩⟩,⟨⟨Z596,Z4122,(R Z7479 u116 116),Z596⟩,⟨Z1252,Z5059,Z1252,Z1252⟩,⟨(R u44 Z2246 44),Z6096,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3105,Z6927,Z3105,Z3105⟩⟩,⟨⟨Z720,Z4654,(R (R (R Z7628 u21 21) u85 85) u116 116),Z720⟩,⟨Z1483,Z5289,Z1483,Z1483⟩,⟨Z2433,Z6378,Z2433,Z2433⟩,⟨Z3271,(R Z7042 u71 71),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3509,Z7197,(R u98 (R u65 Z65 65) 98)⟩,⟨Z930,(R Z4823 u8 8),Z930,Z930⟩,⟨Z1646,Z5604,Z1646,Z1646⟩,⟨(R Z2777 u38 38),(R Z6746 u71 71),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z400 u71 71),Z3859,Z7365,(R Z400 u71 71)⟩,⟨(R Z1143 u85 85),Z4926,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u104 (R Z2061 u102 102) 104),Z5971,(R u104 (R Z2061 u102 102) 104),(R u104 (R Z2061 u102 102) 104)⟩,⟨(R u121 Z2930 121),Z6837,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z665,Z4202,Z7503,Z665⟩,⟨Z1345,Z5086,Z1345,Z1345⟩,⟨Z2325,(R Z6150 u71 71),Z2325,Z2325⟩,⟨Z3173,Z6948,Z3173,Z3173⟩⟩,⟨⟨Z763,(R Z4736 u8 8),(R Z7678 u116 116),Z763⟩,⟨Z1510,Z5361,Z1510,Z1510⟩,⟨(R u104 Z2469 104),(R (R Z6444 u21 21) u85 85),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3295,(R Z7068 u71 71),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R Z7234 u116 116),(R u65 Z130 65)⟩,⟨(R u91 Z979 91),(R Z4847 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z5735,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R Z2804 u102 102),(R (R Z6766 u21 21) u85 85),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z486,Z3885,Z7396,Z486⟩,⟨Z1201,Z4962,Z1201,Z1201⟩,⟨(R u98 Z2163 98),Z6005,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2946,(R Z6878 u116 116),Z2946,Z2946⟩⟩,⟨⟨Z682,Z4314,Z7566,Z682⟩,⟨(R u91 Z1387 91),Z5141,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2376 u102 102),(R Z6218 u116 116),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3204,Z6977,Z3204,Z3204⟩⟩,⟨⟨Z793,(R Z4757 u8 8),Z7786,Z793⟩,⟨Z1536,Z5409,Z1536,Z1536⟩,⟨Z2541,Z6584,Z2541,Z2541⟩,⟨Z3312,(R Z7093 u71 71),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3727,Z7284,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1026,(R Z4880 u8 8),Z1026,Z1026⟩,⟨(R u37 Z1879 37),Z5819,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2837,Z6788,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z541 91),(R Z4022 u8 8),Z7429,(R u91 Z541 91)⟩,⟨Z1230,Z5025,Z1230,Z1230⟩,⟨(R u44 (R u36 Z2228 36) 44),Z6040,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u121 Z2982 121),(R (R Z6904 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z704,Z4506,(R (R Z7599 u21 21) u85 85),Z704⟩,⟨(R u27 Z1404 27),Z5190,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2409,Z6306,Z2409,Z2409⟩,⟨Z3247,(R Z7023 u116 116),Z3247,Z3247⟩⟩,⟨⟨Z818,(R Z4777 u8 8),(R Z7839 u116 116),Z818⟩,⟨Z1552,Z5452,Z1552,Z1552⟩,⟨(R Z2642 u116 116),(R Z6694 u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3380,(R Z7119 u71 71),Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37561 ok37561)
