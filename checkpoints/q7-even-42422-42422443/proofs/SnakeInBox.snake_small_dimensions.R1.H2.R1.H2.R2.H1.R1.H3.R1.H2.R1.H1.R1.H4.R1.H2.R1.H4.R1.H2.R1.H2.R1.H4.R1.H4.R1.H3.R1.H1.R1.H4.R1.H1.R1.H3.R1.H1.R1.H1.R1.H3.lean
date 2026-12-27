import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s10225 : Store4 := (node (node (node (node (node (lf 57349) (lf 108807456308923179341512744) (lf 122058944790596) (lf 57349)) (node (lf 121506840682651) (lf 70926620958785) (lf 121506840682651) (lf 121506840682651)) (node (lf 565315) (lf 3416479) (lf 565315) (lf 565315)) (node (lf 14027423944) (lf 114358739402766) (lf 14027423944) (lf 14027423944))) (node (node (lf 11074183301) (lf 1135037413527748780) (lf 129757136912476) (lf 11074183301)) (node (lf 105563922071704) (lf 3277077) (lf 105563922071704) (lf 105563922071704)) (node (lf 1646665) (lf 1135001672419770412) (lf 1646665) (lf 1646665)) (node (lf 1736856) (lf 129752305074196) (lf 1736856) (lf 1736856))) (node (node (lf 401423) (lf 62129856913457) (lf 8781650092559614853200) (lf 401423)) (node (lf 4094009381) (lf 3227973) (lf 4094009381) (lf 4094009381)) (node (lf 876611) (lf 109959216676936) (lf 876611) (lf 876611)) (node (lf 1135028616360984732) (lf 108862389141536) (lf 1135028616360984732) (lf 1135028616360984732))) (node (node (lf 5838725143) (lf 139104127525053) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912544936) (lf 3244369) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832738501) (lf 1605700) (lf 14832738501) (lf 14832738501)) (node (lf 130307766132901) (lf 120958090969136) (lf 130307766132901) (lf 130307766132901)))) (node (node (node (lf 548883) (lf 7449976939) (lf 140750642741316) (lf 548883)) (node (lf 121508719763613) (lf 2105536) (lf 121508719763613) (lf 121508719763613)) (node (lf 1613893) (lf 7379535384781250838556) (lf 1613893) (lf 1613893)) (node (lf 1744981) (lf 130851414065166) (lf 1744981) (lf 1744981))) (node (node (lf 581639) (lf 110621361578709332567834702) (lf 129757271130206) (lf 581639)) (node (lf 88255274378863047984037892) (lf 3293467) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028807) (lf 900825485033406528) (lf 7047028807) (lf 7047028807)) (node (lf 6376104027) (lf 96767358402586) (lf 6376104027) (lf 6376104027))) (node (node (lf 663601) (lf 62129722695761) (lf 663601) (lf 663601)) (node (lf 59927477723173) (lf 3162439) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925325) (lf 8456634464) (lf 1925325) (lf 1925325)) (node (lf 1827034) (lf 129753110380576) (lf 1827034) (lf 1827034))) (node (node (lf 10404368998033204142098) (lf 70927023726687) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12617949348) (lf 3309929) (lf 12617949348) (lf 12617949348)) (node (lf 6376005711) (lf 1818718) (lf 6376005711) (lf 6376005711)) (node (lf 61029942616135) (lf 130853695766576) (lf 61029942616135) (lf 61029942616135)))) (node (node (node (lf 1204357) (lf 16040960235) (lf 127556637229126) (lf 1204357)) (node (lf 88521357615247) (lf 3293443) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412670172896167502018) (lf 900812291296526376) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832804037) (lf 96766955749396) (lf 14832804037) (lf 14832804037))) (node (node (lf 335897) (lf 16040935598) (lf 130857453863016) (lf 335897)) (node (lf 7046766629) (lf 3375401) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 105561170247744) (lf 13490512069) (lf 13490512069)) (node (lf 14832853147) (lf 114359544709146) (lf 14832853147) (lf 14832853147))) (node (node (lf 83418980732527781374738436) (lf 1666398940121808978) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 3162443) (lf 1433647) (lf 1433647)) (node (lf 6241787981) (lf 138546787582064) (lf 6241787981) (lf 6241787981)) (node (lf 53332690051153) (lf 120957285662756) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 8043618172539944263818) (lf 70927023808625) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12617998490) (lf 3342701) (lf 12617998490) (lf 12617998490)) (node (lf 7449731143) (lf 2097280) (lf 7449731143) (lf 7449731143)) (node (lf 66527500754985) (lf 120958896275516) (lf 66527500754985) (lf 66527500754985)))) (node (node (node (lf 565253) (lf 110016824881924623630434348) (lf 120960238452816) (lf 565253)) (node (lf 864779649745649816) (lf 3326217) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 98530627489893313900199942) (lf 1026913082071089192) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1540282755446358038) (lf 114359142055956) (lf 1540282755446358038) (lf 1540282755446358038))) (node (node (lf 1171471) (lf 62129856946257) (lf 140753461313646) (lf 1171471)) (node (lf 1342130966965354530) (lf 3359023) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 15638012101) (lf 109959619280968) (lf 15638012101) (lf 15638012101)) (node (lf 105181121517887267174711324) (lf 129752707727386) (lf 105181121517887267174711324) (lf 105181121517887267174711324))) (node (node (lf 7822122132367603810436) (lf 68726792364093) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131403519221903) (lf 3293515) (lf 131403519221903) (lf 131403519221903)) (node (lf 7315628109) (lf 1261594) (lf 7315628109) (lf 7315628109)) (node (lf 59930430971973) (lf 130852890460196) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 51131384569883) (lf 70927023743041) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557105825) (lf 3391859) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449731087) (lf 84671925010446) (lf 7449731087) (lf 7449731087)) (node (lf 57731139051561) (lf 140750105870396) (lf 57731139051561) (lf 57731139051561))))) (node (node (node (node (lf 155655) (lf 15638233288) (lf 127556503011396) (lf 155655)) (node (lf 121506572230805) (lf 70926084087873) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 3383707) (lf 581699) (lf 581699)) (node (lf 14027423944) (lf 120955809267726) (lf 14027423944) (lf 14027423944))) (node (node (lf 13221666949) (lf 1957999) (lf 130856648556636) (lf 13221666949)) (node (lf 303139) (lf 3162395) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 94566456623148) (lf 57729259987013) (lf 57729259987013)) (node (lf 1638552) (lf 130851816718356) (lf 1638552) (lf 1638552))) (node (node (lf 663567) (lf 70926084202577) (lf 663567) (lf 663567)) (node (lf 7315234853) (lf 3260741) (lf 7315234853) (lf 7315234853)) (node (lf 876635) (lf 125351842578528) (lf 876635) (lf 876635)) (node (lf 1826911) (lf 114359947362336) (lf 1826911) (lf 1826911))) (node (node (lf 1253401) (lf 140754468831452) (lf 1253401) (lf 1253401)) (node (lf 105564995944616) (lf 3408215) (lf 105564995944616) (lf 105564995944616)) (node (lf 15906480325) (lf 1622086) (lf 15906480325) (lf 15906480325)) (node (lf 130307497435301) (lf 122057602613296) (lf 130307497435301) (lf 130307497435301)))) (node (node (node (lf 548899) (lf 8255283307) (lf 114362497499206) (lf 548899)) (node (lf 990895282651873428) (lf 17249042624) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 97926681115943860034904130) (lf 900805694897848348) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 51132995625029) (lf 140747018862606) (lf 51132995625029) (lf 51132995625029))) (node (node (lf 4764852231) (lf 110620845065368920025317422) (lf 130856782774366) (lf 4764852231)) (node (lf 88255274414894044227608580) (lf 3326235) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5436416069) (lf 105560633245760) (lf 5436416069) (lf 5436416069)) (node (lf 6241869851) (lf 103364428267546) (lf 6241869851) (lf 6241869851))) (node (node (lf 1812111379) (lf 62129722695729) (lf 1812111379) (lf 1812111379)) (node (lf 103915728511141) (lf 3211591) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925339) (lf 8456700000) (lf 1925339) (lf 1925339)) (node (lf 14967062686) (lf 130852622024736) (lf 14967062686) (lf 14967062686))) (node (node (lf 10404369013426366930962) (lf 70927023595583) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103366241058964) (lf 3178861) (lf 103366241058964) (lf 103366241058964)) (node (lf 7449747535) (lf 1900648) (lf 7449747535) (lf 7449747535)) (node (lf 1908841) (lf 107764756545596) (lf 1908841) (lf 1908841)))) (node (node (node (lf 1204359) (lf 1941613) (lf 129755660517446) (lf 1204359)) (node (lf 122606352326811) (lf 3318163) (lf 122606352326811) (lf 122606352326811)) (node (lf 7822338331541218279556) (lf 900812292504485928) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832803989) (lf 103364025614356) (lf 14832803989) (lf 14832803989))) (node (node (lf 9740205152083657146372) (lf 1958062) (lf 140753058660456) (lf 9740205152083657146372)) (node (lf 89464347826477860678582308) (lf 3244331) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14027399367) (lf 105561572900928) (lf 14027399367) (lf 14027399367)) (node (lf 14967070875) (lf 120956614574106) (lf 14967070875) (lf 14967070875))) (node (node (lf 83418980840616371454885892) (lf 2072701) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449485359) (lf 3195211) (lf 7449485359) (lf 7449485359)) (node (lf 7315529805) (lf 8456700016) (lf 7315529805) (lf 7315529805)) (node (lf 70925010329681) (lf 122056797306916) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 1286173) (lf 70927023808609) (lf 1286173) (lf 1286173)) (node (lf 1540283) (lf 3211631) (lf 1540283) (lf 1540283)) (node (lf 5302181903) (lf 114362497499206) (lf 5302181903) (lf 5302181903)) (node (lf 62129454227529) (lf 122058407919676) (lf 62129454227529) (lf 62129454227529)))) (node (node (node (lf 2483200005) (lf 139104127590573) (lf 122059750096976) (lf 2483200005)) (node (lf 88521290514584) (lf 3162383) (lf 88521290514584) (lf 88521290514584)) (node (lf 98531217785703672605851654) (lf 92367030714408) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14295834777) (lf 120956211920916) (lf 14295834777) (lf 14295834777))) (node (node (lf 9961593105864873598982) (lf 62129856946225) (lf 8191291226307494019142) (lf 9961593105864873598982)) (node (lf 1342130966965370914) (lf 3350935) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 15638077641) (lf 1026930673049174088) (lf 15638077641) (lf 15638077641)) (node (lf 995415378645057692) (lf 130852219371546) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 7822230220957885309074) (lf 141304224653533) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1450033) (lf 3342667) (lf 1450033) (lf 1450033)) (node (lf 14027432133) (lf 1310752) (lf 14027432133) (lf 14027432133)) (node (lf 59930430971941) (lf 107763951239216) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 51131384569877) (lf 70927023611969) (lf 51131384569877) (lf 51131384569877)) (node (lf 141300197728433) (lf 3252619) (lf 141300197728433) (lf 141300197728433)) (node (lf 1712209) (lf 87970459942926) (lf 1712209) (lf 1712209)) (node (lf 66528037642313) (lf 108864805060676) (lf 66528037642313) (lf 66528037642313))))) (node (node (node (node (lf 286727) (lf 15638233256) (lf 129755526299716) (lf 286727)) (node (lf 103914654638229) (lf 2105596) (lf 103914654638229) (lf 103914654638229)) (node (lf 1614019) (lf 7516979267) (lf 1614019) (lf 1614019)) (node (lf 1712332) (lf 122055320911886) (lf 1712332) (lf 1712332))) (node (node (lf 13221798021) (lf 69826572574827) (lf 140752253354076) (lf 13221798021)) (node (lf 55528894308389) (lf 3244315) (lf 55528894308389) (lf 55528894308389)) (node (lf 4899528773) (lf 95665028595758) (lf 4899528773) (lf 4899528773)) (node (lf 14228717720) (lf 87971265249306) (lf 14228717720) (lf 14228717720))) (node (node (lf 401441) (lf 70926084202545) (lf 401441) (lf 401441)) (node (lf 7315365933) (lf 3293509) (lf 7315365933) (lf 7315365933)) (node (lf 12175328519692063703106) (lf 8053981280) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 53332690034775) (lf 120957017227296) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 10805780629) (lf 140754468700348) (lf 10805780629) (lf 10805780629)) (node (lf 33538661720085) (lf 3277149) (lf 33538661720085) (lf 33538661720085)) (node (lf 15906611405) (lf 1704016) (lf 15906611405) (lf 15906611405)) (node (lf 129757943210180) (lf 127555160834096) (lf 129757943210180) (lf 129757943210180)))) (node (node (node (lf 9518817198302440767492) (lf 893035) (lf 120959567364166) (lf 9518817198302440767492)) (node (lf 1302559) (lf 3195139) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 900805695837372444) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 64327672045637) (lf 84672327663636) (lf 64327672045637) (lf 64327672045637))) (node (node (lf 13355835527) (lf 110621361578709332567638062) (lf 140752387571806) (lf 13355835527)) (node (lf 3154452519) (lf 3309861) (lf 3154452519) (lf 3154452519)) (node (lf 7047028805) (lf 105561170116672) (lf 7047028805) (lf 7047028805)) (node (lf 6376087579) (lf 107762474844186) (lf 6376087579) (lf 6376087579))) (node (node (lf 10403094675) (lf 70926084153425) (lf 10403094675) (lf 10403094675)) (node (lf 130304007577765) (lf 3227975) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 125352379547748) (lf 1679437) (lf 1679437)) (node (lf 14967062686) (lf 108862657576996) (lf 14967062686) (lf 14967062686))) (node (node (lf 6862900449933387776138) (lf 2105473) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3825639465) (lf 3244397) (lf 3825639465) (lf 3825639465)) (node (lf 5436465167) (lf 1933420) (lf 5436465167) (lf 5436465167)) (node (lf 66527500755045) (lf 108864268189756) (lf 66527500755045) (lf 66527500755045)))) (node (node (node (lf 172037) (lf 110016824881924623630630988) (lf 130855172161606) (lf 172037)) (node (lf 122606352326799) (lf 3326211) (lf 122606352326799) (lf 122606352326799)) (node (lf 8412634141899923931268) (lf 92366493712424) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14295802005) (lf 107762072190996) (lf 14295802005) (lf 14295802005))) (node (node (lf 1171595) (lf 62129856946281) (lf 130857722298476) (lf 1171595)) (node (lf 128104984289445) (lf 3309867) (lf 128104984289445) (lf 128104984289445)) (node (lf 15638012103) (lf 105561572966464) (lf 15638012103) (lf 15638012103)) (node (lf 1810525) (lf 122056126218266) (lf 1810525) (lf 1810525))) (node (node (lf 83418980840616371656237060) (lf 70926889492573) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7449468943) (lf 3244363) (lf 7449468943) (lf 7449468943)) (node (lf 6241755205) (lf 138546921832560) (lf 6241755205) (lf 6241755205)) (node (lf 70925010313297) (lf 127554355527716) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 33537051025429) (lf 70927023808577) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860085) (lf 3285391) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449862223) (lf 130855843250256) (lf 7449862223) (lf 7449862223)) (node (lf 66527500738633) (lf 127555966140476) (lf 66527500738633) (lf 66527500738633)))) (node (node (node (lf 4630683653) (lf 1135037413930598572) (lf 122060555403356) (lf 4630683653)) (node (lf 105563922088092) (lf 3326223) (lf 105563922088092) (lf 105563922088092)) (node (lf 13423403202) (lf 94565516967980) (lf 13423403202) (lf 13423403202)) (node (lf 1736904) (lf 122055723565076) (lf 1736904) (lf 1736904))) (node (node (lf 86871016292486) (lf 70926084202601) (lf 8781587036667273412678) (lf 86871016292486)) (node (lf 1417261) (lf 3178821) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747652) (lf 1026930674257133640) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1135028616763703452) (lf 96767761055776) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 7822230220957885309060) (lf 141304224653501) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783085) (lf 3178833) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832771277) (lf 1343524) (lf 14832771277) (lf 14832771277)) (node (lf 59930162274341) (lf 108863462883376) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 88521223397525) (lf 70926621089889) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197728417) (lf 3187075) (lf 141300197728417) (lf 141300197728417)) (node (lf 7583965257) (lf 90169483231246) (lf 7583965257) (lf 7583965257)) (node (lf 62129453998121) (lf 114362363281476) (lf 62129453998121) (lf 62129453998121))))) (node (node (node (node (lf 286739) (lf 128108407095464) (lf 130855037943876) (lf 286739)) (node (lf 121506840682645) (lf 17249042624) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 7379508363183486566428) (lf 1630403) (lf 1630403)) (node (lf 1712328) (lf 127552879132686) (lf 1712328) (lf 1712328))) (node (node (lf 122887) (lf 62129856897071) (lf 127558247841886) (lf 122887)) (node (lf 88253503491431971867082756) (lf 3277083) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416071) (lf 98963563479092) (lf 5436416071) (lf 5436416071)) (node (lf 1794139) (lf 90170288537626) (lf 1794139) (lf 1794139))) (node (node (lf 663585) (lf 70926084186217) (lf 663585) (lf 663585)) (node (lf 59927477755949) (lf 3342661) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794253) (lf 138546787516512) (lf 1794253) (lf 1794253)) (node (lf 69825498701915) (lf 127554087092256) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1269787) (lf 139104060407996) (lf 1269787) (lf 1269787)) (node (lf 103915996881045) (lf 3318163) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436465223) (lf 1802332) (lf 5436465223) (lf 5436465223)) (node (lf 57731273482311) (lf 129754184122416) (lf 57731273482311) (lf 57731273482311)))) (node (node (node (lf 1106053) (lf 909419) (lf 122059079008326) (lf 1106053)) (node (lf 52228882915343) (lf 3227907) (lf 52228882915343) (lf 52228882915343)) (node (lf 97926681079912863791333380) (lf 8412616109902717845544) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 51132995510293) (lf 90169885884436) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 2751668231) (lf 1958122) (lf 129757942218856) (lf 2751668231)) (node (lf 1384489) (lf 3326245) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 105561572769856) (lf 7047094345) (lf 7047094345)) (node (lf 14967087323) (lf 108861986488346) (lf 14967087323) (lf 14967087323))) (node (node (lf 83417800140907063963435012) (lf 70926083956785) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 130304812916909) (lf 3293511) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436448837) (lf 8456634470) (lf 5436448837) (lf 5436448837)) (node (lf 1826974) (lf 114360215797796) (lf 1826974) (lf 1826974))) (node (node (lf 8043492070650799079562) (lf 70927023841401) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094124059) (lf 3309933) (lf 4094124059) (lf 4094124059)) (node (lf 6375989319) (lf 1949806) (lf 6375989319) (lf 6375989319)) (node (lf 57731273498665) (lf 114361826410556) (lf 57731273498665) (lf 57731273498665)))) (node (node (node (lf 303109) (lf 110016382146554406048989228) (lf 140750776959046) (lf 303109)) (node (lf 122056462254222) (lf 3178761) (lf 122056462254222) (lf 122056462254222)) (node (lf 8412670172895966150788) (lf 1026913081534218280) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 121510330671253) (lf 108861583835156) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 1269899) (lf 70926084202605) (lf 140753327095916) (lf 1269899)) (node (lf 1342130966160048162) (lf 3326251) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14027399365) (lf 109958679756872) (lf 14027399365) (lf 14027399365)) (node (lf 105181121531399715726983244) (lf 127553684439066) (lf 105181121531399715726983244) (lf 105181121531399715726983244))) (node (node (lf 6641530511650192507012) (lf 70926889492541) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91277957943850287122137102) (lf 3260747) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7315497029) (lf 1163278) (lf 7315497029) (lf 7315497029)) (node (lf 1876069) (lf 129753378816036) (lf 1876069) (lf 1876069))) (node (node (lf 51129237069845) (lf 70927023743073) (lf 51129237069845) (lf 51129237069845)) (node (lf 139101174472885) (lf 3309935) (lf 139101174472885) (lf 139101174472885)) (node (lf 6375989263) (lf 81373390077966) (lf 6375989263) (lf 6375989263)) (node (lf 66527500738601) (lf 130854501072956) (lf 66527500738601) (lf 66527500738601)))) (node (node (node (lf 4630814725) (lf 1135037413930401964) (lf 127558113624156) (lf 4630814725)) (node (lf 105563922088088) (lf 3227925) (lf 105563922088088) (lf 105563922088088)) (node (lf 13356253318) (lf 94566053969964) (lf 13356253318) (lf 13356253318)) (node (lf 14228717720) (lf 127553281785876) (lf 14228717720) (lf 14228717720))) (node (node (lf 270351) (lf 62129856913489) (lf 8781650087062056714310) (lf 270351)) (node (lf 7315267629) (lf 3195205) (lf 7315267629) (lf 7315267629)) (node (lf 745539) (lf 109958679806024) (lf 745539) (lf 745539)) (node (lf 1135028616763637916) (lf 107762877497376) (lf 1135028616763637916) (lf 1135028616763637916))) (node (node (lf 5838659603) (lf 141304224522429) (lf 5838659603) (lf 5838659603)) (node (lf 106114751766697) (lf 3211601) (lf 106114751766697) (lf 106114751766697)) (node (lf 15906513101) (lf 1441840) (lf 15906513101) (lf 15906513101)) (node (lf 130307766132933) (lf 114361021104176) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 103914654638235) (lf 70926621089857) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197630113) (lf 3219847) (lf 141300197630113) (lf 141300197630113)) (node (lf 101553901350691461298487368) (lf 108861181181966) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 66527500509225) (lf 120959433146436) (lf 66527500509225) (lf 66527500509225))))))
set_option maxRecDepth 524288 in
private def p10225 : Prog := (q (q (ReplayFast.packedGroup 6 0x80414b413f825200a4058813f05e902e605180b8840b007c1024169829e055420c40a782d605a421540998122026204fc2e704510146042844e809f04cc0cf402f88be0b0c150818f0546012c046809f00a1000e0538003005e013a1a7c13b0889028604280f9014107ee06781fa868302141a0409980fe02621a6c20903b208d407b40e181f203821a0c0f9089d015616182a100a90cf61c0845e8677094c19d4215841208dc10a433b82ba06fa18dc209046a085218cc06300d5032e07c80ca85f3083417c4219841208e410c40cb8196038a188c18f03520c420dec19303790c3e04481bc85f705d417d420584720812175c19b01410a4e16882f2833306240d0418d82d20a4a0c5c45f073d052e0c6818b0331031e06382590295087e024835e83db06ac0f6420583ba082407b4145835601e40a2414b841208ec1754147828e052c10f41e183c202d41024071812206c404080f300e10a8e22f82a3061d0c5e07c80ff07f102de05180b682ff05ac11f817e85f706b414640378352083c17d403580520c4a009c081012200dc0098034857302241308165036206fa116c175045908f60f4823d04d20d3a0f6c153057104660b481ec801705cc08c40098016002208ec0bf02390416011810481ef055c220810e81d303dc07440b9841e02e2189c12305e90bfe0b38127023507f60ae81fc85ef057c0c24135826a044a054c01701510b6609482e0815302c4054406f836601ba0b0c1df02c1060e0d8808105ed0466092811882b7056c09b8182857f04a417a424b81de083c125406d809a01b215dc2c105a5041e0998186805b00b408341cb82a2072a156c02b05e9085e10b817e852f05c408d414182e20b6408d413f852e00ca035c0f908a1002609f8009028201ac07782a9054f0ad405c406b81de01e403541f182d6053c22f844d08d50476106811c828b083406280ef028a0a5415382b500d6001c0f84161827206440b0411b8052046a0dbc10d05ca06da12ec091057507fe0a3818083fb04cc0c041fb84ba07ba0fcc04b089505860b0811083eb094405340ab821e0ab405541f3805605cc01d411783e6045a02bc02100ad07ce0fa81f903fa07cc18c41f983ea0c6c0fc834c83eb07ec0ff81f5062d0ae6104816b05190ac615f845e839706a40b482d083830ae415841bd837a051c0e04119805604620dcc1b30126072a029c2ff00a603d40dc431184b206e2187c1ab087d088617281b8843b024401a41f1841a02e20f7c21d029208820f6c1a902a20a5208bc11706260c440f6830e822f045c0fb81f10675045e1a081ef06790096012811685c3040c170429383a205fa100c20105260b3a235c1d5048605fa175c28d05d60862145c081036206ea12dc0ff04b60a2a234c14505c606da037c07d012601ba178c0ff01410036051800c855f03fc0714217851a0b72054c0c302a6092410681db042e02a415782f085c30bd41048462822f078c08b40a9814602a2166c2cd05c111560d582d08557012c155424b88aa01aa08ec24b023904160ca8139020901760b8805c88cf111c0874465841a0a32231c2cd05a511860ab810c88bf007422f42fb82ea0a3205bc20f016d0bd60b882fa85ab020c16a40118326004202ec20f05a1016e0b181e305e9004602e801100b50c06048830088bf05540c7810c88ab0a9c0a242ab835a0b6c155806888a70464086844785920af214bc2c9052d069603281a4887f012c03b806887030af40d5828c85230834051829105b50c0e05b82b705b50c0603e806e85ff06ac17ec04b00d50bee0f4811a85b308ac16bc2e7059d01be026806e85ab013402c42bb805a00d2086c1010219042e080810a821f0404087411b8206046a08cc103023105be0b78167087d0a4615d8290856f0aec15b42af85760aba155c2bb05550a7615d829c85a30bfc168400d85fe003215cc3030571047e17d811e859b0bec166428d85fa0a320a2c2d702890b4e16a814485a30b4c0a2429585b20512146c2d102890036146800c85230a54006428f8522003208fc28f00190476080812d03b200640ab8446806f00dc1c04071806e01c2036c03700d904560968300820f041c08f4113820e0472037c03700dd0416082811282230414088403d820a045201ac03500790bde0b0845485cf0b9c17b411782c204140c88116845b09a41164447821e1106223821687d70fac0ec83f485330aec14c443d820a05840c88025022505be21e816f02e2110204ac09508a51176082815b02250bd6082802502290b9617282f50585116e09d818688b3051c0e541af835e07220e7c095039d027e031809e853f0bec14f42a385460bf415e443d887e10f40ba843a887f05ac0b4843e88af05740c24455832206ea229c1af0399114604480a0854f0bd415340e181960382177c2e705dd113e03280a085b70b6c0a2444d857e0b7a225c1ad011e01a215fc2ff057d0f7e03d83b28707010c1c143cf808601041ef437d86fa010c1e7444980ca021c05042a185ea0a821c0c1b100dd0dee1bd804707010ba6197834904fe0d2a149c29305d1111e17682c185f60b02180c10102ae076400c810e85f3055c0ec821685c70bd417242b585260ad2156c2c504a30b9c156419983320944171830105f10b2617e82c8888b057c0c1429b85fa0a6a221c2fd0545) (q (ReplayFast.packedGroup 6 0x49c11c820902a6035c04f81c704ed02a61e680a90821037606e836681bf012c0d6829081bb064409c819c819b05ec0e782b2819700b4036408b86d2074c1b8400f801e087a038c0d50459003e1b080cb01ba003a02dc42703b60f4a007c36300da003c093817b0566040c1048239006f0afc0e78368801f00dc007817b0566073c0938103041e0dac11f82bf06d100f60e880d6806f003c1518411025e073c208823f081e063416e81d102a20c1401b400f823e05ec15981cf027201c4093810302a206d40a18163020a04440ef805b031200f4075800f04fa087406f80cd01160704078830b061a0c1c1848243044a03d416c842c828705ec15981cf0852049c081820f02860afc07f823280e305ec15980f9039e01c42148143824e040c10782bf051208ca098c27d082d047e0388412819701b4110836e812308340938103057e092406580b5086101fe048807e81e7073c21540ed80c60682074c21106d9037e0bd83f900920fca06ec131022500260d5820f0452030415a80090529036e062814481af0a5c166817e819b0754128401f83ba007a03fc07f013902ce0e8817e815b119415e40a7859e0b9422f40a584be0a1a042c2ed05820452038c1df0272080a024c08503a6047c038821100920fa2042c0710422093c12183e880e306fc00d807104220214053816503c20c4401c81df03d6074c18e8349068609ac0fa814301b6037406f80e9064a0c5419380ad01ae03b405280b2814f021403881d3014e03cc10d80cd06860d1413380df01d20c540fb832681e7074c04281f4814f09b400d8211014e03cc188831c81e7009413240a783de078c188831f04de0c8a042c21100360214126843103be05f40e980a701be081a053c13902e1021600d8211049a10c403881610036077c0f7826d04c901c60e98085023e029c1088070814f03e413340858486098200dc01b056501c602383ca803709c420d808505c2006c15c80708037012413883e3042209c4042842b0486100408082e1014e0fcc1da812b005a103c01480f303c20f4c00d8011073903ce2078427027a07a419f40a7828e03ca042c27108360b84122816904e2100420e82110856090c0ea80a702020974196820f03e2085c042839c848b09c420d8271042205a420e83b5014e100421581d50356090c080820f0256085a069c1a9020209140ba820f01a60a4c116411b841e0c0c02e8227023509c61b281bf04c1047e13483488003039406081ad023e03bc03a82fd05520004152426184220dba0dfc2690486074c1a4416580860e220a3c16504c202240678147037d09be137832084cf099c0a18271050209ec1a942718286099c1998273066105c619b832904f20ce20b4c169054e0ff20a2c1590289027e0b8809e815705c4138401f803e02aa138c10304e10156080805482170554085407b80f6102a0fac34503ea0d1a128c1d1085907d61378348832f0fbc0cb84188287099c174834504ea0caa000c251053e000200ec0a301820072079c04907c501ee021837e80db010c1ab403181e601b200ec01701ca01ec0c7801c8037006c05180ef0182047c0258142803b117c00e82c5006207d20cbc079076101b6048806c81cf01940cb81a0810b069c180405781ce021402b419f8312067a153c14f02a20ffa147c2b10595046e165811a80b704e402d42338472090c21b41c980ca06820a1c28f02860a9a006c01b0019047e03a804b014603bc08f82a505f9014e0298317005d06ce0d981c88173006c05c422181b208ca05bc227018202da085c22102150516004814480db01f4036432d8256049421d431187ee03041ec42cf80f60c420a0c103059d000e09481408003000400140b9818202e202ac1550679007600e805486230564188405380ea055400e8052861f01041f242f580820fa2173c04107c108f6211823d081906de0aa81b685c7049420842e186ae010c1b242c3807e0e92143c0fd050d0a861348175013f07a404f829680a7012c0d5818f08be0af4161844305420b8c02942d9835205d4234416d82da05ac1c442d7824a046a167c20f02e20b6a108c211045d0656104817905b5030e061819484ff06b410b41c184fe0702156c37b0507010c01f83c284ff09fc1c68079073509fe03a83de84a700fc1df421980820f8a05ec0bd04a6086213ec0ff051101de0808155006d00be03b802e848303540d841f783ee02941ea4141841e09040a040bb82b202ea10cc153043106360a8818c80bb040c02e427782e20b82138c20f08c60a5a115c137087904fe00b813e840b03fc1434195825608120a0c1e901a60502011c023032906f612a825907f100be00e802e83630ab416b823503d208240b8822a832b04dc0ca845c8107064c0d88083037500462248087002203a40de426784ce09c41968279069509c613b82830669099e13f827d04e20cba0e0c3f1072601dc1d54011810e0194008400584c20c3a001c005000503ee07d826681670704059410582c6041204fc09f059d0afe0a881cb05be063205cc0a30171015602a810c840f04e410342b386ca0a8e023835a852f00a415f411182c604e40ef81108173012c077811f056602e2114c0c101de02e210ac02902e20b62100c45b078d00d608a8447006902ee12a8214800f001c05d41db83d208d409480b103b6) (ReplayFast.packedGroup 6 0x11c04a803b022a0af4164801f0086041c0144043804a025401f800b007601b402380350086007c0838098808f0f1c0008426800b0214002403b877e0004200400b80da00940ac809500ba007c0d4800b080e100c10a810707f5002e0d4817700da00940ac805d0202002c02d8430801704040d48177007e01b40138043004a056400f820900960a34168829d057a0bcc08a83c701aa002c01d8433011a023c0c380ff013a0edc090807d0315010e021806d004a02540248159001a017410c817703520bd4080820900820b4c1608076804b02540068405003e00340388155001a017421a801f007e0f24000845b0852009421740438002014a01ec03f079500a61e08297078d003617b801e80170824048400782f2083c149800c800b076418d4001800a00040dc80428003002c0028093005206ac033805d007a05e40aa8101036a0354107805505b600b415b80650142011c000800680170f3c002c0930032002c0308179000a0d3c09d804107ce082409a83dd024a013c0dc83a8809f055408081ab00aa0b4c1c882c100ca067c086400580160c3c005804103720ea40d5809300320184096817902aa040402780050219013e005809300c201040aa8189031e0e4403280ab009e0f72030c00b00bf017417a400b81260554080805d03860bdc22d810700de1054218843502e6049408a81d9057a110c164800b05ae079c0dc83bb03560a34105805f07ee0d0407c802f0745017e0d5825900f2042c0a5806100be01a2037c10708b60bdc013809302aa01ec209842f010e0e84037809b877206ac055407b820e116c049807b0133104408a81d9058a0bbc05d813080f708240bc809308b600d409281b9076e01541cf834100f5024e049809582b6007a049c02108b602540af8405012e017420384030126044c1fd4093829a08540d583ad0126116204bc05d080e048409d8133080609041fd409580ba0084203802705ee10140ac8097024204ec099840307f6025413b40978302008204ac1a70356073404983ac810705740414091846e08b2045c209046a0a82043c31302460a3a03dc3f501b60eda02ec05d003d01de1f3811507c901c6083841280db116c00f405d830a0524117405b815a0452029c03f00a5016601f83c48053048409281130051015e22b801e80a701041de404d82b2031a025c1590329012602083da800300040cb404780020fba021c001076100f60008374806f000420c40318002106a016c001073100a60008372804300041fe401f80020d9200ec1d9020208240ab8115058a0af4177828d0636069c19d400f82ae003a00dc02d06c5005e04782aa8027031417c401181020eba004c08703260194008802101360b5404b4005806e0af2000c21f00da00140008009008e05ec066810906b6006c12d8370801301b400280010012011c1b6802d06b608841b7836902f608840b7812b029e040413e8013047208241ac808b04fd0026023800900d9003e05880c901ca007a004c1cf06b500160028001001e01b41b6836f008e0d9c004835b0256053c08081cf003a09741078029002e0af422f803d0062019407c8098802f0b2414b8016807b0e7c01e839c80531044207823f057d00760a7802d003a0ed41d783b7004b06a4055401d841e05ec084813d02d60064095814f020206ac22a8055051a0b7c15e810d0312007405581a5073d007620880b3081d0026023836706b60064095814f021205ec0f081cf0036002412e801d019e03e404c802501c6018c0eb80af021e0af41638299006600a403b840e803b0974095814f020200c4107801d00ee072c08c82bf057a0b2c15a845f07260e5c1c780b705fd00761e983f3003a0e72004c17b0212006c0f0816b003204ac0a7802d001200940eb810f057a010c03b83b4808704040d58037841e0a32012c1fb06e100260b5812b029e040400483b5075e0e9c1d581d10352083c05180c10236085a004c17b0212006c0b580190256053c08081ab004a014c107805d02820a3416582b7057a0bfc086818900120afc113803703920e4a01bc20f035601e4003c0ef000e092a004c3d300120fca012c3cd00120fb200bc077084d003e000812b001e032c00b804706b60094211841501e6059c04883f701b6029c1dd8031074500961ad8001025604041048239006e0d9a00bc019025605ec1c1816d00860dec0b2807b006a0e1c05a801706f200941bb802100fa01bc0268065070a016402b82f103a206a40c481bd036d00960f8845f07160b14157820505de02f200bc019041204ac0a7810103da015415e8377021a01940cc400f8002003c023835b06de04ac08082090472030c1e881cf057e0f4a007c17b06fa030c0b240018002087a006c20f00e100060008005844201b2000c361001e01b40658367001a0a8c0128049082a0f640818017039e06440088183085600141d183bb00020fda024c0250092040c014819102c200440c1800500960d740c880ed027d012e1ea839f076e02e41fa404982f609f404a84170092103a006c2a306de03741b3800d06da10f409081cf02a6082411c836306d20dac14b80d7013e0b2c0e3805c801b073c008818300b610bc20983d707420ee414b81030052012c00682ca80b7060c008816b02a602a4081802900b603ac1ea839f076e005c06f40eb8052))) (q (q (ReplayFast.packedGroup 5 0xa12007c00101b206140a4823080170bdc1b64009847a107a003c1cf000100160aa80d280030d5c0008005000e06bc018400788ae000602e80010846000401280d5000e107c004800f081900260008107006d001e0008010800b01040038001000a002401b802101ce0a0a004c007000a070c000803900460ffc0048252800b001c0e1805d000200e40028423001200f2002c02502ae040401c8209000a002c17d82bd055a00fc08a82008017001400080590506001c04182c2800b001c0e18001007200140048036800b004c0038065004a055c00581c3000200e4004845b06820ecc20f83f100fa001417882570849004e012820902ae040400381c3000200e417d82bd022a002420f801188b600da005c0070386000401c83e10012014a003c01f0016001c02f80d5008200941ee845b07ca003e09481b08017001c0fe800a800f009402e8001000e108c083840d08b6107c01a815b07fd001e016800703fa003c22d801301fe061c0ad80a5004a08240bb80970202055c008808f05f60aac15e8075022a0fd2008c02502ae0404104815d02ee00441db801705d60a2a008c025003a00d40084013800e116c016800f03fa061c09b803f0075003e02e800f08b610c2007c02500ba07f420a815d025200fc1e5818702b6101c08a800f057a0b1c1ec829b08860a6401382f100e602040fc83ba800f0574016802500ba001c21c801508b610c4123815b080e04b408a803f058a0af416383cb05de0a6c221829903fa105400783d90056009c035801307ed009e02e8015007e0f2c0138063033600cc14580af0776023c0fc81f300ea034407083f68057009c01282130346018c01980af03ca045a007c025022a0b1c14c812d002a009c02e80b1001e00cc18c83f6800f00b401f845b005609a4012823704120574013801502b6012409081330076010c20184110202055c0038189008e0d22003c0250412005c11b81bb034e001a023c02502ae04040bb8046809300ac0ad81fd002a009c1348025041205740bb803b03fe010c20184110202055c092801703760ce40c4804788a611840e282ba802f05dc0398081002e0eda021c177004a022c1fd8157000a007412b808907d900ee01283bf078e00d41e0402b802a116c0fe802b02b61022015c02502ae105c219802b062607640918466805b00b40218394805b00b401d8001073500ee115803b071d010e012805d074600b4000839b08b607f41cf8035072d00ee012805d00020e6c01683a308b60e7c0fe81db072d00a61718402804b007c17b800108ae1082005c2e70003017401f800b004a0f2c000842a804b0094036803f0016) (ReplayFast.packedGroup 3 0x240ec8109020201141e38431000e015c213841f000a05d40d4804d08660fac02b81d901fa0144000839f083e00bc1db400d86da02fc004400b80160daa001c0030011002e08e8008800301fc000400986be002c007801f001200340384009801e007c004801185ee10d2004c01f08b6003c00f800905ee10ba004c00f003e0024008814d02ba057c04d84208023061400f400f803e056c000801f0016006c1b0836f006a116c1b5400b84420002004c01f0012115c0084009830e04ec099800b001e06cc22b842500121072005c1b50022116c00582f704c60dac1b8824704aa0d441a3827306a9004617b828901f6)) (q (ReplayFast.packedGroup 1 0x64006842f0476000407b4003820e001c00c812d05ee00341a680030825001e00380e90021001e22d800a800307640848001000b048408980288003) (ReplayFast.packedGroup 0 0x1f0002056c1b040018012056c22d80070006001417b820f0446))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10225 : (runProg 5 (evenMask 217) (s10225,get4 s10225 0) p10225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h4 h6 h8 h68 h70 h85 h103 h108 h112 h120 h123
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u92 := (R u123 (R u91 Z1382 91) 123)
  have u95 := (R u123 (R u91 Z1389 91) 123)
  have u75 := (R u123 (R u91 Z1392 91) 123)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u25 := (R u123 (R (R Z5878 u6 6) u70 70) 123)
  have u21 := (R u123 (R (R (R Z6052 u6 6) u70 70) u85 85) 123)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s10225 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2670,(R (R Z6996 u6 6) u70 70),(R u1 Z3 1)⟩,⟨Z701,Z3283,Z701,Z701⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3875,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R Z6893 u6 6) u70 70),(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R (R Z2059 u72 72) u103 103) u112 112)⟩⟩,⟨⟨(R u65 Z69 65),(R Z2805 u120 120),(R (R Z7024 u6 6) u70 70),(R u65 Z69 65)⟩,⟨(R (R Z829 u72 72) u112 112),Z3417,(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨Z1818,(R Z5504 u120 120),Z1818,Z1818⟩,⟨(R (R (R u108 (R Z2272 u107 107) 108) u112 112) u124 124),(R (R Z6914 u6 6) u70 70),(R (R (R u108 (R Z2272 u107 107) 108) u112 112) u124 124),(R (R (R u108 (R Z2272 u107 107) 108) u112 112) u124 124)⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z2866,Z7810,(R u8 (R u4 Z359 4) 8)⟩,⟨(R u21 Z1100 21),Z3635,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1883 37),(R (R Z5780 u115 115) u124 124),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2381 u112 112),(R (R Z6937 u6 6) u70 70),(R Z2381 u112 112),(R Z2381 u112 112)⟩⟩,⟨⟨(R u27 Z531 27),Z3204,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1248 u72 72),Z3691,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z1936 101),(R u123 (R (R Z6064 u6 6) u70 70) 123),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2580,(R (R Z6976 u6 6) u70 70),Z2580,Z2580⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u37 Z2703 37),(R (R Z7000 u6 6) u70 70),(R u1 Z16 1)⟩,⟨Z713,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),Z713,Z713⟩,⟨Z1712,Z5128,Z1712,Z1712⟩,⟨Z2117,(R (R Z6899 u6 6) u70 70),Z2117,Z2117⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z2827,(R (R Z7028 u6 6) u70 70),(R u4 (R u1 Z92 1) 4)⟩,⟨Z906,Z3447,Z906,Z906⟩,⟨(R u4 Z1828 4),(R Z5710 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u37 Z2278 37),(R (R Z6920 u6 6) u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z2871,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨Z1113,Z3642,Z1113,Z1113⟩,⟨(R u101 Z1892 101),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R (R (R Z2429 u103 103) u107 107) u112 112) u127 127),(R (R Z6943 u6 6) u70 70),(R (R (R (R Z2429 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2429 u103 103) u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R Z640 u5 5),Z3219,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R (R Z1355 u89 89) u92 92) u122 122),Z3799,(R (R (R Z1355 u89 89) u92 92) u122 122),(R (R (R Z1355 u89 89) u92 92) u122 122)⟩,⟨(R u37 Z1960 37),(R u123 (R (R Z6084 u6 6) u70 70) 123),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2600,(R (R Z6980 u6 6) u70 70),Z2600,Z2600⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u101 Z2729 101),(R (R Z7005 u6 6) u70 70),(R u65 Z21 65)⟩,⟨Z752,Z3325,Z752,Z752⟩,⟨Z1759,(R Z5377 u115 115),Z1759,Z1759⟩,⟨(R u108 Z2154 108),(R (R Z6905 u6 6) u70 70),(R u108 Z2154 108),(R u108 Z2154 108)⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),(R (R (R Z2856 u103 103) u120 120) u127 127),(R (R Z7032 u6 6) u70 70),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u4 Z1005 4),Z3508,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u108 Z1846 108),(R (R Z5747 u120 120) u124 124),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 Z2311 101),(R (R Z6924 u6 6) u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨Z481,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z481,Z481⟩,⟨Z1148,Z3661,Z1148,Z1148⟩,⟨(R u37 Z1907 37),(R (R Z5869 u120 120) u124 124),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2437,(R (R Z6953 u6 6) u70 70),Z2437,Z2437⟩⟩,⟨⟨Z668,Z3269,Z668,Z668⟩,⟨(R (R (R Z1494 u85 85) u89 89) u95 95),Z3817,(R (R (R Z1494 u85 85) u89 89) u95 95),(R (R (R Z1494 u85 85) u89 89) u95 95)⟩,⟨(R u37 Z1970 37),(R u123 (R (R Z6100 u6 6) u70 70) 123),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2656,(R (R Z6986 u6 6) u70 70),Z2656,Z2656⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z2777,(R (R Z7010 u6 6) u70 70),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z824 u72 72),Z3359,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1787,(R Z5405 u124 124),Z1787,Z1787⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z6909 u6 6) u70 70),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩⟩,⟨⟨Z300,Z2862,(R (R Z7036 u6 6) u70 70),Z300⟩,⟨(R u21 (R Z1067 u5 5) 21),Z3536,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u108 Z1858 108),(R (R Z5773 u112 112) u127 127),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2354,(R (R Z6929 u6 6) u70 70),Z2354,Z2354⟩⟩,⟨⟨Z507,Z3178,Z507,Z507⟩,⟨Z1184,Z3668,Z1184,Z1184⟩,⟨(R u37 Z1913 37),(R u123 (R (R Z6040 u6 6) u70 70) 123),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2553,(R (R Z6957 u6 6) u70 70),Z2553,Z2553⟩⟩,⟨⟨Z681,Z3273,Z681,Z681⟩,⟨Z1646,Z3835,Z1646,Z1646⟩,⟨(R u37 Z1974 37),(R (R Z6885 u6 6) u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2663,(R (R Z6991 u6 6) u70 70),Z2663,Z2663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z2694 u115 115) u120 120) u124 124),(R (R Z6997 u6 6) u70 70),(R u1 Z9 1)⟩,⟨Z704,Z3284,Z704,Z704⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3881,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R Z6895 u6 6) u70 70),(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z70 65),Z2806,(R (R Z7025 u6 6) u70 70),(R u65 Z70 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z3441,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1821,(R (R Z5505 u120 120) u127 127),Z1821,Z1821⟩,⟨(R (R (R u108 (R Z2274 u107 107) 108) u112 112) u124 124),(R (R Z6915 u6 6) u70 70),(R (R (R u108 (R Z2274 u107 107) 108) u112 112) u124 124),(R (R (R u108 (R Z2274 u107 107) 108) u112 112) u124 124)⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z2867,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨(R u21 Z1102 21),Z3637,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1885 37),(R (R Z5839 u112 112) u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2382,(R (R Z6938 u6 6) u70 70),Z2382,Z2382⟩⟩,⟨⟨Z565,(R (R Z3205 u122 122) u125 125),Z565,Z565⟩,⟨(R (R Z1253 u72 72) u120 120),Z3718,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u101 Z1937 101),(R u123 (R (R Z6068 u6 6) u70 70) 123),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2586,(R (R Z6977 u6 6) u70 70),Z2586,Z2586⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u37 Z2708 37),(R (R Z7001 u6 6) u70 70),(R u1 Z17 1)⟩,⟨(R Z722 u70 70),(R (R (R Z3316 u112 112) u120 120) u124 124),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1733,(R Z5153 u120 120),Z1733,Z1733⟩,⟨Z2122,(R (R Z6900 u6 6) u70 70),Z2122,Z2122⟩⟩,⟨⟨(R u1 Z101 1),Z2829,(R (R Z7029 u6 6) u70 70),(R u1 Z101 1)⟩,⟨Z909,Z3449,Z909,Z909⟩,⟨(R u4 Z1831 4),(R (R Z5734 u112 112) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u37 Z2285 37),(R (R Z6921 u6 6) u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨(R u1 Z411 1),Z2872,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1132,Z3644,Z1132,Z1132⟩,⟨(R u101 Z1901 101),(R (R (R Z5851 u112 112) u124 124) u127 127),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R (R Z2430 u103 103) u107 107) u112 112),(R (R Z6944 u6 6) u70 70),(R (R (R Z2430 u103 103) u107 107) u112 112),(R (R (R Z2430 u103 103) u107 107) u112 112)⟩⟩,⟨⟨(R Z643 u5 5),Z3221,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R (R Z1358 u89 89) u122 122),Z3810,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨(R u37 Z1961 37),(R u123 (R (R Z6088 u6 6) u70 70) 123),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2647,(R (R Z6982 u6 6) u70 70),Z2647,Z2647⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2753,(R (R Z7006 u6 6) u70 70),(R u65 Z25 65)⟩,⟨Z754,Z3326,Z754,Z754⟩,⟨Z1760,(R Z5379 u124 124),Z1760,Z1760⟩,⟨(R u108 Z2156 108),(R (R Z6906 u6 6) u70 70),(R u108 Z2156 108),(R u108 Z2156 108)⟩⟩,⟨⟨(R u4 Z165 4),(R (R (R (R Z2857 u103 103) u115 115) u120 120) u127 127),(R (R Z7033 u6 6) u70 70),(R u4 Z165 4)⟩,⟨Z1011,Z3521,Z1011,Z1011⟩,⟨(R u108 Z1849 108),(R (R Z5749 u120 120) u127 127),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u101 Z2317 101),(R (R Z6926 u6 6) u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨Z484,Z3158,Z484,Z484⟩,⟨(R u21 Z1152 21),Z3663,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1908 37),(R (R (R Z5870 u120 120) u124 124) u127 127),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2443,(R (R Z6954 u6 6) u70 70),Z2443,Z2443⟩⟩,⟨⟨Z671,Z3270,Z671,Z671⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),Z3820,(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125)⟩,⟨(R u37 Z1971 37),(R u123 Z6572 123),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2659,(R (R Z6987 u6 6) u70 70),Z2659,Z2659⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2797,(R (R Z7011 u6 6) u70 70),(R u1 Z43 1)⟩,⟨(R (R Z825 u72 72) u112 112),Z3382,(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨Z1788,(R (R Z5412 u120 120) u124 124),Z1788,Z1788⟩,⟨(R u108 Z2264 108),(R (R Z6911 u6 6) u70 70),(R u108 Z2264 108),(R u108 Z2264 108)⟩⟩,⟨⟨(R Z326 u5 5),Z2863,Z7771,(R Z326 u5 5)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z3613,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z1861 108),(R Z5774 u115 115),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2377 u112 112),(R (R Z6930 u6 6) u70 70),(R Z2377 u112 112),(R Z2377 u112 112)⟩⟩,⟨⟨Z508,Z3198,Z508,Z508⟩,⟨Z1201,Z3670,Z1201,Z1201⟩,⟨(R u101 Z1932 101),(R u123 (R (R Z6044 u6 6) u70 70) 123),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2554,(R (R Z6972 u6 6) u70 70),Z2554,Z2554⟩⟩,⟨⟨Z690,Z3274,Z690,Z690⟩,⟨Z1647,Z3854,Z1647,Z1647⟩,⟨Z2011,(R (R Z6886 u6 6) u70 70),Z2011,Z2011⟩,⟨Z2664,(R (R Z6992 u6 6) u70 70),Z2664,Z2664⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z2695 u115 115) u120 120) u124 124),(R (R Z6998 u6 6) u70 70),(R u1 Z10 1)⟩,⟨Z709,(R (R (R (R Z3311 u112 112) u120 120) u124 124) u127 127),Z709,Z709⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z4659 u112 112) u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),(R (R Z6896 u6 6) u70 70),(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z71 65),Z2808,(R (R Z7026 u6 6) u70 70),(R u65 Z71 65)⟩,⟨Z898,Z3445,Z898,Z898⟩,⟨(R u4 Z1822 4),(R (R Z5568 u112 112) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R Z6917 u6 6) u70 70),(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z2868,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨(R u21 Z1104 21),Z3639,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R (R Z5847 u112 112) u120 120) u124 124),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2383,(R (R Z6940 u6 6) u70 70),Z2383,Z2383⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z3207 u122 122) u125 125),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1324,Z3746,Z1324,Z1324⟩,⟨(R u101 Z1939 101),(R u123 (R (R Z6072 u6 6) u70 70) 123),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2588 u113 113) u122 122),(R (R Z6978 u6 6) u70 70),(R (R Z2588 u113 113) u122 122),(R (R Z2588 u113 113) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 (R u21 Z2710 21) 37),(R (R Z7003 u6 6) u70 70),(R (R u1 Z18 1) u5 5)⟩,⟨Z724,Z3319,Z724,Z724⟩,⟨Z1734,(R Z5156 u127 127),Z1734,Z1734⟩,⟨Z2134,(R (R Z6901 u6 6) u70 70),Z2134,Z2134⟩⟩,⟨⟨(R u65 Z127 65),Z2830,(R (R Z7030 u6 6) u70 70),(R u65 Z127 65)⟩,⟨(R u27 Z941 27),Z3495,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u4 Z1834 4),(R (R Z5735 u112 112) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u37 Z2291 37),(R (R Z6922 u6 6) u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨(R u65 Z437 65),Z2876,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1134,Z3645,Z1134,Z1134⟩,⟨Z1905,(R (R Z5857 u120 120) u124 124),Z1905,Z1905⟩,⟨(R (R (R Z2432 u103 103) u112 112) u127 127),(R (R Z6950 u6 6) u70 70),(R (R (R Z2432 u103 103) u112 112) u127 127),(R (R (R Z2432 u103 103) u112 112) u127 127)⟩⟩,⟨⟨Z665,Z3264,Z665,Z665⟩,⟨(R u27 Z1396 27),Z3813,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z1962 37),(R u123 (R (R Z6092 u6 6) u70 70) 123),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2649,(R (R Z6983 u6 6) u70 70),Z2649,Z2649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z2774,(R (R Z7007 u6 6) u70 70),(R u4 (R u1 Z37 1) 4)⟩,⟨Z759,Z3327,Z759,Z759⟩,⟨Z1761,(R (R Z5399 u112 112) u120 120),Z1761,Z1761⟩,⟨(R u108 Z2158 108),(R (R Z6907 u6 6) u70 70),(R u108 Z2158 108),(R u108 Z2158 108)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z2860,(R (R Z7034 u6 6) u70 70),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1028,Z3524,Z1028,Z1028⟩,⟨(R u108 Z1852 108),(R (R Z5751 u124 124) u127 127),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2329,(R (R Z6927 u6 6) u70 70),Z2329,Z2329⟩⟩,⟨⟨Z485,Z3172,Z485,Z485⟩,⟨(R u21 Z1164 21),Z3665,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1910 37),(R (R Z5871 u120 120) u127 127),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2449,(R (R Z6955 u6 6) u70 70),Z2449,Z2449⟩⟩,⟨⟨Z677,Z3271,Z677,Z677⟩,⟨Z1507,Z3823,Z1507,Z1507⟩,⟨(R u37 Z1972 37),(R u123 Z6624 123),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2661,(R (R Z6988 u6 6) u70 70),Z2661,Z2661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z2801 u120 120),(R (R Z7022 u6 6) u70 70),(R u1 Z44 1)⟩,⟨(R (R Z827 u72 72) u112 112),Z3390,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨(R (R (R Z1812 u103 103) u107 107) u115 115),(R (R Z5490 u112 112) u120 120),(R (R (R Z1812 u103 103) u107 107) u115 115),(R (R (R Z1812 u103 103) u107 107) u115 115)⟩,⟨(R (R (R u108 (R Z2270 u107 107) 108) u112 112) u124 124),(R (R Z6912 u6 6) u70 70),(R (R (R u108 (R Z2270 u107 107) 108) u112 112) u124 124),(R (R (R u108 (R Z2270 u107 107) 108) u112 112) u124 124)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z2864,Z7774,(R (R Z348 u72 72) u103 103)⟩,⟨Z1095,Z3632,Z1095,Z1095⟩,⟨(R Z1867 u68 68),(R Z5776 u124 124),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2378 u112 112),(R (R Z6934 u6 6) u70 70),(R Z2378 u112 112),(R Z2378 u112 112)⟩⟩,⟨⟨Z511,Z3199,Z511,Z511⟩,⟨Z1229,Z3689,Z1229,Z1229⟩,⟨(R u101 Z1933 101),(R u123 (R (R Z6048 u6 6) u70 70) 123),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2560,(R (R Z6973 u6 6) u70 70),Z2560,Z2560⟩⟩,⟨⟨Z698,Z3281,Z698,Z698⟩,⟨Z1648,Z3866,Z1648,Z1648⟩,⟨(R u8 Z2030 8),(R (R Z6887 u6 6) u70 70),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2666,(R (R Z6993 u6 6) u70 70),Z2666,Z2666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2699 u120 120) u124 124),(R (R Z6999 u6 6) u70 70),(R u1 Z15 1)⟩,⟨Z710,(R (R (R Z3314 u112 112) u120 120) u127 127),Z710,Z710⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5117,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),(R (R Z6897 u6 6) u70 70),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120)⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),Z2813,(R (R Z7027 u6 6) u70 70),(R u4 (R u1 Z89 1) 4)⟩,⟨Z904,Z3446,Z904,Z904⟩,⟨(R u4 Z1825 4),(R (R Z5634 u112 112) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2276,(R (R Z6918 u6 6) u70 70),Z2276,Z2276⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z2870,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨Z1110,Z3641,Z1110,Z1110⟩,⟨(R u101 Z1891 101),(R (R Z5848 u112 112) u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2385,(R (R Z6942 u6 6) u70 70),Z2385,Z2385⟩⟩,⟨⟨Z618,(R (R Z3209 u122 122) u125 125),Z618,Z618⟩,⟨Z1350,Z3756,Z1350,Z1350⟩,⟨(R u37 Z1959 37),(R u123 (R (R Z6080 u6 6) u70 70) 123),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2597,(R (R Z6979 u6 6) u70 70),Z2597,Z2597⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u37 (R u21 Z2716 21) 37),(R (R Z7004 u6 6) u70 70),(R u65 Z19 65)⟩,⟨Z739,Z3321,Z739,Z739⟩,⟨Z1735,Z5376,Z1735,Z1735⟩,⟨Z2135,(R (R Z6903 u6 6) u70 70),Z2135,Z2135⟩⟩,⟨⟨(R u4 Z149 4),(R (R (R (R Z2853 u103 103) u115 115) u120 120) u127 127),(R (R Z7031 u6 6) u70 70),(R u4 Z149 4)⟩,⟨Z989,Z3496,Z989,Z989⟩,⟨(R u4 Z1837 4),(R (R Z5737 u112 112) u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u101 Z2304 101),(R (R Z6923 u6 6) u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨Z480,Z2879,Z480,Z480⟩,⟨Z1136,Z3649,Z1136,Z1136⟩,⟨(R u37 Z1906 37),(R (R (R Z5865 u115 115) u120 120) u127 127),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R (R (R (R Z2433 u103 103) u107 107) u112 112) u127 127),(R (R Z6951 u6 6) u70 70),(R (R (R (R Z2433 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2433 u103 103) u107 107) u112 112) u127 127)⟩⟩,⟨⟨Z666,Z3265,Z666,Z666⟩,⟨(R u21 Z1455 21),Z3816,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z1969 37),(R u123 (R (R Z6096 u6 6) u70 70) 123),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2651,(R (R Z6984 u6 6) u70 70),Z2651,Z2651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z2776,(R (R Z7008 u6 6) u70 70),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z776 u75 75) u95 95),Z3351,(R (R Z776 u75 75) u95 95),(R (R Z776 u75 75) u95 95)⟩,⟨Z1763,(R Z5404 u120 120),Z1763,Z1763⟩,⟨Z2161,(R (R Z6908 u6 6) u70 70),Z2161,Z2161⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z2861,(R (R Z7035 u6 6) u70 70),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z3525,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u108 Z1855 108),(R (R Z5770 u112 112) u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2350,(R (R Z6928 u6 6) u70 70),Z2350,Z2350⟩⟩,⟨⟨Z506,Z3173,Z506,Z506⟩,⟨Z1173,Z3666,Z1173,Z1173⟩,⟨(R u37 Z1911 37),(R u123 (R (R Z6032 u6 6) u70 70) 123),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2541,(R (R Z6956 u6 6) u70 70),Z2541,Z2541⟩⟩,⟨⟨Z678,Z3272,Z678,Z678⟩,⟨Z1539,Z3824,Z1539,Z1539⟩,⟨(R u37 Z1973 37),(R (R Z6884 u6 6) u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2662,(R (R Z6990 u6 6) u70 70),Z2662,Z2662⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z2803 u120 120),(R (R Z7023 u6 6) u70 70),(R u1 Z45 1)⟩,⟨(R (R Z828 u72 72) u112 112),Z3415,(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨(R (R (R Z1817 u103 103) u107 107) u115 115),(R (R Z5503 u120 120) u124 124),(R (R (R Z1817 u103 103) u107 107) u115 115),(R (R (R Z1817 u103 103) u107 107) u115 115)⟩,⟨(R (R u108 (R Z2271 u107 107) 108) u112 112),(R (R Z6913 u6 6) u70 70),(R (R u108 (R Z2271 u107 107) 108) u112 112),(R (R u108 (R Z2271 u107 107) 108) u112 112)⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z2865,Z7789,(R u8 (R u4 Z358 4) 8)⟩,⟨(R u21 Z1099 21),Z3633,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1882 37),(R (R Z5779 u115 115) u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2379 u112 112),(R (R Z6936 u6 6) u70 70),(R Z2379 u112 112),(R Z2379 u112 112)⟩⟩,⟨⟨(R u27 Z528 27),Z3200,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1238,Z3690,Z1238,Z1238⟩,⟨(R u101 Z1934 101),(R u123 (R (R Z6056 u6 6) u70 70) 123),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2579,(R (R Z6974 u6 6) u70 70),Z2579,Z2579⟩⟩,⟨⟨Z700,Z3282,Z700,Z700⟩,⟨Z1652,Z3868,Z1652,Z1652⟩,⟨Z2032,(R (R Z6892 u6 6) u70 70),Z2032,Z2032⟩,⟨Z2667,(R (R Z6995 u6 6) u70 70),Z2667,Z2667⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10225 ok10225)
