import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s20255 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 11678081070) (lf 286727) (lf 286727)) (node (lf 59926672416781) (lf 138550008840236) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832803989) (lf 720652911562194956) (lf 14832803989) (lf 14832803989)) (lf 17249018101)) (node (node (lf 46731190542357) (lf 1144031962425442390) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622741) (lf 139654889193596) (lf 12416622741) (lf 12416622741)) (node (lf 139103322218653) (lf 8117306064141126238228) (lf 139103322218653) (lf 139103322218653)) (lf 141304358969537)) (node (node (lf 14832345243) (lf 9297933718055750565916) (lf 14832345243) (lf 14832345243)) (node (lf 16980123829) (lf 1112519962998456388) (lf 16980123829) (lf 16980123829)) (node (lf 130307766132933) (lf 8117450194722365145136) (lf 130307766132933) (lf 130307766132933)) (lf 3424599)) (node (node (lf 1017911383462019235) (lf 138549069316126) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1468229559387750471) (lf 13153894442) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 138554371768492) (lf 878300893853155356))) (node (node (node (lf 2483134469) (lf 1135006071473012788) (lf 2483134469) (lf 2483134469)) (node (lf 26941189349391) (lf 136351925076026) (lf 26941189349391) (lf 26941189349391)) (node (lf 14967038103) (lf 7305703363693911605260) (lf 14967038103) (lf 14967038103)) (lf 9372081034554964132026)) (node (node (lf 5838675991) (lf 1144039662764933220) (lf 5838675991) (lf 5838675991)) (node (lf 1564851) (lf 1466448) (lf 1564851) (lf 1564851)) (node (lf 140202699612319) (lf 8560009910810986151962) (lf 140202699612319) (lf 140202699612319)) (lf 3211535)) (node (node (lf 86440483642843358226989070) (lf 9150485866255372320796) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362592303) (lf 122055186694156) (lf 4362592303) (lf 4362592303)) (node (lf 108203214755541699262988326) (lf 999920069864292432) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342703)) (node (node (lf 8412526040113757855906) (lf 116559507521576) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1695939) (lf 127556503011396) (lf 1695939) (lf 1695939)) (lf 2056437) (lf 864777999202385950))) (node (node (node (lf 1269899) (lf 1008913531800387648) (lf 1269899) (lf 1269899)) (node (lf 8781505959783715618958) (lf 126457259802696) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711950549) (lf 8191345237617185357836) (lf 16711950549) (lf 16711950549)) (lf 139104664527069)) (node (node (lf 10268893333) (lf 123155503644696) (lf 10268893333) (lf 10268893333)) (node (lf 8120705081) (lf 1112497969007476748) (lf 8120705081) (lf 8120705081)) (node (lf 70925010313249) (lf 8191345248612301635616) (lf 70925010313249) (lf 70925010313249)) (lf 3195179)) (node (node (lf 8191210140627843104910) (lf 9298167905236374257692) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 70922862469153) (lf 84672327663636) (lf 70922862469153) (lf 70922862469153)) (lf 66527500754985) (lf 3441021)) (node (node (lf 15503515783) (lf 7379535393577343860780) (lf 15503515783) (lf 15503515783)) (node (lf 565261) (lf 140752253354076) (lf 565261) (lf 565261)) (lf 8121131093) (lf 954855489308098600))) (node (node (node (lf 3288457229) (lf 1135017070347386952) (lf 3288457229) (lf 3288457229)) (node (lf 864788446912544936) (lf 9298276023513268551766) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16846135515) (lf 8707745986390446866446) (lf 16846135515) (lf 16846135515)) (lf 9408965512754617893054)) (node (node (lf 1286173) (lf 8264898035527627112476) (lf 1286173) (lf 1286173)) (node (lf 11584834533905444192282) (lf 135800424103968) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15772459235) (lf 8707854084876131860516) (lf 15772459235) (lf 15772459235)) (lf 3359035)) (node (node (lf 4362346521) (lf 9297915704756752678942) (lf 4362346521) (lf 4362346521)) (node (lf 9445602264933327044768) (lf 96767761055776) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1117020816129425576) (lf 963853892469833752)) (node (node (lf 8560118009301034123428) (lf 8265096202707324796972) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698602707) (lf 8117234002149041668108) (lf 14698602707) (lf 14698602707)) (lf 16443547829) (lf 954857688331354156)))) (node (node (node (node (lf 1204357) (lf 900818890849321012) (lf 1204357) (lf 1204357)) (node (lf 11879686309) (lf 116559910174766) (lf 11879686309) (lf 11879686309)) (node (lf 121510330671253) (lf 738667307521572876) (lf 121510330671253) (lf 121510330671253)) (lf 16712016057)) (node (node (lf 117108525670547) (lf 15033524320) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 12013699092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1135030266232520860) (lf 8117450179329202356244) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1157564759124410592)) (node (node (lf 14832378013) (lf 95667980976156) (lf 14832378013) (lf 14832378013)) (node (lf 12148121757) (lf 129754385449040) (lf 12148121757) (lf 12148121757)) (node (lf 134706081079461) (lf 1062946276331094064) (lf 134706081079461) (lf 134706081079461)) (lf 3211615)) (node (node (lf 55528894308389) (lf 7379472340983537303592) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 107763951239216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 201218077802542) (lf 954848892238331932))) (node (node (node (lf 11074183301) (lf 864793392365174842) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122137102) (lf 9372080998813587701818) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9076798001593970114710) (lf 8707655913298387664908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020102025499227619436)) (node (node (lf 10268893319) (lf 1144040762276560998) (lf 10268893319) (lf 10268893319)) (node (lf 1564823) (lf 16577708126) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161194654) (lf 8191345245313766752282) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3408153)) (node (node (lf 88521357582479) (lf 8486457122796149047324) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341791) (lf 140746884644876) (lf 4228341791) (lf 4228341791)) (lf 131407143526567) (lf 3252619)) (node (node (lf 8412526040113757855876) (lf 9298122875837170237480) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794243) (lf 120959567364166) (lf 1794243) (lf 1794243)) (lf 2056439) (lf 1008893187278503966))) (node (node (node (lf 85771370446980) (lf 1116999922857476160) (lf 85771370446980) (lf 85771370446980)) (node (lf 3288719405) (lf 139651399532616) (lf 3288719405) (lf 3288719405)) (node (lf 16711852185) (lf 5682263785514463297550) (lf 16711852185) (lf 16711852185)) (lf 9445872513900345131228)) (node (node (lf 12416393365) (lf 8264852999531353325596) (lf 12416393365) (lf 12416393365)) (node (lf 12953526453) (lf 1112518859728715788) (lf 12953526453) (lf 12953526453)) (node (lf 15101321437) (lf 882795691481841700) (lf 15101321437) (lf 15101321437)) (lf 3457325)) (node (node (lf 18144022470681) (lf 9150620974244193681436) (lf 18144022470681) (lf 18144022470681)) (node (lf 96718788228421268019740704) (lf 107762072190996) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 57731139051561) (lf 3383707)) (node (node (lf 10920940892388331929636) (lf 102266124582956) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14966972615) (lf 140753327095916) (lf 14966972615) (lf 14966972615)) (lf 8389566517) (lf 1008913530189774888))) (node (node (node (lf 5436219407) (lf 1008922874092453972) (lf 5436219407) (lf 5436219407)) (node (lf 105564995944616) (lf 136354475212896) (lf 105564995944616) (lf 105564995944616)) (node (lf 14967070875) (lf 1062927584633421838) (lf 14967070875) (lf 14967070875)) (lf 70927023841345)) (node (node (lf 15944730714125) (lf 9150341751067296202780) (lf 15944730714125) (lf 15944730714125)) (node (lf 16845856923) (lf 107764152565802) (lf 16845856923) (lf 16845856923)) (node (lf 8634112179769926238370) (lf 1044931877552914474) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522875)) (node (node (lf 123705863954589) (lf 9150359766565317345310) (lf 123705863954589) (lf 123705863954589)) (node (lf 1859779) (lf 127554087092256) (lf 1859779) (lf 1859779)) (lf 16040960235) (lf 1035935126880305176)) (node (node (lf 32438747504683) (lf 9298113870836938735660) (lf 32438747504683) (lf 32438747504683)) (node (lf 1744981) (lf 693631311247785996) (lf 1744981) (lf 1744981)) (lf 974951) (lf 1008913530458210348)))) (node (node (node (node (lf 1335431) (lf 1008905281906409524) (lf 1335431) (lf 1335431)) (node (lf 15906250925) (lf 138550143057966) (lf 15906250925) (lf 15906250925)) (node (lf 12618104422856248672326) (lf 8117306059743079727116) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 8389615675)) (node (node (lf 6641530511650192507012) (lf 1135030264486920288) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516135) (lf 16577232932) (lf 516135) (lf 516135)) (node (lf 69825498701911) (lf 8191345242015231868948) (lf 69825498701911) (lf 69825498701911)) (lf 3219847)) (node (node (lf 14832345229) (lf 8264979100320919928860) (lf 14832345229) (lf 14832345229)) (node (lf 864793395117523100) (lf 87970325725196) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 9003074085041039229092) (lf 990899676335702084) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440993)) (node (node (lf 125906229436579) (lf 102265856147496) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259987013) (lf 127555160834096) (lf 57729259987013) (lf 57729259987013)) (lf 1144045712696983726) (lf 1026906486276390940))) (node (node (node (lf 4764852231) (lf 12483387450) (lf 4764852231) (lf 4764852231)) (node (lf 131404458762415) (lf 9298113886230101524552) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150809) (lf 8117450174931155845132) (lf 14430150809) (lf 14430150809)) (lf 139105067180253)) (node (node (lf 14429708439) (lf 16913031292) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361316282518) (lf 806225706555179020) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690051153) (lf 1062937480237760544) (lf 53332690051153) (lf 53332690051153)) (lf 3244315)) (node (node (lf 122608365609119) (lf 8265105201110486532124) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575599) (lf 96766553096206) (lf 12953575599) (lf 12953575599)) (lf 9076843046387410583718) (lf 3449251)) (node (node (lf 11342766243) (lf 125355600674856) (lf 11342766243) (lf 11342766243)) (node (lf 1925259) (lf 15570108496) (lf 1925259) (lf 1925259)) (lf 2056371) (lf 1144001176099864606))) (node (node (node (lf 3154370575) (lf 1144021520621748288) (lf 3154370575) (lf 3154370575)) (node (lf 3288703017) (lf 9298185950421209350228) (lf 3288703017) (lf 3288703017)) (node (lf 16711753881) (lf 720654011073822734) (lf 16711753881) (lf 16711753881)) (lf 115457138711704186634616894)) (node (node (lf 32437673631771) (lf 9371657643955939688476) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526441) (lf 1112479277846396948) (lf 12953526441) (lf 12953526441)) (node (lf 17248821469) (lf 8117360116132747804708) (lf 17248821469) (lf 17248821469)) (lf 3424565)) (node (node (lf 35736342749209) (lf 139648446742556) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691323553) (lf 127553281785876) (lf 106115691323553) (lf 106115691323553)) (lf 128108608659625) (lf 878294296514854936)) (node (node (lf 97318121824421) (lf 7822320301741961707564) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972559) (lf 7305550241306580729868) (lf 14966972559) (lf 14966972559)) (lf 16980582645) (lf 1116999921246863400))) (node (node (node (lf 5436219425) (lf 14228676692) (lf 5436219425) (lf 5436219425)) (node (lf 1532083) (lf 9372081019704308629600) (lf 1532083) (lf 1532083)) (node (lf 1810525) (lf 693635711844433940) (lf 1810525) (lf 1810525)) (lf 70926889590881)) (node (node (lf 51129505521685) (lf 6862963500321660567580) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953542813) (lf 135801497845808) (lf 12953542813) (lf 12953542813)) (node (lf 57731139018789) (lf 1044942872669356074) (lf 57731139018789) (lf 57731139018789)) (lf 3547567)) (node (node (lf 123708011454621) (lf 9297996769550045495326) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026937276696404162) (lf 11006197796) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1941613) (lf 1135014318682636312)) (node (node (lf 26941055131685) (lf 9371909854331165917228) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308434414017740820) (lf 693631313797922828) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2023655) (lf 1144021519279570988)))) (node (node (node (node (lf 1597579) (lf 1035926879670681652) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 9298122885732774887482) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967038163) (lf 990868890009813004) (lf 14967038163) (lf 14967038163)) (lf 16980599003)) (node (node (lf 7822230220957683957892) (lf 15302418532) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564857) (lf 16577331248) (lf 1564857) (lf 1564857)) (node (lf 1576329145255452702) (lf 7231844337501482516506) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 3482023)) (node (node (lf 52229017165851) (lf 7822320292945868685340) (lf 52229017165851) (lf 52229017165851)) (node (lf 1135009372759752860) (lf 107761535320076) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 9003074085041038983332) (lf 8781695121958818873412) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211631)) (node (node (lf 125906229469349) (lf 8486403086197690269736) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147973) (lf 108864805060676) (lf 128106595147973) (lf 128106595147973)) (lf 9372022478413690945710) (lf 1135014318951071772))) (node (node (node (lf 13355901063) (lf 900827140743299136) (lf 13355901063) (lf 13355901063)) (node (lf 855780697969049742) (lf 9298167929425630068808) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16711868617) (lf 8560181039900245147660) (lf 16711868617) (lf 16711868617)) (lf 17249050869)) (node (node (lf 1261038683667218452) (lf 1144050657881211000) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 3825639449) (lf 135799081615372) (lf 3825639449) (lf 3825639449)) (node (lf 53332689952801) (lf 8707745996286051516448) (lf 53332689952801) (lf 53332689952801)) (lf 3440927)) (node (node (lf 122608365592719) (lf 8412724189696705167388) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 120955809267726) (lf 12819226783) (lf 12819226783)) (lf 66527500755045) (lf 3219847)) (node (node (lf 11745419427) (lf 138549740404776) (lf 11745419427) (lf 11745419427)) (node (lf 893009) (lf 122060555403356) (lf 893009) (lf 893009)) (lf 9224480056518695862450) (lf 878300894658461736))) (node (node (node (lf 927837190347636870) (lf 1026930675532202056) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 106114751783085) (lf 139652204838996) (lf 106114751783085) (lf 106114751783085)) (node (lf 1117010369560772760) (lf 8707655914397899292686) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 9445881521099734106334)) (node (node (lf 6862900449933387776138) (lf 7084306414808068325404) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622825) (lf 1112510064172433428) (lf 16711622825) (lf 16711622825)) (node (lf 1153045214564941984) (lf 8707745998485074772004) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359031)) (node (node (lf 35736342732825) (lf 6346436652957855711262) (lf 35736342732825) (lf 35736342732825)) (node (lf 17248559281) (lf 10335420442) (lf 17248559281) (lf 17248559281)) (lf 136904835899593) (lf 864774700667502616)) (node (node (lf 128104984289445) (lf 8486403088396713525292) (lf 128104984289445) (lf 128104984289445)) (node (lf 5839167571) (lf 6051198665889813790732) (lf 5839167571) (lf 5839167571)) (lf 16980549861) (lf 878300894926897196))) (node (node (node (lf 14161240211) (lf 1144030866671910996) (lf 14161240211) (lf 14161240211)) (node (lf 11363716797751741530148) (lf 136354877866086) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725718556701) (lf 7231844334202947633172) (lf 68725718556701) (lf 68725718556701)) (lf 141304359002361)) (node (node (lf 121506840682651) (lf 8264916049926136627228) (lf 121506840682651) (lf 121506840682651)) (node (lf 16980074669) (lf 1112516664463523908) (lf 16980074669) (lf 16980074669)) (node (lf 130307497681093) (lf 1062970465587003434) (lf 130307497681093) (lf 130307497681093)) (lf 3490133)) (node (node (lf 1008911880453062808) (lf 9298167906335885885470) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1026937276495052932) (lf 120957285662756) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 138554371817700) (lf 774704907143184412)) (node (node (lf 59926403964965) (lf 9371954890327439704108) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510330785989) (lf 6051252709085342334988) (lf 121510330785989) (lf 121510330785989)) (lf 113643749955258445950943288) (lf 900827139535339566))))) (node (node (node (node (node (lf 1161947396767268868) (lf 13087653934) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 59926403915789) (lf 139649520484396) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443416773) (lf 8117288045344570212364) (lf 16443416773) (lf 16443416773)) (lf 16712114409)) (node (node (lf 46732801155093) (lf 1144031966183538774) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148056213) (lf 12013633548) (lf 12148056213) (lf 12148056213)) (node (lf 139103053717661) (lf 8560027921910960783380) (lf 139103053717661) (lf 139103053717661)) (lf 141304358772929)) (node (node (lf 10805813397) (lf 9371720694350722990108) (lf 10805813397) (lf 10805813397)) (node (lf 12953428125) (lf 108863664291910) (lf 12953428125) (lf 12953428125)) (node (lf 130307766132901) (lf 8707746005082144538672) (lf 130307766132901) (lf 130307766132901)) (lf 3473751)) (node (node (lf 1351717) (lf 9298275992726942973982) (lf 1351717) (lf 1351717)) (node (lf 127007083520135) (lf 655402) (lf 127007083520135) (lf 127007083520135)) (lf 1957999) (lf 878304192388087836))) (node (node (node (lf 10000375941) (lf 1135014320561684532) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060971) (lf 138550948364346) (lf 61026184060971) (lf 61026184060971)) (node (lf 14430036119) (lf 8117360102938608271372) (lf 14430036119) (lf 14430036119)) (lf 2072701)) (node (node (lf 5838725143) (lf 15436177510) (lf 5838725143) (lf 5838725143)) (node (lf 1466535) (lf 2023504) (lf 1466535) (lf 1466535)) (node (lf 140202699579551) (lf 792718200034115610) (lf 140202699579551) (lf 140202699579551)) (lf 3260687)) (node (node (lf 86441664369572614550798358) (lf 9298059818845317169180) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592287) (lf 127552744914956) (lf 4362592287) (lf 4362592287)) (node (lf 131407277777123) (lf 1153042459476590672) (lf 131407277777123) (lf 131407277777123)) (lf 3482023)) (node (node (lf 8412490009117514285188) (lf 9298113868637915480104) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794255) (lf 129755526299716) (lf 1794255) (lf 1794255)) (lf 2007267) (lf 900806796221415454))) (node (node (node (lf 1155085) (lf 1026926277485690944) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 9150620998433449492552) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101239449) (lf 8707854071681992327180) (lf 15101239449) (lf 15101239449)) (lf 16980549869)) (node (node (lf 10805780631) (lf 6198817663272125448220) (lf 10805780631) (lf 10805780631)) (node (lf 3825541145) (lf 98415686582284) (lf 3825541145) (lf 3825541145)) (node (lf 70925010214945) (lf 9445723845626832846880) (lf 70925010214945) (lf 70925010214945)) (lf 3309867)) (node (node (lf 8191210140627843072142) (lf 9371954881531346681884) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11806208975238511067168) (lf 87970862596116) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 57731273269289) (lf 3506557)) (node (node (lf 1384489) (lf 7822257251347178405932) (lf 1384489) (lf 1384489)) (node (lf 893021) (lf 129757271130206) (lf 893021) (lf 893021)) (lf 8121131061) (lf 963862688562855976))) (node (node (node (lf 5435940877) (lf 1144024265844047944) (lf 5435940877) (lf 5435940877)) (node (lf 97318457409704) (lf 9372081014206750490710) (lf 97318457409704) (lf 97318457409704)) (node (lf 14832853147) (lf 8781532962685419290638) (lf 14832853147) (lf 14832853147)) (lf 2105473)) (node (node (lf 18143888236565) (lf 8412471988117571960860) (lf 18143888236565) (lf 18143888236565)) (node (lf 11585104751532957909034) (lf 1112516662047604768) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15369789603) (lf 882802288551657514) (lf 15369789603) (lf 15369789603)) (lf 3391803)) (node (node (lf 6509830169) (lf 7379472335485979164702) (lf 6509830169) (lf 6509830169)) (node (lf 1614019) (lf 107762877497376) (lf 1614019) (lf 1614019)) (lf 1049465172316979368) (lf 1008889888743620632)) (node (node (lf 1044931881915957412) (lf 8412670155297269645356) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14430134419) (lf 8707529812508821061644) (lf 14430134419) (lf 14430134419)) (lf 16443416757) (lf 954870334929666092)))) (node (node (node (node (lf 1335429) (lf 954862086377865268) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 9298113871936450363438) (lf 97318390243469) (lf 97318390243469)) (node (lf 134705007206549) (lf 6493992581253686394892) (lf 134705007206549) (lf 134705007206549)) (lf 9445854497302812360888)) (node (node (lf 99516339658901) (lf 15033983072) (lf 99516339658901) (lf 99516339658901)) (node (lf 516153) (lf 12013797408) (lf 516153) (lf 516153)) (node (lf 1135028616763703452) (lf 8191237155624174780436) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 1157564759124410560)) (node (node (lf 10537312397) (lf 9150368772665060474908) (lf 10537312397) (lf 10537312397)) (node (lf 16980025517) (lf 78074720927756) (lf 16980025517) (lf 16980025517)) (node (lf 130307497435301) (lf 8191345257408394657840) (lf 130307497435301) (lf 130307497435301)) (lf 3277151)) (node (node (lf 55528894341157) (lf 7895981175048344272936) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489704943750) (lf 108863462883376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 201219084509230) (lf 954870333855924252))) (node (node (node (lf 13221666949) (lf 900822189384204346) (lf 13221666949) (lf 13221666949)) (node (lf 97318524477583) (lf 109964048269376) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101255893) (lf 8781442889593360089100) (lf 15101255893) (lf 15101255893)) (lf 14020102025499227619420)) (node (node (lf 10671546515) (lf 16644137080) (lf 10671546515) (lf 10671546515)) (node (lf 2023615) (lf 15839158380) (lf 2023615) (lf 2023615)) (node (lf 9371954918371161129118) (lf 8707854079378573721626) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3473689)) (node (node (lf 122606352326807) (lf 116558702215196) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341883) (lf 87970459942926) (lf 8523341883) (lf 8523341883)) (lf 131407143297191) (lf 3375481)) (node (node (lf 1368103) (lf 123156577386536) (lf 1368103) (lf 1368103)) (node (lf 1925315) (lf 127556637229126) (lf 1925315) (lf 1925315)) (lf 2023651) (lf 10604339230))) (node (node (node (lf 94567463469188) (lf 1135012668542779456) (lf 94567463469188) (lf 94567463469188)) (node (lf 35737416622121) (lf 8412724220483030745172) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711950537) (lf 5903624714399380570126) (lf 16711950537) (lf 16711950537)) (lf 2089087)) (node (node (lf 12416458905) (lf 86871887822876) (lf 12416458905) (lf 12416458905)) (node (lf 12416622761) (lf 1112496869630050318) (lf 12416622761) (lf 12416622761)) (node (lf 123710025212065) (lf 990882084149346340) (lf 123710025212065) (lf 123710025212065)) (lf 3440943)) (node (node (lf 2214846493) (lf 9298194926834138529820) (lf 2214846493) (lf 2214846493)) (node (lf 12953575601) (lf 108861583835156) (lf 12953575601) (lf 12953575601)) (lf 66527500509225) (lf 3539327)) (node (node (lf 10920940896786378440740) (lf 9150422824656682041388) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 16040714439) (lf 5682236762817187397644) (lf 16040714439) (lf 16040714439)) (lf 7852564565) (lf 1026927928699289640))) (node (node (node (lf 3288604685) (lf 1008922877850550356) (lf 3288604685) (lf 3288604685)) (node (lf 434227) (lf 138553498501216) (lf 434227) (lf 434227)) (node (lf 14698569883) (lf 5903651739295679725588) (lf 14698569883) (lf 14698569883)) (lf 70927023808609)) (node (node (lf 51129237069845) (lf 9297915703657241051164) (lf 51129237069845) (lf 51129237069845)) (node (lf 1126004372998078618) (lf 135802839924778) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 57731139264581) (lf 1062946276330831914) (lf 57731139264581) (lf 57731139264581)) (lf 3350935)) (node (node (lf 106113677910169) (lf 9297933719155262193694) (lf 106113677910169) (lf 106113677910169)) (node (lf 1613893) (lf 129753110380576) (lf 1613893) (lf 1613893)) (lf 15906726115) (lf 10201686040)) (node (node (lf 1342097980676988962) (lf 8265105209906579554348) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 51132995510293) (lf 6493947545257412608012) (lf 51132995510293) (lf 51132995510293)) (lf 974935) (lf 1026927928967725100)))) (node (node (node (node (lf 1597575) (lf 1008913530995081268) (lf 1597575) (lf 1597575)) (node (lf 130304007577741) (lf 123157382692916) (lf 130304007577741) (lf 130304007577741)) (node (lf 12618104422856248672278) (lf 8707601870102859120652) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8523833403)) (node (node (lf 7822122132367603810436) (lf 1144037459983581280) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 319511) (lf 1466410) (lf 319511) (lf 319511)) (node (lf 53332690001951) (lf 8560280123490093989908) (lf 53332690001951) (lf 53332690001951)) (lf 3227907)) (node (node (lf 8117288054694580748428) (lf 102265050841116) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1135012671697354924) (lf 90169349013516) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 8707908163813707907236) (lf 1062957271447371844) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3490145)) (node (node (lf 99517413531813) (lf 9150422822457658785832) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874311) (lf 129754184122416) (lf 57729796874311) (lf 57729796874311)) (lf 1076488969238724782) (lf 10470121500))) (node (node (node (lf 10134610055) (lf 13087752250) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221903) (lf 117661166649416) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101255881) (lf 8191237151226128269324) (lf 15101255881) (lf 15101255881)) (lf 16980599021)) (node (node (lf 14429642887) (lf 17046790270) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 1112470481216372748) (lf 1515577) (lf 1515577)) (node (lf 70925010329693) (lf 792721500716531744) (lf 70925010329693) (lf 70925010329693)) (lf 3277083)) (node (node (lf 87421577519247) (lf 117658213859356) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575583) (lf 107761669537806) (lf 12953575583) (lf 12953575583)) (lf 9076870068535266164902) (lf 3473785)) (node (node (lf 11745435815) (lf 9150611973642008690728) (lf 11745435815) (lf 11745435815)) (node (lf 1053962173398139018) (lf 15838576720) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 1859795) (lf 774711504212951080))) (node (node (node (lf 1215997190170861574) (lf 954873081494143048) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4362477613) (lf 126458065109076) (lf 4362477613) (lf 4362477613)) (node (lf 1117015867253227720) (lf 882783596853936142) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 141304358985967)) (node (node (lf 1270031589472165906) (lf 6346436651858344083484) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12953526425) (lf 882803943187972116) (lf 12953526425) (lf 12953526425)) (node (lf 15101304993) (lf 8707655926492527198244) (lf 15101304993) (lf 15101304993)) (lf 3473717)) (node (node (lf 53328528793625) (lf 9298275991627431346204) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953526449) (lf 87971265249306) (lf 12953526449) (lf 12953526449)) (lf 136904835915977) (lf 774702708119928856)) (node (node (lf 128104447402149) (lf 7896107278036934131756) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040714383) (lf 8707502790911056789516) (lf 16040714383) (lf 16040714383)) (lf 16712114405) (lf 1144006673658003496))) (node (node (node (lf 1812111379) (lf 1135023663659057236) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 126459138850916) (lf 1466531) (lf 1466531)) (node (lf 68725987057749) (lf 8117261028144852451348) (lf 68725987057749) (lf 68725987057749)) (lf 70926889590849)) (node (node (lf 51129505521677) (lf 7379472334386467536924) (lf 51129505521677) (lf 51129505521677)) (node (lf 16980123835) (lf 1112497972765573188) (lf 16980123835) (lf 16980123835)) (node (lf 59930162274341) (lf 1062957271447273514) (lf 59930162274341) (lf 59930162274341)) (lf 3293511)) (node (node (lf 123708011454617) (lf 9298059819944828796958) (lf 123708011454617) (lf 123708011454617)) (node (lf 954873085387358340) (lf 96768029491236) (lf 954873085387358340) (lf 954873085387358340)) (lf 68726792429613) (lf 1144021517937393688)) (node (node (lf 26941055131661) (lf 8412724198492798189612) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832804051) (lf 8117261023746805940236) (lf 14832804051) (lf 14832804051)) (lf 2023639) (lf 810743599766863918)))) (node (node (node (node (lf 1597587) (lf 12080734260) (lf 1597587) (lf 1597587)) (node (lf 15906218125) (lf 9298185936127558189114) (lf 15906218125) (lf 15906218125)) (node (lf 14430134471) (lf 1062926485121482764) (lf 14430134471) (lf 14430134471)) (lf 17114816747)) (node (node (lf 7822230220957885309060) (lf 1117018065000661092) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515687) (lf 13154803780) (lf 1515687) (lf 1515687)) (node (lf 140202833862871) (lf 7305631313796454940698) (lf 140202833862871) (lf 140202833862871)) (lf 3514795)) (node (node (lf 52229017165839) (lf 8265042150715703230492) (lf 52229017165839) (lf 52229017165839)) (node (lf 1135012671294636188) (lf 108861046964236) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 1892455) (lf 990900775847329862) (lf 1892455) (lf 1892455)) (lf 3260783)) (node (node (lf 125905424130181) (lf 109962437656616) (lf 125905424130181) (lf 125905424130181)) (node (lf 15638012103) (lf 13153992772) (lf 15638012103) (lf 15638012103)) (lf 958547) (lf 756691608145297438))) (node (node (node (lf 13356032135) (lf 954868683447631936) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176731410598) (lf 8486529204579442917448) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430052505) (lf 9445624755439914237964) (lf 14430052505) (lf 14430052505)) (lf 141304224653533)) (node (node (lf 1261038684137005078) (lf 1144052853146370172) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8120639541) (lf 1112485874379390988) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329633) (lf 990879885126402080) (lf 70925010329633) (lf 70925010329633)) (lf 3490079)) (node (node (lf 7010483411371519295630) (lf 8486511165991677591580) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325167) (lf 127552879132686) (lf 17114325167) (lf 17114325167)) (lf 57731273498697) (lf 3375485)) (node (node (lf 15503515811) (lf 139649252048936) (lf 15503515811) (lf 15503515811)) (node (lf 663565) (lf 127558113624156) (lf 663565) (lf 663565)) (lf 2007157) (lf 864783496760524840))) (node (node (node (lf 927837191354310794) (lf 13422911560) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 106114751783081) (lf 123159664394326) (lf 106114751783081) (lf 106114751783081)) (node (lf 1117015867253129368) (lf 8781442890692871716878) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 9445881521099734106302)) (node (node (lf 8043492070650799079562) (lf 7379454319987958022172) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622809) (lf 882803943590625306) (lf 16711622809) (lf 16711622809)) (node (lf 1859683) (lf 8781532974780047196196) (lf 1859683) (lf 1859683)) (lf 3424567)) (node (node (lf 53328528777241) (lf 8264898036627138740254) (lf 53328528777241) (lf 53328528777241)) (node (lf 17248559265) (lf 120956614574106) (lf 17248559265) (lf 17248559265)) (lf 136904835899561) (lf 900803497686532120)) (node (node (lf 128105521160357) (lf 109962706092076) (lf 128105521160357) (lf 128105521160357)) (node (lf 14430150867) (lf 666609713483513868) (lf 14430150867) (lf 14430150867)) (lf 16980549845) (lf 864785695783780396))) (node (node (node (lf 7748434236364146507923) (lf 1008923973604081750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716797751741530132) (lf 138553901154406) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 139103322218715) (lf 8117288049742616723476) (lf 139103322218715) (lf 139103322218715)) (lf 141304359002337)) (node (node (lf 10537361557) (lf 8412490002516081475612) (lf 10537361557) (lf 10537361557)) (node (lf 16980074653) (lf 1062957276212330564) (lf 16980074653) (lf 16980074653)) (node (lf 130307497681061) (lf 1153049056546455594) (lf 130307497681061) (lf 130307497681061)) (lf 3539285)) (node (node (lf 2885984291) (lf 9298185920734395400222) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 127554355527716) (lf 1630279) (lf 1630279)) (lf 130307833233580) (lf 878296495806578716)) (node (node (lf 59926403964941) (lf 9150611975841031946284) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510330785941) (lf 720652909012058124) (lf 121510330785941) (lf 121510330785941)) (lf 13872528070710259515448) (lf 954858787842981934))))) (node (node (node (node (node (lf 1106053) (lf 1116999921649516590) (lf 1106053) (lf 1106053)) (node (lf 11068532859376786292772) (lf 9297996778346138517550) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295802005) (lf 8191075021639542636556) (lf 14295802005) (lf 14295802005)) (lf 16712114361)) (node (node (lf 46732801187861) (lf 1026943869671735392) (lf 46732801187861) (lf 46732801187861)) (node (lf 16443154597) (lf 16577036300) (lf 16443154597) (lf 16443154597)) (node (lf 1135030266232520916) (lf 882786895388819476) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304224751841)) (node (node (lf 10805813389) (lf 7822203199355556839452) (lf 10805813389) (lf 10805813389)) (node (lf 16980123821) (lf 135802974240838) (lf 16980123821) (lf 16980123821)) (node (lf 128108474179749) (lf 8781532981377116962864) (lf 128108474179749) (lf 128108474179749)) (lf 3490135)) (node (node (lf 29140078370853) (lf 9372080983420424912926) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489772093634) (lf 15838576682) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 69826438291503) (lf 864776899690758172))) (node (node (node (lf 11074117765) (lf 1144013270727770164) (lf 11074117765) (lf 11074117765)) (node (lf 61026184060943) (lf 139650460008506) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976631495) (lf 8191147079233580695564) (lf 122609976631495) (lf 122609976631495)) (lf 70926889607261)) (node (node (lf 10268893331) (lf 15436636262) (lf 10268893331) (lf 10268893331)) (node (lf 1466519) (lf 14765416540) (lf 1466519) (lf 1466519)) (node (lf 9371954918371161194702) (lf 7231916395095520575514) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3293455)) (node (node (lf 88521357615247) (lf 8265096193911231774748) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523358271) (lf 129751768203276) (lf 8523358271) (lf 8523358271)) (node (lf 131407277777095) (lf 1153043558988234832) (lf 131407277777095) (lf 131407277777095)) (lf 3359091)) (node (node (lf 8412526037914533249156) (lf 8265105207707556298792) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925327) (lf 140750642741316) (lf 1925327) (lf 1925327)) (lf 2007251) (lf 954849991749959710))) (node (node (node (lf 3020136461) (lf 12886040640) (lf 3020136461) (lf 3020136461)) (node (lf 1450033) (lf 136352864600136) (lf 1450033) (lf 1450033)) (node (lf 16711852233) (lf 9445723834631716569100) (lf 16711852233) (lf 16711852233)) (lf 16980549853)) (node (node (lf 101715631349909) (lf 6346391615862070296604) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120639529) (lf 135799081926668) (lf 8120639529) (lf 8120639529)) (node (lf 12987084341976450596896) (lf 9445732852826087604256) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3326251)) (node (node (lf 8191210140077751713934) (lf 9298185919634883772444) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664705568816) (lf 90169885884436) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 66527500738633) (lf 3539325)) (node (node (lf 57727649128485) (lf 8264979109117012951084) (lf 57727649128485) (lf 57727649128485)) (node (lf 761869) (lf 140752387571806) (lf 761869) (lf 761869)) (lf 8389566565) (lf 963877533915988008))) (node (node (node (lf 3288604687) (lf 1144024269602144328) (lf 3288604687) (lf 3288604687)) (node (lf 105564995961004) (lf 9298185957018279116896) (lf 105564995961004) (lf 105564995961004)) (node (lf 14967070931) (lf 891790796914212878) (lf 14967070931) (lf 14967070931)) (lf 70927023841401)) (node (node (lf 18143888236557) (lf 8486258964412544385052) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751532957909018) (lf 882803944261713956) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15772475619) (lf 990888681219162154) (lf 15772475619) (lf 15772475619)) (lf 3440955)) (node (node (lf 53330676293657) (lf 7895981169550786134046) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630403) (lf 10738073632) (lf 1630403) (lf 1630403)) (lf 1117020816129196200) (lf 1008913529116033048)) (node (node (lf 1044936280432255142) (lf 116559775957036) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14698569875) (lf 9445399575458545303564) (lf 14698569875) (lf 14698569875)) (lf 991351) (lf 963864887586111532)))) (node (node (node (node (lf 1597573) (lf 954870335466537012) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 9298122879135705120814) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002017000365523092) (lf 7231862344203410636812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056315)) (node (node (lf 99516071190661) (lf 1117015865977405536) (lf 99516071190661) (lf 99516071190661)) (node (lf 466983) (lf 16577200160) (lf 466983) (lf 466983)) (node (lf 1135030266232471708) (lf 8707745989688981749780) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 1157564758855778496)) (node (node (lf 121506572181645) (lf 9297942725255005323292) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980025501) (lf 81373255860236) (lf 16980025501) (lf 16980025501)) (node (lf 134705543946405) (lf 8707854091473201627184) (lf 134705543946405) (lf 134705543946405)) (lf 3293535)) (node (node (lf 99517145063587) (lf 8264916056523206393896) (lf 99517145063587) (lf 99517145063587)) (node (lf 1646665) (lf 11811815472) (lf 1646665) (lf 1646665)) (lf 140203773452463) (lf 1008892087766876188))) (node (node (node (lf 13221798021) (lf 954865384912748602) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221927) (lf 123158187999296) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150857) (lf 9445525676248111906828) (lf 14430150857) (lf 14430150857)) (lf 14020088513050675347548)) (node (node (lf 14429642899) (lf 16644595832) (lf 14429642899) (lf 14429642899)) (node (lf 1368215) (lf 16577822828) (lf 1368215) (lf 1368215)) (node (lf 9371954918370892693662) (lf 738678302637850656) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3490073)) (node (node (lf 105014166282383) (lf 9150539909450900865052) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228243487) (lf 90169483231246) (lf 4228243487) (lf 4228243487)) (lf 9076870068535266394310) (lf 3408249)) (node (node (lf 3154452519) (lf 9298167911833444024360) (lf 3154452519) (lf 3154452519)) (node (lf 1925339) (lf 14764703824) (lf 1925339) (lf 1925339)) (lf 2056419) (lf 13087522846))) (node (node (node (lf 94568470126730) (lf 1135014321366990912) (lf 94568470126730) (lf 94568470126730)) (node (lf 3288719401) (lf 123159530176596) (lf 3288719401) (lf 3288719401)) (node (lf 15101141145) (lf 8117234003248553295886) (lf 15101141145) (lf 15101141145)) (lf 70927023726687)) (node (node (lf 828750302635278484) (lf 9150296715071022415900) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416622745) (lf 1112497969141694478) (lf 12416622745) (lf 12416622745)) (node (lf 17248821471) (lf 1062939679261016100) (lf 17248821471) (lf 17248821471)) (lf 3375413)) (node (node (lf 35736342749213) (lf 136349911810076) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575585) (lf 9932767252) (lf 12953575585) (lf 12953575585)) (lf 136904835916005) (lf 878287699444989976)) (node (node (lf 10920940896786848227366) (lf 9297996777246626889772) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 13893165199) (lf 5903597691702104670220) (lf 13893165199) (lf 13893165199)) (lf 7852564533) (lf 11275427880))) (node (node (node (lf 5436088333) (lf 1026937272601968724) (lf 5436088333) (lf 5436088333)) (node (lf 483379) (lf 139653010145376) (lf 483379) (lf 483379)) (node (lf 16846119067) (lf 6051225691885624573972) (lf 16846119067) (lf 16846119067)) (lf 70927023808577)) (node (node (lf 51129237069837) (lf 9371702679952213475356) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953542837) (lf 882803945067020336) (lf 12953542837) (lf 12953542837)) (node (lf 59930430971973) (lf 1071953475719790634) (lf 59930430971973) (lf 59930430971973)) (lf 3440961)) (node (node (lf 123708011454623) (lf 9371720695450234617886) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042054213) (lf 130852622024736) (lf 55531042054213) (lf 55531042054213)) (lf 16846266603) (lf 13087473688)) (node (node (lf 1342104577880981547) (lf 9150548925446248644652) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 12544308438262509879364) (lf 7231817308207136849932) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2040055) (lf 11543863340)))) (node (node (node (node (lf 1204363) (lf 1026919680415924276) (lf 1204363) (lf 1204363)) (node (lf 11611185293) (lf 9298059835337991585850) (lf 11611185293) (lf 11611185293)) (node (lf 12618104419007622332438) (lf 792710503452721164) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114833147)) (node (node (lf 7822230220957885309074) (lf 1144037463741677664) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123072213014) (lf 2023466) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701855) (lf 8707854076080038838292) (lf 69825498701855) (lf 69825498701855)) (lf 3318163)) (node (node (lf 1302559) (lf 9150422815860589019164) (lf 1302559) (lf 1302559)) (node (lf 1135012671697354908) (lf 9395585036) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 9003056068993060733092) (lf 8191345268403510935620) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3514795)) (node (node (lf 125905692598437) (lf 9297996775047603634216) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874309) (lf 130853695766576) (lf 57729796874309) (lf 57729796874309)) (lf 1144045712696787118) (lf 13087506460))) (node (node (node (lf 11208351879) (lf 1144021520219095098) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 9298122893429356281928) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711950551) (lf 8707745985290935238668) (lf 16711950551) (lf 16711950551)) (lf 16980599005)) (node (node (lf 7895918115861830975622) (lf 17047249022) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 1112477078286237708) (lf 4362543157) (lf 4362543157)) (node (lf 53332690051105) (lf 8781442900588476366880) (lf 53332690051105) (lf 53332690051105)) (lf 3293467)) (node (node (lf 105014032031887) (lf 9298122869240100470812) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114341567) (lf 108861181181966) (lf 17114341567) (lf 17114341567)) (lf 9076870067985174806694) (lf 3506553)) (node (node (lf 11342766215) (lf 9150620980841263448104) (lf 11342766215) (lf 11342766215)) (node (lf 663621) (lf 15972810832) (lf 663621) (lf 663621)) (lf 1859763) (lf 878296496611885096))) (node (node (node (lf 783713206178758790) (lf 963880280748900424) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362477609) (lf 136353669906516) (lf 4362477609) (lf 4362477609)) (node (lf 1008923978503880856) (lf 7231916388498450808846) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 140204578824415)) (node (node (lf 87421711769747) (lf 6420223628153316507676) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711688377) (lf 1112496870032703508) (lf 16711688377) (lf 16711688377)) (node (lf 141302345474209) (lf 8117450188125295378468) (lf 141302345474209) (lf 141302345474209)) (lf 3506485)) (node (node (lf 4362346527) (lf 9372062967922403770396) (lf 4362346527) (lf 4362346527)) (node (lf 12953526433) (lf 96767358402586) (lf 12953526433) (lf 12953526433)) (lf 136904835915945) (lf 810731505138958360)) (node (node (lf 128104984289447) (lf 8265042159511796252716) (lf 128104984289447) (lf 128104984289447)) (node (lf 6510223433) (lf 5682263784414951669772) (lf 6510223433) (lf 6510223433)) (lf 16712114389) (lf 1144021519011135528))) (node (node (node (lf 10403094675) (lf 1135023667417153620) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 9150621013826612281444) (lf 1466515) (lf 1466515)) (node (lf 53332555767837) (lf 6051252713483388846100) (lf 53332555767837) (lf 53332555767837)) (lf 70926889394241)) (node (node (lf 51129237020685) (lf 7822194192156302082076) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980074677) (lf 107764152664132) (lf 16980074677) (lf 16980074677)) (node (lf 130307766132963) (lf 1071964470836232234) (lf 130307766132963) (lf 130307766132963)) (lf 3375445)) (node (node (lf 864779649745649816) (lf 116558836432926) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1026930679425286276) (lf 107763145932836) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 139104127639781) (lf 711654512359882780)) (node (node (lf 59926672416811) (lf 9150593961442522431532) (lf 59926672416811) (lf 59926672416811)) (node (lf 14295916741) (lf 8191048000041778364428) (lf 14295916741) (lf 14295916741)) (lf 2039929) (lf 878304193596047406)))) (node (node (node (node (lf 1597603) (lf 13087703092) (lf 1597603) (lf 1597603)) (node (lf 1062946280693858444) (lf 126456320278586) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134423) (lf 1152998479011069964) (lf 14430134423) (lf 14430134423)) (lf 17114816731)) (node (node (lf 1237015) (lf 1135032459752079460) (lf 1237015) (lf 1237015)) (node (lf 1515671) (lf 16577495108) (lf 1515671) (lf 1515671)) (node (lf 140202833862815) (lf 720660608143589402) (lf 140202833862815) (lf 140202833862815)) (lf 3547567)) (node (node (lf 52228882915351) (lf 8486403079600620503068) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564735) (lf 9395896332) (lf 1564735) (lf 1564735)) (node (lf 61029942616135) (lf 1044943972181082182) (lf 61029942616135) (lf 61029942616135)) (lf 3285391)) (node (node (lf 125906229436549) (lf 9150485872852442087464) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638012101) (lf 120959433146436) (lf 15638012101) (lf 15638012101)) (lf 1007699) (lf 810734803673841694))) (node (node (node (lf 1155211) (lf 963875882702389312) (lf 1155211) (lf 1155211)) (node (lf 1071953480082833550) (lf 125357748158536) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16711868569) (lf 990868890010124300) (lf 16711868569) (lf 16711868569)) (lf 17249050861)) (node (node (lf 1261038684137005076) (lf 1144052856904466556) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 4362543145) (lf 882803942651101196) (lf 4362543145) (lf 4362543145)) (node (lf 70925010313297) (lf 999887084515360800) (lf 70925010313297) (lf 70925010313297)) (lf 3375401)) (node (node (lf 8191075032088930599054) (lf 123155772080156) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 129751902421006) (lf 17114325151) (lf 17114325151)) (lf 57731273498665) (lf 3391869)) (node (node (lf 11745419399) (lf 8264925065921484406828) (lf 11745419399) (lf 11745419399)) (node (lf 761925) (lf 129757136912476) (lf 761925) (lf 761925)) (lf 8389599349) (lf 878307491728326696))) (node (node (node (lf 7600842271574514024582) (lf 13423370312) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 106114751766697) (lf 9298167937122211463254) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967087323) (lf 882783597659455502) (lf 14967087323) (lf 14967087323)) (lf 9445881521099733975230)) (node (node (lf 8043618172539944263818) (lf 7822176177757792567324) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9150449853405299277976) (lf 1112485875721568288) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6913040483) (lf 990882084149657636) (lf 6913040483) (lf 6913040483)) (lf 3506487)) (node (node (lf 4362346525) (lf 92369580261406) (lf 4362346525) (lf 4362346525)) (node (lf 106115288670369) (lf 90170691190816) (lf 106115288670369) (lf 106115288670369)) (lf 136904835670185) (lf 900827138058944536)) (node (node (lf 128105521225897) (lf 9150485875051465343020) (lf 128105521225897) (lf 128105521225897)) (node (lf 14698586323) (lf 6493920523659648335884) (lf 14698586323) (lf 14698586323)) (lf 16980549813) (lf 878307491996762156))) (node (node (node (lf 1220629) (lf 14362435670) (lf 1220629) (lf 1220629)) (node (lf 93091568007182266614972436) (lf 138555109113976) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103322218709) (lf 8191075026037589147668) (lf 139103322218709) (lf 139103322218709)) (lf 141304359002305)) (node (node (lf 121506572230805) (lf 94568469331996) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953493677) (lf 1112518863486812228) (lf 12953493677) (lf 12953493677)) (node (lf 125909316706469) (lf 7305793455477668479024) (lf 125909316706469) (lf 125909316706469)) (lf 3359063)) (node (node (lf 11208532131) (lf 9298194927933650157598) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 129753378816036) (lf 56630687899719) (lf 56630687899719)) (lf 138554371817644) (lf 878297595318222876)) (node (node (lf 26941055082509) (lf 9298185928430976794668) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832804037) (lf 7231844329804901122060) (lf 14832804037) (lf 14832804037)) (lf 13872496543863466164280) (lf 1008913530592428078))))) (node (node (node (node (node (lf 1138821) (lf 864790093830291508) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786243596) (lf 8265096203806836424750) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 134705007206597) (lf 8707583855704349605900) (lf 134705007206597) (lf 134705007206597)) (lf 17249018089)) (node (node (lf 99516071190675) (lf 1026943873429831776) (lf 99516071190675) (lf 99516071190675)) (node (lf 16443154581) (lf 12013649934) (lf 16443154581) (lf 16443154581)) (node (lf 1008927827197329564) (lf 8117360107336654782484) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 141304224751809)) (node (node (lf 121506840682637) (lf 8264925057125391384604) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980123805) (lf 135805256138832) (lf 16980123805) (lf 16980123805)) (node (lf 134706081079493) (lf 891809488611885104) (lf 134706081079493) (lf 134706081079493)) (lf 3539287)) (node (node (lf 55528357437477) (lf 6862963506918730334248) (lf 55528357437477) (lf 55528357437477)) (node (lf 7896134315035445444742) (lf 15972810794) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 201219084509286) (lf 900805696709787676))) (node (node (node (lf 13221601413) (lf 1144021519816441908) (lf 13221601413) (lf 13221601413)) (node (lf 61026049810447) (lf 9298276008120105762874) (lf 61026049810447) (lf 61026049810447)) (node (lf 118211661586583) (lf 8560081960708442816524) (lf 118211661586583) (lf 118211661586583)) (lf 70926889492573)) (node (node (lf 10671562903) (lf 1135033563021803622) (lf 10671562903) (lf 10671562903)) (node (lf 1564839) (lf 16577691740) (lf 1564839) (lf 1564839)) (node (lf 8265145767599913156766) (lf 999883785980477466) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3375385)) (node (node (lf 122606352326811) (lf 8412670146501176623132) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341807) (lf 130851279847436) (lf 4228341807) (lf 4228341807)) (node (lf 131407143526599) (lf 9445732885811436437596) (lf 131407143526599) (lf 131407143526599)) (lf 3539315)) (node (node (lf 8412526040113556504708) (lf 9150548923247225389096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695883) (lf 13288210502) (lf 1695883) (lf 1695883)) (lf 2007219) (lf 963857191004717086))) (node (node (node (lf 774704907278172292) (lf 13087801408) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941189365801) (lf 138551887888456) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295834777) (lf 9445795892225754628108) (lf 14295834777) (lf 14295834777)) (lf 16980484317)) (node (node (lf 10805780629) (lf 7895918118056491204636) (lf 10805780629) (lf 10805780629)) (node (lf 8120639513) (lf 1112516660705427468) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976316379168) (lf 792723697592254500) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3440941)) (node (node (lf 1318945) (lf 126454307012636) (lf 1318945) (lf 1318945)) (node (lf 11806492703664705568800) (lf 96766955749396) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 66527500738601) (lf 3359103)) (node (node (lf 89464347826477860678582308) (lf 8412553061706957799468) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 892941) (lf 129757942218856) (lf 892941) (lf 892941)) (lf 8389566549) (lf 1008898684836642856))) (node (node (node (lf 5436088335) (lf 963886877818667092) (lf 5436088335) (lf 5436088335)) (node (lf 105564995961000) (lf 126458870415456) (lf 105564995961000) (lf 105564995961000)) (node (lf 16846151899) (lf 9445624756539425865742) (lf 16846151899) (lf 16846151899)) (lf 70927023841377)) (node (node (lf 51129505521691) (lf 92369446043676) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819325083) (lf 1112496871106445348) (lf 12819325083) (lf 12819325083)) (node (lf 15504007331) (lf 999895880608120874) (lf 15504007331) (lf 15504007331)) (lf 3506491)) (node (node (lf 106113677910173) (lf 8264916051025648255006) (lf 106113677910173) (lf 106113677910173)) (node (lf 1728707) (lf 120957017227296) (lf 1728707) (lf 1728707)) (lf 1117020815994978472) (lf 1026904287253135384)) (node (node (lf 1044936280432255140) (lf 9150539918246993887276) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 8043744303020015894674) (lf 5903651734897633214476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1040503) (lf 1008900883859898412)))) (node (node (node (node (lf 1138823) (lf 963869285632622644) (lf 1138823) (lf 1138823)) (node (lf 11879686285) (lf 9298167915131978907694) (lf 11879686285) (lf 11879686285)) (node (lf 1761367) (lf 738667310071709708) (lf 1761367) (lf 1761367)) (lf 8523849851)) (node (node (lf 117110136316053) (lf 1135030260728823904) (lf 117110136316053) (lf 117110136316053)) (node (lf 466967) (lf 12013830180) (lf 466967) (lf 466967)) (node (lf 1826911) (lf 990873288056635412) (lf 1826911) (lf 1826911)) (lf 1157563659344150720)) (node (node (lf 14832345237) (lf 7822257242551085383708) (lf 14832345237) (lf 14832345237)) (node (lf 16979959965) (lf 84671790792716) (lf 16979959965) (lf 16979959965)) (node (lf 9003074085041039229124) (lf 8560181070686570725444) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3318163)) (node (node (lf 125905424130211) (lf 8264979106917989695528) (lf 125905424130211) (lf 125905424130211)) (node (lf 44535120453701) (lf 120958090969136) (lf 44535120453701) (lf 44535120453701)) (lf 1144045712696983758) (lf 1008913529384468508))) (node (node (node (lf 1105927) (lf 1008913531397734458) (lf 1105927) (lf 1105927)) (node (lf 105015240155279) (lf 116561655005256) (lf 105015240155279) (lf 105015240155279)) (node (lf 16711868629) (lf 882782498147827724) (lf 16711868629) (lf 16711868629)) (lf 17249050875)) (node (node (lf 10671546503) (lf 16912572540) (lf 10671546503) (lf 10671546503)) (node (lf 2023591) (lf 15973376110) (lf 2023591) (lf 2023591)) (node (lf 9371950412022486253726) (lf 8707601881097975398432) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3195163)) (node (node (lf 122606352326799) (lf 9298113862040845713436) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341855) (lf 9529802766) (lf 8523341855) (lf 8523341855)) (lf 9076870068535266394278) (lf 3424633)) (node (node (lf 6912548903) (lf 8486529186987256873000) (lf 6912548903) (lf 6912548903)) (node (lf 1794187) (lf 14898937936) (lf 1794187) (lf 1794187)) (lf 2056403) (lf 1134993976845107230))) (node (node (node (lf 1171471) (lf 1144019867797536832) (lf 1171471) (lf 1171471)) (node (lf 4362477615) (lf 9298167936022699835476) (lf 4362477615) (lf 4362477615)) (node (lf 16711950489) (lf 7231844330904412749838) (lf 16711950489) (lf 16711950489)) (lf 115457138711704186634747966)) (node (node (lf 1269787) (lf 9297870667660967264284) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 806234503185203220) (lf 16711622837) (lf 16711622837)) (node (lf 15101321377) (lf 7231916400593078714404) (lf 15101321377) (lf 15101321377)) (lf 3391797)) (node (node (lf 2214846489) (lf 138548935098396) (lf 2214846489) (lf 2214846489)) (node (lf 17248559295) (lf 120956211920916) (lf 17248559295) (lf 17248559295)) (lf 128108608659657) (lf 756688309610414104)) (node (node (lf 10920940896786848227364) (lf 9371783753541599313964) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 16040845519) (lf 7231763265011608305676) (lf 16040845519) (lf 16040845519)) (lf 7852433461) (lf 13087604776))) (node (node (node (lf 5436219405) (lf 14228217940) (lf 5436219405) (lf 5436219405)) (node (lf 1482931) (lf 9298276029010826690656) (lf 1482931) (lf 1482931)) (node (lf 9224371956933029675162) (lf 7231817312605183361044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70927023611969)) (node (node (lf 18143888187405) (lf 6420241642551826022428) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953542829) (lf 1112496871911751728) (lf 12953542829) (lf 12953542829)) (node (lf 59930430971941) (lf 107757508788266) (lf 59930430971941) (lf 59930430971941)) (lf 3522881)) (node (node (lf 123705863938201) (lf 9297942726354516951070) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377215173) (lf 140748226822176) (lf 125908377215173) (lf 125908377215173)) (lf 16846282987) (lf 1134990678310223896)) (node (node (lf 1417261) (lf 9298122878036193493036) (lf 1417261) (lf 1417261)) (node (lf 12544308438262509879316) (lf 7305604284502109274124) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2089207) (lf 13087637548)))) (node (node (node (node (lf 1335435) (lf 1026927929504596020) (lf 1335435) (lf 1335435)) (node (lf 15906218149) (lf 116560715481146) (lf 15906218149) (lf 15906218149)) (node (lf 12618104422856248573974) (lf 882782497342308364) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16980599019)) (node (node (lf 7822230218758660702340) (lf 15301959780) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515699) (lf 12013928496) (lf 1515699) (lf 1515699)) (node (lf 69825364418591) (lf 9445723839029763080212) (lf 69825364418591) (lf 69825364418591)) (lf 3416479)) (node (node (lf 18144022454287) (lf 9297996768450533867548) (lf 18144022454287) (lf 18144022454287)) (node (lf 1135012671697289372) (lf 96766418878476) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 9003074083391570215076) (lf 8707854102468317904964) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359079)) (node (node (lf 99517145063557) (lf 8412616109902717845544) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512069) (lf 140749300564016) (lf 13490512069) (lf 13490512069)) (lf 1144045712428351662) (lf 1134992877333479452))) (node (node (node (lf 13355835527) (lf 900825487919087680) (lf 13355835527) (lf 13355835527)) (node (lf 131404458745999) (lf 123158724870216) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101255833) (lf 891789697402585100) (lf 15101255833) (lf 15101255833)) (lf 141304224719085)) (node (node (lf 10330428900450345598996) (lf 1135043458626453624) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3825639465) (lf 98415686270988) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329681) (lf 8117450185926272122912) (lf 70925010329681) (lf 70925010329681)) (lf 3408159)) (node (node (lf 122606218043535) (lf 9371909845535072895004) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 9530114062) (lf 17114325179) (lf 17114325179)) (lf 1908841) (lf 3539321)) (node (node (lf 15503532199) (lf 136350717116456) (lf 15503532199) (lf 15503532199)) (node (lf 761937) (lf 17180917840) (lf 761937) (lf 761937)) (lf 1728691) (lf 810740301231980584))) (node (node (node (lf 927828394254614662) (lf 1008916277022687304) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 97318524526761) (lf 138552693194836) (lf 97318524526761) (lf 97318524526761)) (node (lf 1117015867253227672) (lf 7305703364793423233038) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 140203773386943)) (node (node (lf 102815008792731) (lf 6862945485923151052828) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416524441) (lf 990890334245060628) (lf 12416524441) (lf 12416524441)) (node (lf 17248821409) (lf 8560172045895129923620) (lf 17248821409) (lf 17248821409)) (lf 3522869)) (node (node (lf 2214830105) (lf 9372080982320913285148) (lf 2214830105) (lf 2214830105)) (node (lf 12953460897) (lf 107762474844186) (lf 12953460897) (lf 12953460897)) (lf 128108608430249) (lf 878300893584719896)) (node (node (lf 101716705222821) (lf 8412616112101741101100) (lf 101716705222821) (lf 101716705222821)) (node (lf 1728595) (lf 5903624713299868942348) (lf 1728595) (lf 1728595)) (lf 16712114357) (lf 810742500255236140))) (node (node (node (lf 14161191059) (lf 1144030862913814612) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 136354743648356) (lf 1482805) (lf 1482805)) (node (lf 68725987057693) (lf 720657307058569236) (lf 68725987057693) (lf 68725987057693)) (lf 70926620958785)) (node (node (lf 10805813403) (lf 7895981168451274506268) (lf 10805813403) (lf 10805813403)) (node (lf 12550774941) (lf 135802840023108) (lf 12550774941) (lf 12550774941)) (node (lf 128108474425541) (lf 120952453726250) (lf 128108474425541) (lf 128108474425541)) (lf 3391829)) (node (node (lf 1008894837821505688) (lf 9298122870339612098590) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8412670170696942895236) (lf 11006509092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104127590573) (lf 756690508633669660)) (node (node (lf 24741897609229) (lf 9298167914032467279916) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916693) (lf 8559982881516640485388) (lf 14295916693) (lf 14295916693)) (lf 13872528070710259515496) (lf 900815592314437678)))) (node (node (node (node (lf 7158066364012550996100) (lf 1116999922052169780) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 9298194943326812946490) (lf 1433647) (lf 1433647)) (node (lf 14967038151) (lf 7231916387398939181068) (lf 14967038151) (lf 14967038151)) (lf 17114816699)) (node (node (lf 2080579607) (lf 1135032463510175844) (lf 2080579607) (lf 2080579607)) (node (lf 2023609) (lf 13289021510) (lf 2023609) (lf 2023609)) (node (lf 140202699612375) (lf 8117288053041151606810) (lf 140202699612375) (lf 140202699612375)) (lf 3383707)) (node (node (lf 52228882915343) (lf 109961632350236) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592315) (lf 120955675049996) (lf 4362592315) (lf 4362592315)) (node (lf 108203214782563847118798886) (lf 1153030364848586822) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309935)) (node (node (lf 6641602578041397330052) (lf 8265096200508301541416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127556839325892) (lf 122058944790596) (lf 127556839325892) (lf 127556839325892)) (lf 111830139851395718072385586) (lf 878304192522305566))) (node (node (node (lf 1171595) (lf 1008911878976176192) (lf 1171595) (lf 1171595)) (node (lf 1071961176731410574) (lf 9150611991234194735176) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15101239497) (lf 1062926485121794060) (lf 15101239497) (lf 15101239497)) (lf 17249050845)) (node (node (lf 88520954929301) (lf 8412490000317058220056) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362543129) (lf 1112496869495832588) (lf 4362543129) (lf 4362543129)) (node (lf 53332555735073) (lf 1153009474127659040) (lf 53332555735073) (lf 53332555735073)) (lf 3457321)) (node (node (lf 8191210140627843104918) (lf 9150593952646429409308) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 140747018862606) (lf 1581121) (lf 1581121)) (lf 66527500755017) (lf 3416479)) (node (node (lf 15503581351) (lf 8412526040109193527340) (lf 15503581351) (lf 15503581351)) (node (lf 892997) (lf 130856648556636) (lf 892997) (lf 892997)) (lf 8121131109) (lf 900812293779554344))) (node (node (node (lf 2214715405) (lf 1135017066589290568) (lf 2214715405) (lf 2214715405)) (node (lf 864788446912544936) (lf 9298185951520720978006) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832853203) (lf 8560172033800502018062) (lf 14832853203) (lf 14832853203)) (lf 9445881518900173848766)) (node (node (lf 8043618171440365453450) (lf 7895963154052764991516) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1531963) (lf 98417028759584) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 8560280132286187012132) (lf 15504023779) (lf 15504023779)) (lf 3522871)) (node (node (lf 6509830173) (lf 9150341752166807830558) (lf 6509830173) (lf 6509830173)) (node (lf 141300197630113) (lf 10737762336) (lf 141300197630113) (lf 141300197630113)) (lf 1117020816129425608) (lf 954870333587488792)) (node (node (lf 828759099802173604) (lf 9298059827641410191404) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14295916691) (lf 7231790286609372577804) (lf 14295916691) (lf 14295916691)) (lf 16443547861) (lf 900814492802809900))) (node (node (node (lf 29139004497941) (lf 14362894422) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622757) (lf 139654620758136) (lf 12416622757) (lf 12416622757)) (node (lf 123709890928797) (lf 7231862348601457147924) (lf 123709890928797) (lf 123709890928797)) (lf 141304358969569)) (node (node (lf 10537361549) (lf 9150359765465805717532) (lf 10537361549) (lf 10537361549)) (node (lf 12953493661) (lf 1071964475467087940) (lf 12953493661) (lf 12953493661)) (node (lf 134706081112293) (lf 882802289357127728) (lf 134706081112293) (lf 134706081112293)) (lf 3408215)) (node (node (lf 15235063971) (lf 136350046027806) (lf 15235063971) (lf 15235063971)) (node (lf 47833655336967) (lf 11811553322) (lf 47833655336967) (lf 47833655336967)) (lf 1135037413930598572) (lf 810733704162213916)) (node (node (lf 59926672416805) (lf 136350985551916) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443482325) (lf 7305631306099873546252) (lf 16443482325) (lf 16443482325)) (lf 13872528070710259417144) (lf 1035935128356700206))))))
set_option maxRecDepth 524288 in
private def p20255 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x182c6b68d6f0bda182c16782db053a0a64020803f00320054003809708aa0dcc3aa881110d21d8c42b8083013e2d445a48b4b0f511d562f6860b05b6115416782d5053a0a64020803f1042305440387550cde027c4128b950f393056003801906e600542f6860b059e0b6c04b82d5053a0a64020803f182a20ec3ac88370106027c66f87a096972d2c0a24c15800e00641b980150bda182c16782db012e0a7414c8041007e19bc6b4809f182a1e945ca88768e2f1d2438b4c15808200fc04f8083182a218c3d88cdf828a2d445a48b4b883e2d2a60ac6150cba128c3d54821802a001c04b83af008200fc5c08485013e20845dd808319be212c3d7866f028a128c45d4bbb90e619d441d4821904219d4403476f8f9a02d41d785d30ba217542eb876f1016203c40a8821087210d44048811090a15242398bba8edf005c2eb80070ba606942ea85d10f9a02d41d7801510fa10e421a843d090a025c60a876f10db21b44298d73831215245bd476f8ede06243b3889d0106337e2398b4e8edf35c43b3876f0eb611cc2a48cde9ae3020c5a24d6d9ada35be217887c9adb35bc6b6886e9adf0b3c40d4d6d90fa0b5442284351ad2020c2e782b3111209ac0b280b71ad71ab413d869b0da935a616d876a9acf2d445a48b4b87222d2a6b2c5d10c15358e5d383911761358619a86151abf029432e4d5d81e631aa5b6cb6d00da2c9a6adc5b105611aae16181cd01761afc39186aa9ab318542dc40a5875e0e9c020803f0032005c0078007094e02940b5813a9aab17841444d51973e053c5888ceb80c62caa663c11f16a531861ab837e982b001c00c837510d22214408885706da06245ba4b9f807e00f45b28b3700be2c725c2cb8d17160e3c5c44b4398d603cc5ea46998aa62f5c0738be08aa703b40728c7a83db010401e8b411686039458640b583da02d41d883a710021a6445585930aa61534292826304ce225c003801906ea216c3e6803f007a2df45c28209173d302e34d86ac973f2e7c0c482fd10352e7e5bb838f16e91a6634c88aa972b128c0a246bd84e217bc30f85b88d331a640f646a1854216e211fc5e909ba08fa144c26f05111a663e681ad048a14dc1d3803d0032003c00386a110b62e542278441086a1dac1b9838710fa0b0c35e8b7d0142073435f86990d5601b405d4b9590b622241ea86bd807e2ed459b822717051a8629b844b0aa6114422284391112228c3b5886f10fa17a416183d90142073435e86bf0d3e1a6437e86ab082612ec05d41ed816a1f340f688010b0609343504b818ec61dbc33a87588d83340c3138d008d4300fc5988b7f044e2e52348c52319d6080c60a452383ee07e461442e384da0b8a28fccd3181607ec663437f807e00f41bf852300de147a291c03f007a2cc4121c063162d02d61218583016a07b228fc069161507b63e688ab03da216c1d3803f007a0064007800706fe0f544448441086a0dcc1c38b7d00c601bc598437f807e00f459b82df963a01845c641ed8a6e112c2a9855908a210e444488a3112e1dac43e85e9035e0b0c05081630a3e02ec38b87490d4d02d612188ab0f9a09142c18537016a216c2a9855908a2228c44b876b0bd206bc161851f039a1c5c3a486bc816b091429b83a7001e0e3405a854d11460e246a840b5871a180c304822d0462158c2c685250a4602d208ac66f108902d6459838d000e00641ba821f076202d4444866f108a09643f6857b18c102d644b838d000e00641ba85ed07620ebc01f803d002a003c2278441086a21bc43e83e706da2e6458c8a9b16662e041bf82b10b7202d408a80530d421a443608b9f0c4615e43108ba305be07ec0f64b9f807a2c644578633078e2e8a121c3af074e00fc00c80071ab60e346ac85f1037e090c198833b067222ac42288b30f5615346aa8375112e2224220843510de21f4257836d092e2e7a6adc03f047a0ec400b80070f9a22ac42d85ed0896156444488971aaa211412c87ed034615ec0c385a29ab300fc11e82450a6e0e9c007838d071222ac6a888a29aaf1d2437e4d558cea19bc45788b30676354e30a865a9aa31f340d7838d007e00f400c80071aa20dcc4378b7d170a0df443e8435087a22243b583d50586058c5cd81cd16ca1afc34c86ab017a02041f5879302122eb26a8c42f088221f4444837d07aa2e9a630c03f007a2df45c28c61170607ec5d94c61807e00f4031838f18c12e165d38b3580c62cd25b8c03d16fa2dc42d14b7d963a2c641c78b1a96e3080c0fb8b848b4700f45898b7103f62df211fc37d0a4108f611e82a7047d14662f881bb09ce14ba289c5130b4614626a7c107004e01226a6c5df0a1d31866308bcf03f6314a6a5c683066a19726a4c2d703c9351e01e80230091351620f83869a8700f410c80250095105e2f584168d97009c1ba422984520a5436587310db50e261b283889a8300f4013804a83cf082c02541e383c60a6c0f340a5814e029425383af003d1b0e01f80588d2b1a543614d3f8ad20eca69ec4650b7134ee2b4857a9a731ce43604d359a6a1b02698c33d0c2a34c269bc20d0af534d639c86a08e271c543894d3387b2104a698c5ef093a19ec32e419b8be206dc158418f831e066c00f4d2f8bde1634696c1bf0a6934ae29d8a4483bb07740ea82b09a530ad41a2451f89ba147a2fbc5e50bed) (ReplayFast.packedGroup 6 0xfbc1ec887c84970fa4125878d0f25166e3ac85a30b360c1c00a800701261e24180880b00fe07b22cdc5a30f9a02d41148153116610ac21f859a8d4f152c2fe459b8d5a1a6c39a86a70d3e1bf416385e5008200fc3c2887d0bfa02842cd8413091e125c3bbc13d0f55168e3e681530eb205b411480b510de1ab434d87350d4e1a7c37e82c70bca10fc21585a30f0a17f42cd88b310fa1ddc3d547858a96216a3bbc49708251d664228229016a19b4459474f802a001c049830d012d08a60a98015000e17bc3d086150452134c264848108fa1f6c6a580930f561ddc3c2883b0eb205243a74777802a001c049876b0f2621bc0a8874f810220fa36cc74f002a001c18383010eee1edc048878c845302d40a987a10452133c24e88288497202c3f3877e845318542f78d4b0cba196418e8337067a0cec2c187ab0f9a1dac04f82c70bca010436c85d90c9215dc1308845106220043f6826d035a092c0f482291946047c67346d98bca20c4400889704da06b42a385bf0db120fe020803f189631f408f8c6a8db30a542fe86d910231d2439547a182a620443d084d30fb620a63d5876b007e00f46a84811816a201e457867310891d4e16285e50ea51ebe24181cc8d7f1c8c35f47a18f421fb419a861f0ed61e840a983b10afa20c43d7817102da1e4c020803d0f5603440228b0e8f5f1f6c3d787ab029e2d9c3138b6a8f5f00f43d7814f16be2c440fd8b6a8fcf020434c47db808200fc3ebc49d0279187e02082710c3e0baa3e3c1e9008a2fec60c80e717d11e863b58007002a0bf4181809110361e4c630878c8f0f152c3c4843f0f0d1e3603f86988b47028404f87a682a7222405a8b430b46054c18287ec82a7054c2d188888e5f1bb42ddc7310e5d168e3c880b482b70cf420c84a682a702d45a1815303de005c00383070602067c3e68007002a024440d8793030a056c03f876a82b7010401e8c8118da03b45ec4153875e056c243810f02a5059633588b282a702d40ad83af090a121c0a9816488af01441144165860e0c3c4424153816a17d40ad8457075e12142438017000e07bc45185bb060e191c0cf878d0b4619dc403883b0f761d6442781850106059463a81530f41168e0f78017000e067c3e38811030a168a3b1c0bb18161cd20adc0b508020ff40ad81091686191c3b181788f1b19ac336883e8ec7005c0038301060a067c3f680b50f9a1d8c3b3cb9510351d8e29b85470a26225a3a9c1cd0bfa120e35f87230e65056e01e8017000e2d0c24186470ea61d3c3e387770cee056c3dd8301060a1edc3d9819f00fe31d45eb81f718ed1d4e162876717761d4c40887630fce1e3413585c300fe0c1413d883f0d9e05644214753858a00f433586770fb60c143bc87530fae056c03f8bd7078231e23edc041007e201c3ed884f0eb21e1413585c305f201fc0ad882904f631ac36780d10d2e1e84354833d0276027405b4bbb86020c2c442c7db0cee1f9a3b3c767060222243c8c67710891d9e0f78017000e067c3b38811172a14dc2a3851311091d9e40d8185172a14dc2a385130f221d9c0ad807f18e92e5616285e504d6170c0c28b818bfa09e45b4c8670e592d0e457867111112cee5cf8b7d113b01b4675486d880202620a0c333027504f609e82a90281217e6508c990722326a3aac75501ea1d6e0758be68d33010401e86990eb521662f78d6090af2da459d805f1645210e34b86a90179059619e816490431a74377475b808200f43ad46998d322d0a3adc69918e51d56020803d180631ec0748c9e8b770ebc020803d02260c3424240b5816a22aa0b2c041007e02c45ca40b5816a059413b881a85b717b42e98b4b0536182a13bc5ed0bae0b3c30541658eaa103c2f687cd016a0e9c00c8017002a003c003827705b6182c2e985d506f206940b2844f0896025c1c3886d0b761d9c41088588b77062466a8d710eb5059605a85ed05b6182c2ea886f016a1f343aa85ed05b6182c2dd85d30ba2175400b8277000e0694421816500320de42d08897075e121420785ed0312335442b845110be199c43183351abd215e0c482b704ee005400380970ed609ac2f580a1010609f464086cd09661a7c66f4843875e121400c800706f20adc13b826b0bd600544348885111e0f640c48cd510ae114404b8763010609f46408c8318fe1b3431284eb0e49059600c800706f20adc135816510d222140c482790d9e1a5c3548cd510ae11445c080a1010602e20b2c8430032001c1bc82b70cea2eec44e818902ca2e04228885f19ab15241b68cd682cb09ac050808302ca09f4425cb49016d210e1d784850032001c1bc8277002a20ec41f8843109606242398cd506da20dc22880971702020c64047258d3e1c942cf4cdf8dfa34ca60acd570d4d228e1d78cde85b71d54451844505b61f3460a876a99bf04242434c15856e21bc050826b0b9e020c6b580b896a31b3c13d4b4990ce1aa2451c755081e17b43e680b5074e0064007838710b62d241d3800f00320e1c14d88a29697137c29848a384ee005c00388a30a62137c0d28d73112d2d262a1837d1755219e39f86ce8edf187c32e47618d3e1b6414a47558bda02d41d38019002a003c003876f0c160b6c1678755088210d4225809706e6219c4078761070e2154410c0831acd1d563aa843910f91d5605a85ed0ede)) (q (ReplayFast.packedGroup 6 0x1fb45b8885a82cb022c16883070d5a176436788ab0f2605942ec8301060e0b441d883a7007e006400a800f000e17bc30a83350cba354c36c8593036e154426f8b4b1a8a107c1cb88590a1e0794048864706ae052a36cc1b304b608e2367c5ed0ab6182a356c301060e0c14045803d002e001c0d386ad0a6e222440d88970fda1e4c13585cd03161a84455855d10b601141ea8c0e822b04541b046ad860a001c1808017034e0c1c17982d10d5a07841ab825b0d9d1b5e2f68d648d9f001c00b81a71112206c41888970fda1e4c400818b03d2057c65646ad87620e9c15382af036606dc2c98d5302ca359445546a787e616e2350c5e505762e0234fc0c70121056e30a865b0d4218541d783a7063a056c32d46998cba0c7430fc33b0b2507b644487911155045615381de816b222408a88b2811702d404587910c3d022e04580b503da1f3418283010ece1fb205ec5e50b8234cc2fe88110df9022e05a861f0cee19ac0f6808b017a21143e688b30f0a10ec42c461f8116222213dc5dd051105960b2888883db022c5a180b4829707b434c408b817a02d41d38041007a006400780070886113421b838706e6052c0b7808b0226120413d82ff100d09ee01e803f04f62cec404427b8f9a201c3c28303172a1fb20a7c3370c3d022e020816f007e053c09e8437089a110c03e808b04f617042e1880a84f71a9c003801906e61794020827b0f821efc3e187b70f360f64051859b0d2e1bfc3968d33082a17f41c88b5702322d8a2cdc26b16a109ee35383a7001e00641c385e504f61e744058809101e028c2a583d90bfa1cac396869f0d2e1bf437b8d33082a0fc424b837d06da209440c881509be34bc3f981ad049a1d4a13dc5e504d609ec36786970e5a1e142fe414f82de10dc22684430bca010401e84c9022601f404580c10d4e053c3e088531016152c13585c30bfa2da413d414f8d4e17942e086ad0dae166c2a585fd0e561a7c37e814f08ae203a36bc6ad0b821a9c2f286cd0d9e1a7c34b86fd0e5a053c2fe854b10a91ab62e086a70f861edc0a7826b0e0e09ec34ec69d0dad1a9e16282bb0f6d166e3df8809058a115e135827a829f0f6424785e5008200fc6998411051e0a4c051814f0f46127409d886306661dda0a7c5c10bca010401f814f02760ccc3bf854b0bfa1cb434b86f707e20e3c5cf414f8f36152c1bf82450ea5052e3c9859b017a052c06381528297166c05e8437089a110c05a8015000e053c36c875501321d643ba814a863b17bc30a86588297001c00c8373074e003c1c3803f007a1364238814b063a21545cf8ceb0b450c76003801906e6179405186a70bde185432e8659063a0cdc19d85830d5a1aa43df882b106e115c3fb46ad8bca1f0441d882d0ff6115e162825504da06b422b46a981461794020803f0b820f641f786f50d3e1bf420a86a90d5a32641c78c9c8d4f028c2f287870b820f641f786f50dee1a7c34b86fd0e5a34cc24b87d310c60b143534775800e00641b983a7001e0e1c01e848f05ea0c2c3c6814b0eea1efc3bc87b28eeb001c00c8373008200f43ba882b0fbe03440228be68eeb00f43ba85a3008a1f823c6c3a7001e00641c3803d107a21543f2814d0ef301142d14759817a02d4221844d086e001c00c83730eb21dfc3d5849d0f0e1de441e866d11011e1e43b866d10751dfe3cd87bb093a19b43e94779891e0e9c0078019070e1eac24e877510c61dde33688368eeb0b141ec85c10bca010401e854b0bfa1cac396869f0d2e1bf437b841107e20e3c5be8b5901ca2d923acc041007e1dda3aac5e5008200fc3aa46d98b3602f421b844d088602d42f28041007e1b643aac69908e2132409e8755058a05043d287a30b82152c2fe872d0e7e1e9c1ec86f707dd1d56020803f0d32132409e81410f351b6605e814f0886001c00a83010131053e2cd80bd08860ebc00a800709161a6404c886f016a201c05a80bd0d321f3421b844d0db2053c2e082c50bca22ec431888108f2152c1ec85fd07de1cb439f86f68db302d405e80c1019209bc3e6844d0bde0cd415883610b8209140d587850ea5166e05e859b0f251ab6051811f1a651aa6628838f189d168e5ff8bfd071e30022cdc443000e00642268373086e0e9c0078387008200fc01e824b03da132409e859b01c603a45e68bff17fa3014600811f0b45166e020824b007e07b4264813d0886001c00c844d06e610dc1d3800f070e00f42cd8be717ea2f2c5f78bf117da046c2d1c38f0f45166e125804101de2d4a125c4d3008200f41148b1f01d62c3a114c0f501d22d6a0f6c07d008200f43aa8041007a168a0a9c041007a07b45a08b0d09a603b45a740bd845222cc05a80bd029f199445740bd817a1daa0a0c14b107d02f63ac8015000e0c1c05e8301012102f60a98759016a0b1c12580bd060e010401f8301029e02e404e809f03da05043ba414f82a61d6405a82c7049602f41838041007e00f40a7813d0666132409d809d060a1b6405d859b0b4703bc07180f117e5166e3bf877901061e1c5ca414f858e166c3ba809f029e02ea2cdc07f0f3a027c0a480ba817b051c0b8816d017a02ec04f83010eea01fc3ce424b816a0b1c3ac81530bca1aa435686970d361bdc39a859b0b8217f463083e9002a001c1838093060217043e6824b10361e1423880830866) (ReplayFast.packedGroup 6 0x2404a436f89f2141c1b78739091615d62ba83b28f8311ac2dc47bf8e7a08cc02c812d025212b40ee835d04cd1d1e32086310e721d1c2dc47bb8ad234da3dbc3cd0d8518de31b85b88f6718ec2bc47ab842635023d2c60709ae1a3a3d1c02d0a160de23aac4ff0ea91e8626f852e8f3b015c01982b0895707bc6a0440387a212aa1fac3f5080616e23cdc5030af51e4e1ef807a8f23014c69a81ea8f1b05ec0f547878a4a0e123c2c41f07091d2e013804882fb05f400f454d8dd21d2a286c4fd0a1a16e2288c54d09be14423bfc02b08120de232ec2330d8503161e5865c817f02fc06282b08e7f0f2c1c3473d84660f4c02d4731879a00dc02e4729844a162a393c52507111c8e1e6803700ad1c560ec82688d43170c350452383e2148a2a9c0e90aa51c161e48d4483cf00f40f345218bd21482170c26d05c110462f58410882717ac20946518bd634ca2fdc5e50bf517fe2f285fe8bf317942fc45fd8bca17f220ac5eb0829179e2f386508c9f179c32746f18a7234aa13cc26b04f109f6135827c8dd70c7c69446e98de21ba2349c7310d251b1637586c48df31c5438246e38e2a1be2364c7230d911b7639f873c8db71cfc37140038e52000a2cfc7270b3d0a5636e82948d271b6c14a40038d26000a00bc5f1002d1de62f78d528d9f0b6436744a986c612a216dc54d05b51dde2f88b4a8e3b17bc6a540dd8082037206cc04101b1037e02080de87170d941c5438586ca0e1202ac03f00a9017601f805c8cb317bc32c42eb84e20baa330c5ef0cc1196e2f7865a81b7010406d43e786ce0f9a026c03d0099011e01e80468c1717b4305437386c60dca32fc5ef0cbd01ee13a807a8a6317c4298471b8be234b229ac5f10a6914b62f8852c8a5f17c429745338be214ca1c3c365070d13a61b484e886e30d8c1b8437986c60de21bbc36306ed0dd61b18374830309cc0c04057807e015a025c03d0095012601e8048885317cc214405987a601622cdc3630b35001e33180068117198c04546cb86c61b2a385c4990e361c74385469b89a61a6a3bac3cb07651ce623087388edf0e8c243471f84560ac2387c70f0e3d1dae1b183fd06f108d61e982330b2506a601e8d4e8343076c158400b8352002c0d04059807e00d411a80588ecf0b241698090826704cc158473988be16e236fc2950de21b7a357c7390d5d1d3e2b3856509be14d23a4c19503c51d1e1b383b28e230d8c01683748e0318741d346ff814e0ce409d46fd8022068a35dc7150d751bbe2dd87108dc31cc438042e588ba0b9202dc03f00b51b4661b806118c91ace00d83b28d5b0ecc354c3690b711a6e1fe84868d2f17cc2f784a48cbb14942c946398e3a1aca317c62f0c7216e212fc20904bd168e13a8273003d166e015840906e512b6094812d056112a60168376885712b41d184a887e30e941d684a6866f17bc19b876e874f17bc32e439185b20792172c4cb091102961d783a7014a0cd425242c78af20872154c26d01a20b9213dc26d05c9092e3a4874682b70aa41b041538dde1bc43a241518e621b420a7c08308ad05363a486e082970664188414181da31ba00bc1b70a61001e00b808b0762010401e8767108a050422085db088611f421f842b11561dac43e82c70cda028445986151a6219243d58151000e0c34187881b0af6170c0a584cf022601f405a414b8c2a17bc32e815b05420a9c2a886ac800f110c3b58767108a34c43d58151029e20c42ed847d0c2a19242f7843f10b60ec43c980d1000e052c267865d04960a6403f881b04f60c2c1f840078bb611f430a86490bde10ac1d3800f003210fc1c384430762010400a800707ee1014048826f061616e42bd84f509be217c267815a8283022c00b8767108a010401f8019002a001c437815308e2134c2648481027a1e4c3d5814d028201f4049844f089a10dc455837310b61aa443e4141808200fc09e87ab10de0e9c01e8019001e001c0a08081010a1dac40d82d7089a10dc13d8373070e216c0cc85a3112e03a41b68c9882a721bc00b8767108a010401e81530722044c0a3816902de0c343d5876b10360afc04f85cf010602d21c8c153002e1d9c1c8884487e306642bd439180fa21bc3a7830d089e113421b881b1156216c43e82b50b9e115c2f2866d07b2166c36a88b30d2e1a6c69886ff0e5a1be43d586fd0bfa0e441f84153802e1d9c42283b1075e0e9c0208019002a003c003879302a6052c0498099089e113421b826f0bba22ac1b9838710b60f9c33688b30bde18540a78d310c9216e441887ab061615ec27a80d1029a217a0a9c7930eea054c00b424b808200fc01e8c711892018c5ea41538496054a3bac015000e031c04947678ece21bc1838793008200fc00a800705e60c1418088310fda026440d80850eea052c264813d02821eaa3bac041007a05b43d5804501a22f523b3c3070f260054003844308fa1d9a36cc3310db11d9e1808c610122052a3accc7917be0394637475589ea16e237ec0a307b2105237bcb6908ad05962f681648d5b0e9c00c800f09be2d2c2dc841b070d1a66187857a82cb0b646b2415b8c2a17bc1d883a70d3102d64258456802f059405a800f074e022c0b281ed05b217b42e8860b0aba15541c480190762005c36784e9007e056c2c9833b036608e40ec8257076215ec003801906ea))) (q (q (ReplayFast.packedGroup 6 0x1c8c63b87b6871f358c1ca838f175531ce4d884870c8a1ce24d8c48913621232404c463101108be117805b066609922a9c55318e603bc07a8c9e98e7154c6ae8c72900f06744034cb184de09cc0d34bc5875a15f238fc0350e3d16c62f885f3006e0e2a258c4b1097a2f12057c233196204b42b483d30b2a02bc13285b106be0e9a662c4b1097a3312675c5f10715339e108879699bf2d345ac80d3175d335e25c84c31a4d335623687c099730eb42bf4cb187a204bc02d4cad801a00740cf4ca384fe002a650c3a50afd32762d085ad0a29326e17583108f3b12b43ce40af84660f4c2b482350cba098c132805b015e0b441a5819a89ef176428a41538cd2054a18ec39d09ed0c5e18e83168a5f0f242974c6d857631b23c4c0e10f112e062df8b808f3708343cd46a184d61a82627c2bb189d179e19585e689bb14f426e4a3f879628fa5a0c4d51681222615d8888910b0cac442412d87a604b220cc46508313266013837294770b3451d46cf8ba61b3a641c3a50af90906198824099031784287461f8c3e163a5f4c02917d131fe01380469017118440a446988ba202a080c4630202122a093c12708d203dc06d4c7d8436012a63bc339047531d628181a298e316ec3724c6f810e007a23dc47b07651e1e20f839b0f0d1c9e01b87268d530d9c35440d381c6034a5e6c50117991a6e23180f90d35165e20f84548a9b0cac30982e30a9a193a2c8c597074a1642636cc4f16d22092210c07501b105f61b2803b02f90d1e21084a6862f197c19b8335062d054e3078153068d31ae308862a88af173422b4c6981d203ac62146298b8a18a25ddc4931775319616285f88c5315cc308862898c3160c3274c5d8b7617ea62cc449012130fe2e18c3e838f06b40e34c518b92115a0a9c1530c51313e2e18278989707dc6584c0783f2301a37fc041007e1bfa624c1fb19591fee2e187fa987f1cbc3fd488f8dba1cb2439c63f0911179e30985e690d30b2c2f0819905111e263c4888f08f221a23cbc6470af91e263c4847508ee21ca3c4c78908e61e5a3d3c491092a1e9a61bc1111801303e32285b887f7122424383b30c8a18d41fd86a8980b09fc0ed819e9803009410a804697ff01c465c478587921e12390c3ab003d1bf611987b68d8b001437e4519802214641c445898b121b143904bf589be14b25f8c1f719e52fbe082804697d30a0c0cf4be78a1213ec2dc46df82d21c8a290c26d06521b7a26ec1af09ba1482359c04108da0ba435948538ad2214c38083b297b3140c10c8d3a97a70a142dc4bcf843601325e6c39d07fa0dc25e5c5030b011c161b283970e0902de15c80b69777028c32847fb857617ea01cc0390ff52e7e32685868907071c24185fc970315142fe4b7d87b20fba5b8c037079a0e1a3c3c3cb0f0d1ace35980de96b72da413e4b578b8217ea5a8c47d0bb619225a7c49d067a197a5a5c111008d2d0e106885890db09bc13a886c9477023c51d439387262e6a5a0c1090c7e123259dcc2f00d22f3a522c4f50e71290e056801e9147228c16fc24305bd28fe293838a9477178c1444a1d943a30a45e98069187d287650e8d0900c6316250ec06f00c231a24dbcb3300d22e224d8c3ff0e71167e34e859e87270e541c98b98848701a412148b380c23172457c8b3115d20962e18824933b15044a349998a8228724cbc14d0e7522ee2f885ef0b1d22ce45989b70a9229da459c54b0a8a26c2457c99b147a151c52248ab8222083c02646198b7e17da30bc54b0ea5168e23480dc8373007c2d181b90561101630b8619076500ae015840491472c2c598806f166d225e0028011034d04b611b812d00b5041e08384869113170c2fe48858c2609ea43ec5c708f218aa3dbc0370f6d21de0518493082d21be307864e90c7171c15f814e868f19a41928346816f020c05b485f90be26744cc8539132d217e42f85470a8228ea42fca430a7a28fa42cc5690af9215630a83a690a711741e783b2909f1ce431884848ed700b43b5483789a220da425c3e70fbd211635f86d290870eb42bd483f875a121a41ec5f90e5e0d12086c023021a011a41dc3f307fe1f7a065c0cb01860ac23edc5810af6185c3ed456d8a0234ea203c3d1025e015a1fcc56d0ad6101c1fc85b8906f18ec242476b8a161daa418c12f0e79100e0978402905b11a40a1482b8ad2165209bc71f026e015a407c4670765108e2118386880b1014407482983ea07aa412c2bb0bf114be20f88250a5e0e2a393c39b0e4d20961b2839b0e09034e03980d29037084c025481988da11ac40ac4f90a0e16e2352c70f0d4920461fe880f872e0dca0f3c02703cd202e26484848d5b18c43ef86ac8e3f015c38f86c2827304dc09c82b08e3f0ce438f480981fa01d406f44f786e60dd427b83f4900f064400f40d38232034a400c3d300ad14360198035056104d6016846d08d614341bc4133826a04ca064c02b080a0dca060c0c901820ac23bac3650ee91fee01d82b0883310641f3440b8c82102c24547118e2216e23fbc50b0f751fce0d9823a8e4f0f2c39346cb8a021b2a3f6c5250ac51f9e10c87e5804a011a3bac5690ee91f86109804c8cbb0f4c32e43818a3a0e023efc56d0fb715ac2dc47d38e7216e42b683b28f9b0d8c1d947c388360f9a062c56901891c4603b83e68137142c38840958136) (ReplayFast.packedGroup 6 0xf7406f487b820a1d2a3d8c1ad049a07323d4c26f05960ac237bc5c30dee2092397c3450e5e20923d3c7a7112621ec24b87a88f4f1e9c44084930f61147e348851e92cb25944f58967092e27e24b2c9f112ca12444b649f1892612544f84a9386c613e43e944f786c613da547c06f1a89132e0378d36897f12fc66241078996041a06ac4fb01a91066082841884fb173c13e4a67876a299a174c3bb05d12a2e1068bca9513032456f44af854a2c221fdc10f07f5117621b84ae820f11740834a8787a626fe02c812d0f3912d601384b481ab05fc29380d483bb19740198233045e077245fc58f0c3e1c0227ec4fd07e91ede10087b6906f34a40d140fb88da03ea3c9c4df07111dfe1e785928e1f042c6a3470d84361bce31e88588d9703fc600469f8376139c29846978ce631b20e5c279108a072a13ec2b9010609f22b5c951129a19ac49e40a980520a0c0d340a7814e02a402b40d58ad613a2044c0ab01aa02243c943e38d860ce402b40ad87c602b403d45b781922bd22dac3a10d8514be01b83cd07110a96297806f15562a5c06482a5078a2a92297caab019212e4541427584de09d434f42a584220a92280c20d03b2140c00544b9820a2f3a20cc27104de083c20c44b58a020e641ba441986ae0c42152c27104de191c084831884e7043c323845d0915082e2bb8516819334240648a8700ce2a2a064ca9704e6082c2da82a305420a945458aab1036084c002804d0cba032439180ff0a5e04fa139ca8b00da2a0a105c571152e12d454785b50b4e09cc137820b004a079c20c850f034d12d654b8a930ae216d42d3818303f212d454d851709e622ac107802304de26fc2d382970b6e0a940668a89081a22fc04189e2896b1abc54b44198416009420c4499873a1b2a20cc1d91ab9032655780c9153d103e11983d30ad2164a205c21b008d0ba61e283c11a210466001811881f701d417480fa881317842dc43819a4612d4692436f87722ae208cc06d163503f60788c308007000c01180c916220eec5b240c98006008c001883701fa0e3406440fd906e000c1b7869700da0eb4591877f081214745418a8507722c9427c850708321ce45908b0709722ca4326870f0de61c341c0840f0816126407e8119161d1c3e3878b9e8d2f01b434b83ac86df20dc0018b1d00e62a84551803f078e0dbc5d94a45876a2c6241bcd17076a349a2cdc4ff1489106601f83d108310dbe1b1810f0c8e166c204877f06de1ab61d1848a8d2f0e742cd4641878233e220cc45d09921a5c22e8401083211a432086ac90170ed45b140039016000c41b8b5d17ea0edc5ce87ab17792fd61da880a96bb0ee440548379156000a405c0031a2e1abe1078d4080071abc0018b1c8ed70c0413040038d5e000c3b583c117351dae1e28bad0ed60f1c5d946af876a1aba09bc3d1026d1abe00183bb1632240c1b5c7a307fa0eb2001c00306d6345c1da800380062ddc5ae806d1625161e22f880a81a7181c2af402182321abc0694003800600842c3863b876e2d9a2c3c06d075b0edc58f40219ab6000c5fa837b0b0633dc58883fd00422c8c28e8647020211a45878b21023212e41d6858716510eb631d83ad106d33de1dd800297eb0eec481c3b916491e3632689028d6301b45b540039ab62c7455c800300e72c74017c3c5175900861ce850106e1000e5d98b4d16ca0ff4323810116b211a467b8baf170605ec03982110042034c35a86b10d2a000c3c6802f17e9356e5cd8b631a4f01b458c4d179736345c45587ec9a432f142454d17973630361e08b1c97eb087c64186c28e1701d407d402380461c2a55cc3c71639299e1dc83b71a2d161e25c864d0b0d18ee31d84d10af22fd453345898b121e3255bcab7181a07ec6644ab784062ada3ecc7d903121faa55bc1f9182d1c2e1078d268e132ae455b82b089ef0da41d5857d09ee15ea357c6af0e1212622c3c70b0b0d33e61da83bd1879303e2be85810ad6145207bc12501ed2c1e200883695c72b8c0368b068c6b18d46074cd7897e335a5dcc4c11a4116a62d48d5a905b23e4462849311ed1c4641680de83a3075c0e882b0896312c45dc84b7178105d603181748817102c24586310e21338610885810c861f6a2cbc4cf0b2d2a5654a81f7152132be67c81f719c1312e6258cae9ac3191c2bf4cf783ee2e0a66eccdd03ee33da6a9c3350b2908b61168d529abf17c42f685649abb09bc139819e9aa708c41584d51877a2ce20eec1dd04c52cbe02f8b2e965b2d7402f8b2c999b09bc6664b3f80c62cfa6a7cb3702eb017c5b240f781ee05d2241c2c50905352e2f7859096f713cc2768b7a9a6b134c69a47ed877a2eb21cdc39b0fd91a362f685ef0d1918fe0bc863f091a112434746a78ace159426f851688c70ffc35340f981f2118a6a2c06b16c934ee2ec85169a6f01b45b04d3582121232666c2c905611826206845888b7182422d47b783fa07cc6664395806e0f341c487b7037e0e525f7c02517dd04be1e8812f00b934ce2c6856097df08545f74d2d8be617bc2154d2b80b204b41e9826f05921e723bcc67d0ef133ce1da8cf288330fdc03b84189a530c240d24d278216011a07dc0fb01bd2da65b487fa846f08dc39845b1879a16c2684c071151533ce1df8bb2993f0f0c5d641a183a60682231c46301b931de0388b6a872b)) (q (ReplayFast.packedGroup 6 0x228c0b58056836315144ff41978ad601542c082ff05da0c040d88721008a24640cb837709520db40228721174615cc4a744a9925e243c49689250a8a18a44478618832f023417f8301036201542c082cd0f820114021810d0e4212a40cb86ad04a22e4c5a38b890ae625b23e0c357019906c603d85810362060c1018cae836301ec2c081b10f8208045de48d1992a31a465543a587460e944a4456b8ad609dc1ad83590997132c5478b8c8ad710f422785ed008601ec2c082fd05fe0c04303856b0506031c4688333066a0d2c086842b076225944048d0a91a3021c17f82ed059a09bc1b08ccd045622722b5c2fd00aa175c22785ed00f6160417f8301059a09bc066828906ae0d340d084a9036a0ec439086ad008a094448c8b93171215cc1b6892e836b06d45c7405588a20bf417f805506ae2344023856b0d230d5c16680cd010e0d2c17f82ed04de26cc1158a85199915ae02a8357059a0334043830105fe113449382fd07622344023834b06b21604176826f008a227411589370ad60dbc5e4422b855e248c348822a924f01541ab88d105fa0bfc023834b06ae01ec17682cd04de03340438aa7199a248c348822b163e1c7e5b3805f167107e662181f918311a4609d813f07a21c7a0d8c357059a0334141807b16f10156348807b0b020bf417f82ed06020b3413781b102d60d341ad8055036a23d60268b1e836b01bc5d64055889a0ec412482510d5a01545f781df0366284450484791211015622683b104a21ab40cd824900aa06d46a481b312520e761ce8a0f08ea282a1cec47908ee281a0dac39d034233cc57b806f157d01560ef81b3036a015445141b18d22113403d82fd05fe0c0416688d1008e0334043828310120ec412482510d5a077c0d9837f036120265b3806b163d1a46226807b0b020bf417f880911a2011c5c7869111bb0b34066828316e51a4617f82fd06021a441d848d1859a2c1a404c44d00f6160417f830106b62e3c5cb8b930c4e29ac4a7847514ad1f0668687b783f63392390ca4b124d06c640181b0876323d439083b113ed1c8623c847713c11ab639086ad08ee11cc46e4721934626b423a88ea81f71c2c07d87c08d8b07d460446ad933e23821d8c47513d10a1e035806d15e106ee1438087011a0bb4180826f0be233340dd853b07621884354837f11a10ec61d887208a770ebc1d4801e831b301c5fc410d8f6e147a03dc30105fe01ec0b984430d5a0bf417682cd04de033422682831012043422784d1099229d40c6853b06c20cc402d85670d8914ee13782cd00f605cc18082ff08861ab422680cd05060bf4086844f09a21324176880914ea06342b3830105fe0bf403d817308861ab4166844d019a0bb4404810d089e132453a826f050613440c6834b0a7608ac362c8af10ad14ee66685f10a762b1a0c6c1150696096c0cd855f0de2016c42b407b85fa0bfc1768301059a09bc2468a3b011e30dc06683f3086205ac1a680f900f61b140c68197033629dc49b8ccd161310ac5844a77855e29dc27489b08d8b0bf4362835705fe0c042448c3707462b1602b88a287bf02b403d83df08a52ad655a8abb00e22b12584caa9092a2b8e4b280451509117622e84d8958f2b8c5634b07811a033238fc2af0e3d160618082fd0b012b7e01a894a81db03b40758b0c925323d44948926957319c4557c251172d2aae5f08c8f00de321a552caa501da03ac5f24aa5988a03a464b494b854e0abc4a54a9f998231040728ca894f30eac2bf494b807e06e43614945806a015a49cc045163d249e4a2892708e624e2494c94b125211cc49f8911120e29e449d4929921e24b44928905125207a429c8cfa929724344a5891712a629e60f48539049233a253bc3b1075606c2154c32905511bbe62e8740898b1bbc2624a518a6e3522527cb11151e132c6594925924a19c44964955858a2d5a472c6710cce255242fc8e510bd28f61f58a4e8de31bc451e4a4b949611d423b8a509497292c23c8a64933f267c23c89ac900308e4400823a94eb05ac199813e837b0cc40de8ccc827705ac09d4a739a5a12545544a418752121a4dac33300b5227644e8d4e93672c2c58e80671621248e21080df02d626cc09d4921923624843388922923324644918473123526ce1d1871e935f25344ce88e6909715f45e2884a82770ccc09d491d8a822382472c91d0a7e152c472491d91b6150448e494987ce18842dc49378bde0cd46664711866217c40df8ccc82771c4409d485f924223a42a189488de31bc449b8a408a8f151c45645498ce211dc5e0453b90be26bc29d85490a8a26d24d7c9af0a7e150c4d949af935e152c53a4a3d947a29cc29f8a76926f151453c47118e220362468c1bb11a1151e2a387ce90d711e423b886a91a3070440748c7871e2e8224ac8c7092a24c424b8942892b12542498936918f2324463849111a108ae01a822b00a927e64fc88b3967601bc45949f9983e33fc0318c5493e300d402a496d87d624ba47ac8f9120211cc47a4893859a0332407c08d18dd06c60da81b08c3715bc1d9449f893e163a22dc0cb08b506c60d8801e8287186c32c413d807e0f4c69f40ab866e0cf409e81430e0202ac06f44ef97462e842778b748b5b16cc2d6846e8aab16842d6851689cf155400b41818376139c0c0431d86c6203c18e488187be) (q (ReplayFast.packedGroup 6 0xbf40218d55033a0bfc02340fb85fa0bfc046804709a20d645c78173101101ee227807a81e303c46088c2303e23062078c0f103fa07cc66540f199a207dc67240a5873a03c203dc07b011a010c17e82ff014a03ec0cb8047114503ee180807b011e03ec0528133073a1e2417f82fd076209bc02185e10bda021c141843d0276023416681f9051e138c4078035199a077c1a786ad04ee091c27a80470a3d0a3e166807b018e07e407e8301011e029421e8087008617842f682ed04de0e9414789b519990a3e180807b011e010c13782fd0bc217b40438283087a04ec04682cd15bd07e602182fd014a065e1ac86cf04c504ce13785ed00f6021c17f808d05da0b3409980a501f6010c03d808f010e0a0c21e80c705fe023422882ed08420bfc180848d0bc217b417e826f008e212c1b985110a2e155428984e10c0e065c0fc8a9f08560cd43bf865a83f3123c0dc8964832f07e40cb8cae83f307e460841b9866a0e9a052c0fb04de0c0417e80430bc217b403d808f010e0a0c21e813b018e0bfc246808d08a20b3419881b9007a010405287890dfe2a7c42583730f4e155434083a681f709bc18082ed05fe010c2f0845100f6023c14180fa837b22744d941b9866206f40dc413b86c60da4425851682670ccc666813b006a0ccc21e80c70bda04cc1158a7501fa0f4425283a9129503ee21e807d0bda03c448f892b127a253c48989330b8e09b430885eb07b22df437a86e31aae1c943a18bbb09b618b446580fb0ae229d4288848f128e0df4208407b859a01ec06640fd866a1a041b040f1925624f4239894e81df03bc5fe80fd17bd03b62a980f117e62f840718c0280f710f4227844900860b346aa85ed06ae05ac1a6835b17de333413b85030a0a01ec07688a2851708043db40ed87a2251203dc35b06ae0bfc180848d05fa0bb403d80ed114634ac6798945062e0e8c4b280dd008a048e5f68c3101d62f7a076c48d19e6345464580f5186501ee1ad835705fa0bfc03d8bc319e60f1c619407b892a0a2c18b404380861124021808f059a1f040218a3b011e160417e82ff05da0c0416687e500f6033422184470862051c0b5834d06b603b4091828f127a12f45c6825104920b8433888e511d2242c0d9893685c3254c475890d0cd606cc49b8956851f2e5c1478c4703ea3072147c20117910a2e02c88a2847f01bc5944123905a23e447d890111e623fc338854507aa131430c40ed828e1f940768477024606ac11f8967138a27ac4fa80d1065209b430885eb01460aa437286e70d261aec1628121131a01440d989bc847f11dc022827b04a208fa13dcc2d0c4e30a211fc8a313e206cc4d54123926e33342158ae3155103b63f2826f01da27dc5328a3912f2297453780450b7e15140918937199a10ac53884971551048e0c182af0356048c6138483034226b2091c251049226b40d98a0e81db08fc0768122847f0a2c11f8329065e0cb450a8a271432286c5148a05170224dc388872b0366287c38b899506fa137211fc291051625ec4c1897312e225dc5c08545064e1cac4b787170e2208fc4be412384de048c4bd898312d625cc4b88977008a151414786e5110a09ec17089850c1a07a449b83a70cb6104c4b7428f8a8a16ec3708b810c320a3c16284b312c2105c0cd837d12f9048e137845d142a289c50c8a1b0146124c09186b90b761b845c08877058a0df44ca819b143d11761bb89ef14c2297c51a80450a8a117437286e70b761aec5c08619051e12cc091445d85522214170860d14c607a41d3865b126e2834209c5a3036634cc5fb43778146124c1bb43938926034419480a306ef048c35c86b70dc21b6c209859d05510a1e1438add00de2b8203dc56b00f606d20d8c333066a0d3c22e4055918e0e3c1c940438c5206c404682fd05fe011c02a8377008616043488cf3183e01c461746298c5206c404682fd05fe011c0218b108c53031c0d8413388421c2c09d813307460ea456f43eb988630c42798c1083630b340d880cc81e303c43ad8bd681e303c40738bd4836306c402182fd05fe0c04166817306ae0d34389804d0c520ec43908573162e07d4128824917b6305c38486ad07d606cc50541ff8a3e07fc3624713808615ae03d82fd05fe23d20d8c04300f6160417e82ff0602224c0b9862903620ec45de41b1869a0d5c17e82ff060201345648c43186a2f8c6148ccd07d6094412486ad03660e7448240f398d621f430789ce81df03cc64480ef196d03ce07980f518f1065e10181fb1995010e0cb8173059a0334021819700aa02341bb8173099606c42b5805f0b970f04599456b87822d8a0d8c34b0506021c2c082fd05fe0bb4166826f0456333454680f315222a74556820309e623ea021c19702e601ec17f82ed059a09bc0d880870e3e2a9c021834b04563332021c043098f20245c741b1832e05cc449419785fe0bf41808197076215ac02a82ed0362275c4fe89e3138e27ec4f988fb0ce2171c0af83d518d6131c389874283630bfc17e8301032e0ec42b5805505da0b3413781b113aa23cc4e089d113be277430885cb0ce218ac3a0873b0b7605342fb8955055214e44c4896313b20ccc0cd41b185fe0bf41808197076215ac17681b1111e0db403d86291739223e1d889e113d2270c4f386710b8a18642dd874118d518a602a83708953) (ReplayFast.packedGroup 6 0xef409a8b8881d7010c16680c71aaa21a41ad816b06ae00d4067807b05fa0bfc18080eb01e206d41d886ad04a22dfc1de81fb1712026c5c940f182422c7c07886ac81d721a46aa835b06ae0bf417f82ed0602070407580d100f204ca06cc0f50086031c43482cd1aaa0d6c0b58357006a033c03d82fd05fe0bb418080f901b21ab447088e9036223aa06cc18310d2064406c819d04a22e5c0f98925036a171c3138473126224fc48885eb01460b14332826d0652250c49b81ab0d26120c36380fb040a1c4408a41f39282254c48b892f126a19ac2f282c501462eec4ab8707126e06ac29041918242094461183bd183e1e8c13d894e82430ec447c88ff03f2240207cc8691aaa0d6c1ab814705fa0bfc176830101f203ac03cc079172e311412883b081d70d5c17e82ff0602011406cc3b1036901e6137807904a20ec458f407995762f7461180eb17d603642d180dd00f23094236813509662f9c60f827b147903e63568191127207ca07ac043059a031c6aa886906b60d340b58357028e00d4067807b0bc20bf417f82ed060209bc22380f9038203d40f9804502660344090413392b62584099895e824307cc0228329040226944d680a30c220aa437386bb05be0482100c32906ee26a409989a683f319c462241f3931a262c1c9895881eb07cc07a82c503f20a1c2a5828f12d60344100428f8c2219c42de89670bfa31c4154428792c627541c989d283f309440228abb17ba308c0758beb11020374206846d09f903d60fc825101e907e64fa89ed072625a20f9cb97154a094410081f913ea27b40f9896883f30b140fc420193ee27bc0f9896a83f318442de85fb0e561cb40a686dd055231ac23b8966838303d40c88251139a272c2a489c4836319c45e04191931e261c4c98995008a04ce3388477188903d65c78b1701ea2d1a07cc133033a064407c88f11222245455c88d6833b233c46688c911862ae446240f984da04cc19480f8826723cc46d8921155d03e60c880f911fe23a4099893e8323250448088eb02670f541288b8c81f304cc07c88df12622ae447b413390be06c4388867102662e5a07cc0a30b7a03e447083d50ce2124c26285f681f3179416285fd0e561d840d5893714e6333201ac0cf00f6010c17e82ff05da0c04166848d1476023c0c8819d186e0334223843106ae05ac1a680f907be00d429d8488806b070401a41f386520dda0e0c5ef161100d66668035114506ee1438ab4836324fc470854b1235065e0cb8ce303f6307a0cbc1f50402305a09dc369075603ca099c13311a6092446a4133849a0944477411d86ce0d8c244840c822b23e448881e9120d03ee49d891d127d033e099804301f621a404682cd089a066406781730886045408e81d506e6144a08ec2cd01f6010c0cc8173019e04541a58869011a113409984430bc233342d5811c82670c0417f82fd02e6110c1668043019e03ec6908bc5190621a4046870f089a0dcc0d8836105d21a4207dc173059a033422680fa823b0dcc28b40fb886e023422183730506021c221807b0086178417e830104de03ec4258d5f181d03ee353851281e70d8c2be851681e3094458b40cf81e603c43418663088601ec1768301023a03ec395814d0496033c23c8a8103f2288a067ca59142e184c44285e70552033c2478a7512e9047653e847914a903ee07980f10d060d3c331844305fa0bb418082cd04de047407d81330e22065c23c8a53089a04ec5174197823a198c53d844d148e04ee29f85f6826704ec23c8a01137228445408a23033607a40998a7a827727944d08a0914b2285c0cd81e914a604ce2c2854c81f70c04221866301f504762e085bd14ad03ee162844d0bf617fc2e085bd0a9628c2079c683069e0d64331807b05fa0bfc1768301059a09bc489894d11fa253c4a885bd0c2203cc39580fb121207a42a68585128e066c0cb88e681f70bfc3318359069e0c0417682fd00f61a0c489894d11fa25444a7861101e61cac2de871101f6239c0d98a510bed03ee4ce8c6481e70cac2f2826d029a092c0e088850bce193c48480cf091e160c53a823b119606ac0d9811d11ce0b143b040f185fe0bb407d891301f6198c221807b05fe0c0407886e90e8a2534495894f0b8231aa078c0fb01e203cc331844300f60bfc180894d1256253c47385c10c2231ac0e08741121216ec38889af18c903ee33180fb027607cc2e381bb0c2231ac3a0873b0b76053412582a90d06198c03d828f12fe04cc53f428f8cc6065a0e0c1e9064e0b8a0ddc13b03e603ec341834f06b2198c0b9807b05da0b3414785f1199a07040dd80cc851f28942e3860f10fa1d042dd8a21133231920f9c2ed060207cc51141fd835e07320f9c6830cc60c040f9814d04962a040fcc3010c260aa444285e7019e123c53a898083e704ec07d866300f60c04395895514f9065e16285fa8277110c1808a5708860bb450b80fb088601ec52a8663058a16f43778c6a81f703c422180fb134103c6079835900860bf417f819910d20234268804701e103ee176830101f504ce44285e7019e123c53a40fb8d06198c266899101f6033c0688a7512b903ee4dd88850c261ba43a2887d137103ce341866302e6110c17e82ff05da0c0407d84d1026623f44f280ed019e27245008a0301e6265c44240f38b8e03ca099c2cd01f6))))) (q (q (q (ReplayFast.packedGroup 6 0xd8c2f784f483df00c42498453073a0d8c00983a10a0a06340bd805d03de07fc45b86770cda22445a788bc83ff0e7427086730cd22d3c45c41ef873a213442486650ce221445a78840831b0eac2ad857882f70cb40bd81ff044e338a0bdcc5304463152018c4930f9e13dc27e845306c6085c0188ccf199206342828cdb00c3088c40140318036124c3e784f709fa0bbc1d4830301be085c0f7845306c60d940308cfd19c632940bd818d0a0a3414018847918a900c601882270f221fd4068877c80c31f3c27b84fd0436085c2298363098e305c0c6836308f20184629450587560e842c985510af1131e28284930f9e13dc27e82ef05a2114c1ce83ab07520d9c263836105420cd431087550af1131e1d5801307420d3426385790ab61544218859302da06cc40044c7869a0d8c3f98479098e200a282c4f709fa086c2298363074217c415582af0bde2bbc110823b157e11e40308aca89fb0eac2be44f78926114c182857107560d8c2bd850309ea0d8c5778ae715d607c43f744f589ba06d2272c7cf05a2211a270c6730cea2232249c1bf06c62e8223cc0130b69093602b89f8837f14dc23c845306d20d8c1b288a5002e14c43e781bf100609345c4447988f2124c27284e089c706540f044e18a6e120c23c8493092e146c2298899115a211c16884e1036a0a8c0f244e1873a0eac1b183a10afa22c40ca8665193a078445a82a70366010a241c3ab074222ec2414497892e22b2249c537091a0b5442344798a6e0e7427085ed04ee11e424684e30c0a124c27a88990f9e15dc2a188b110ba19d4225888a89eb14f43e744e189c2139629c88ac89c3138445644e385b21232270c33f0a6e15c41ce836306ce17d4336843b113222d42bb85ef0c2a13dc5f384dd854a2bd226dc5ef0c2a1aa2066c2b50199131e111832c898b174c28a448386ca0da4296836315e62be42418b00897b1b3c0cf44a3915a229424bc5410f9d125668c8cf1044e317a249c36906c60d9c65685150fb512361d586d70c16174c2bc4479852e169c305445388a60eac1b183a108f22be424688bb160112361b1836515e617c4241c51d1149114e1ce83ab0f36114c23cc0b103e5114e1d582110afa0d8c2f685ef15ce1fbc229845d916a22b4336884688a708441b1800d060e011c57581f7157d10f61d48449089e121221dc8b1115a19cc423443780260e8412c86c28863222c45886711159108630a8419916a19b445643a5916a19a4458439d873a0f041d24417861e0eac00e800d0aae153c41b82c6882711343b643a5874a2ca2208c1b70a690e965db83a5172e0f7e006820087a317c415582af0bde08e42cc43b1801a012c1818048874b0e940388b6e874b0d8c1d28ba483e70eac10881f2874b0e941e08b28874b00341d1c10500910e761b18ba487270f4401f84670c35056e14e815a86e30ff41cb83708713140c591434b876e30c2114cc97096e32420a0c22902823222012c02506950e163f68b9a86ef0a1c3bb858e804b0edc323802506e70eec58f434b8696191c5d6434b877a0d2a004c0050012106c1f383a3070d0d3e34380ce8697142c5cd432f88ca2f9a196cd0503fe318a195c5ed08a50ca613488a2864f14c429984e50cae0f3c2ca431781060aa213cc33104b60d820e3c5c9030a09e442281c6816b0ae403f85c901690b8e12d818c816f028405b424786420d120e3c247038d0b8601c838a859f1d8c2fe42cd8a1a0172154c2b918a10a3e04280810ead038e3ac80e917fa038c5f6428980fe3142143c58f037e165213dc50b0af5098e34f853106d2007a110c5690b1d07fe110822519e904360ff810d1836148c60941ff821a07fa117c3fd1a6903a607483bb16b108ae26a8872842b26c463983f30c6908162f985f10709080e2c38cb881af0a6414e816901ae04fa100c20f009507e610a81dc83e706d42be41dd801a012a0e5c1b5042e29e2054c2170151070615d86f6836b18cc32186a881f307c407c41b181fe083c63f419d854e0a640f241918c220aa20c6c2d10366077a09ac4cb162d03ae075818d17f504ce1f1823a82430f8c09f4115807614ac1c440fb8a3a03e6111858881eb0f4c0ee40f18ad2339a075cc4b0406312206ec6c30066098c11781d081b319e442a40cf85aa182a066c5c904f102de13e8b49016d030e23384a4806b00d416980c301f903262eb82cf051102ce0598a42817302841ec8083082a305405c40c782222f3a046caa101922a5c20c808c81632a841dc82a4814b05b402b408f854a2a82046c3c11505021e0d781ca80d701ac561407b952e2a840378a8280f3128c19e80b1074e16bc21440438b26196a01ac30105fa033c1668043019a01e41a582ff011a011c043808f006a0bb413781bd0d2208ac03d8ccd07622a9a03dc07906960b3402180cd0506021c17f82ed04de2a54666822b00f607dc596407b965e2d7a03cc2fd05fe0b3402180cd011a011c141808f006a033c18084c7076201e446e8b1703ee2dfa03cc25104921ab40ef81b30149010e02182fd05fe0b3403c8bef008e02346aa407986b605ac1ab8035019e01ec02182fd05fe0bb418082cd018e355443480d90be610c421d80eb01ba2c7c356807901e103760218869059a35540b58357006a033c17e82ff05da0c0413781b507621ab41288b5501ba) (ReplayFast.packedGroup 6 0x117444642bf810e110a05ac36906c63202043c3ed061e1e5418c8421016a22c40c181bf00620da41b1801d001a0d9441b85d305b6143c21e85370eda20743e788a5057e172404343ed8d9e0c3c1ce87950632108405a88b10cea060c0df8471103a222c44c85cd019a11fc21a86d510e221fc37183d907d9120e00e800d097a069a05ac795037e0444210805d006209dc184871506c602d43f74421837e1e542108483021e0322241c4210f2a01741ce830d0875108602e839d084210ec210830f037e1e541ce848108f3222c22ec6771159115e22b88950cda223222bc6770cde22e2210c3190841115645a866f1115114e2f6836906ce18d2210c8b108421714187839d0cea06fc2388795103a222c21a847f10fe21c41ec83ed0df61a74431844f0ed9108618781bf0f2a0174018839d08a6108421d445386d20d8c24084211a76221c33b889a88430cb444c43338cd62142187c05d108d06fe02e8847061e0d8c0df430f8f2a00c41ce801d001a0ccc229830d061e11540d385d90842192222ac031061e0d8c22a818d0fdd115618781dc88a70ccc221c05d086f10ec1ce432d86d20d8c1964333863222c2196c5d30a2d0c663ca8031061a0c3c00e800d0ba20abc0d387ef06c60034025818c855f0da41b1850f0a2e156c65642ab8b6e18d2146c8ad116a1994458424d8cd622b20cbc3a90baa04720b5cad30c69038e220809280bb01741ab803107520d8c00d828d03ba1fbc0cb816b06020bb406f818d0506038a0cbc36300260e840b3824c82d70d5c0ee816b001a006c048819682d70d8c00983a102d609320cbc7950fde07741ab83a906d20d8c1b3801b05560bcc06f8197013e2bec57e863485571fbc0ee835707520d8c00d80e301b604940cb8a1c851b01741ab83a900360bf418182ef060a037c03c83b101c71e541d48363013e0a342444079873a003400d8091013205cc224843080bb01e4018805d01c610dc10781bc81c71fbc1b180e303b20aba071c7ef06c6038c15542af87620632071c7ef07520d8c00e801b05da0bfc06f81770f2a06345f480e285570ec40c681d919590a6e1d583a10662354a0c8c363174505ee1d881bc82ef0034024405d87520d8c006801b02ee0c0c17e82ef01be01741b082d30f2a02441d880e280bb0eac1b18013074201720bbc3ab06c6004c1d0817706c2017619883350666165402e817b100505de03c8031003a003460283b102db04343f7414d8fd21f243fe8813038e22420a4c0d102922d4a073c6c3037902d60cb8ba280f30ec401883a906d20d8c1b3801b0906053403c82f3060e037c3f78795008a2af461a8bed0c6a065c618835701ce2ff203cc3ab029a064417f816d076200c41ce836906c6004c1d08365116222b40bb80790cca143c05a8057116a168400b86d9066a010a03cc19105fe0e740b68431029a0ec4018836906c622c445681770cca143c45a85a100f106461ce816d08620ea400d819101be036c45888ad0cca22d4142c49d066d06461ce816d0f2a10c41d8829b03220bb4142417782ee1fba0c8c795029a0ec4018836306320a0c3f78045156e30d20a6c16d00620e741d4836906c6003400d82fd06060bbc18280df08621e5414d807d0122026416981731a9a0e74218881d116222b441988990cca0aec22b88b50d9a0cd40a68361032210dc3eb87ac85370ec41b180e306ae0a3603089f8850b0d8c0e781ff813e134c07141cf801a006c0488443013105b616a86d702da0c0c1b180cf0baa0ea424583b100360bbc06f800d04ee026404f8799037f00c41ce8ba30c4e2e720b6c0cf0ba609dc1d8803106c6007400681a702da063655b8ba282ef22c444c801d001a069c1b18573186a2fc466c416d84ee033c2e9801d001a069c3f5803106c613ba0a0c8990ae622c2091c547113102d61b48363003a0034289850f050a067a052c36906ca0a6c16885310945027e0a0812280f312740dc4031837e0d8c0188ba080c3004c1d080a4806315c41b184dd075600c42bc84ff00c2063416a85590bda15f40ff845307520d8c00983a10d520bf418182ef0436188407e80b500f205ac04f40798752003400d83650122047422a807902ed02d616a83ab07520d8c00983a105de086c31080fd02da027e02b88b280c30eac018857909fe06340ff845306ce073c05a809f00c21d5205ac363153501861d5836307420aac1578aeb11762c0411d8060813f0eac2be82ef06060bf41ce84310752188419a8361028e05cc0b688b1103a1db43ca87ad013e02d20e7c3ab0afa06341b1800d0742006c14f829705a60b24354830304360d54359809101c61e52018c03103860a340e7818d060200c41b187ef103a06145728ae703690a36182818c839f00740068c74831b063442341c9839e0a340e441878fb206140c3881683ff114c1b18b8883df10ec2ac885c831b114c1b18b8904aa00c62b88363031a00c42f684f4806300c40c681ef092606fc1ce836906ca07fc1968d2f0676157c42a848f115a0b0433b888b1a62126c3d6887f014602f420cc43f10e10cb60188419073907fe018839d08320634249857106c60d9c2f7861509ba1d52018c031108d06360188493073a1f3c0c6843a83df1f3c401803108a60e741d58363074207bc0ff845d0bda06d42ca8aed15d2088c57f41ff8ae2)) (q (ReplayFast.packedGroup 6 0x53c1d88035029e021c16a80fd0bda00c4122808d03e603241b4801306ca038412c8d2f00c2158c06781bd0b4204dc38e4061810e053c01a85d3055e0bfc06d80610f29038600983a101cd032616a809380260e840494087829e0b5401a80130742021c049c2790d8605ea043c14f0126175406785370892021c01a82d5073a06fc45a80fd0bda00c4122808d03e60da41b280e1103a03240cb83030fde0abc2b18d2f0eda1f3c40182b9038d03261ce8035029e06fc45a82d501fa17b40188245011a07cc04380930892175406780e1103a14dc1b483a107560ea4006801900360d941fd809102160c0c3f78483055e03ac2b180c91a5e1d9415c814c81c30d9c1b485d50d7a0ea400d836505fe0bf406f8489023a05dc3f7828301d60cb42b18d2f019220bc3fe87c70f1d03261b184c10986226466e83ea8127021c42e8035029e0b540df88b501fa17b40188245011a07cc1d4801d090a024c19682090d9e2fa424185d307520da41b3801b0d7a0bfc06f817701da1e52049c09f0061021e228814f088a0074006801b010e207413b82ff05fa15742ac809303460322043c88b0b9221c43b68473062e020c36a86e308722df443f40818096039a03cc1ad035e1ffa030c3a9001a006c220844f0126122c14280ec806b038c423803506ae05c40068060806b0d341ab80e1010201e40438303020a00d2043c5a704de0ea40068275023a222c3ca847700ba2b5a040c3a90212122203cc35701c201e40ee80358fde0eac2be81bf116a0ea400d810d09060a0c17682ff006a056406f83ab0afa065c3f7879510e21db443588d101020a2c043407981c20ea418182fd091201e40cb81ff05aa00c4067848d0ba61e5402e889910d6324c2768c9483ff038418182fd00f2065c1d48489037e22d42f681ff0c061aa432a888b0f2a01744358229191d07fe0df88b506ae004c32f8407039507ee1d483a102560d1a070c0e106ae10da070c39d01c210ea0f7c19303bd03861ce80e1086205c43ca40e1873a10c400680e100c3012403088a2837f0e7432581bf0519072e1d888a2837f192c0a781bf031b09bc0c641bf873a06fc220887100620d9440e84350896113c43f885d0eda027c15c82db017222920dfc8b10cce222a05cc37d017106362f683ab0752175c35482ed0c4105ae13584f109d6167c13e414f908e038e458839d057e038c220814f006203be04f80ee829f0e7419f836906ce0d9436785d305b6113c1d288710f9e1db445284350d7a171c15e85e9035e21fc41983d9014209b418f8761052a1b3437c814f082a20741be81ef04ed049e43288a106da21e2077c44b10b9038e1ce833f0875034601886cf013f22641b68870810f038414285ed04de09dc29b80c9073a2f843138be30712072a042c28f101a01fc3af405d90e2021440e4031873a03bc01883a5061d00c6077805d073a00c4023c455108d00c601880d10bda0da41b183670556134c018c0d10ba2011c04380e100620eac1b1800d0742192435981be808f011c068808701c2003400d816a808f034404380e100ba00c41ce83a906c6003400d812705ea037c0ff830b008e027c0fd8283031a038c3ee866f0fd1038e006801b089e038a0ffc12701a209bc2294127873a03bc1d280d10bda09bc2eb86a901de021c070805d073a0eac1d08851109a199c42086b303fd03be02e812701de211a0b5cc590131049e068808701c200c41d48363001a174430a84db0c9209bc15080d910da1324569848708920b92077c0d1010e038401883a906c6003400d82f9024e1124245809901de021c070800d05f2006c0688127089202641d4848b06c6208c43a8085191211d444880db02d5049e093808701c2034417c800d003602440ac803106c603be0778ba285cb207403f876c82b30ea42448441091503be1ce8627010e0be4070805d00620d8c173831b01de32dc10783410d81049e04380e105f2003400d809100ba0d8c3b8882302b201fc63c8315066e049c172816a85f3034404380e1073a0ea41b483670036175c35e80df03fe0afe458867511150a1660080c883ff034404380e1001a006c22784410126032460082f881a30e74068805d0875036e1d4801b01be0a1406d40d1810e03841ce83a906c6006c45680d104de177417a80df09b60afc18c845703fe03840bb4319810e038400683190616011a18cc05d073a09bc2ee84db10a219ac420801b010e03841d482f501be0be61b181fe857f00c404380e100ba0e741b1800d06160a0c0fd8047031a19b43ee41fb84de177426d8363001a0c2c1418047031a1fc2068c08701c2003400d80d10132100404380e1001a006c04c85db00ba00c41ce8649039e185422b833310810346187839d06c60d9c33b866d01a2176c206847d1115034604380e106c6003406881fb057e0b9c02480ee85cf021c07083a9003605ac06f8127066d07ee04380e106c600340df803106c6323404380e10752003400d80df05ce0be4642804701de2f7c09381fb10aa1fc20b5c36301c200340df40d1810e0ea4070848706d20d8c1b3801b0c8a05ac15f85ef1a621af431a80db15b61eb40688832857f21e4042882682d70da41b1836715aa05aa0dfc049013d021e043830f037e1e5402e839d057e10ec33b848111150afe043830f037e1e541ce82bf0902) (ReplayFast.packedGroup 6 0x30bc3ce84ca82d30524458806b01ae04740d980430aba0e4209fc1f901ad038e00983a101c5047601a836906ca1a2c697818a81af052417188b1006a05240d9804301ae0b6430381e081af047414e80d701e60c4c0a488b1006a1a2c19d868f00d615c40d9804300260e8411c8057093a04fa06bc8b1006a1a2c34780f300d615c4021800d00260e840c9804b0636035c562411d829206cc02181de81e701ac0a481b300860b2c0f783ab06d202d40cc85e101e501ae0a488b1006a06441d5818d0af2034c345833b0d1e15f40ea811d0366010c1b3801310021fcc329806b02d20c54138819682d30da41b3826f081101ae10d836306ce05a40df81e10eaa020c54482a500d506fe1b38297032f1d543a4418d832204744588035029206cc021800d0026065c14e829905b20b2c345868f1002127409f804b031a0c6a09fc0430326087418a80ff020a04fa0c6c8b1006a06440cb82d90d161a3c165804300260e84189818d01af127406b4197829206cc021811d03bd064e00682f7009208720c8c11d05c6052208ec3ab023a06542be8cf3032104764588035037e07541d58579030605240d980430742072c0e38193023a018416c861f032e08e208ec03506d20d943458d2f023907562f685ef0d15072e1b483650e36060c0d981c7032608f40cb82d90239071e00e800d0096069c50e82cb032d06fe1d58579029206cc021836305a206fc1208cf315fa065a0dfc2d1075615e40a481b300860e8445d86d9032f12bc1b180130742015c67984ad1a062ffc689418d80ae28720c5c183016a064c08e4187915a05de4528539113105c61b4801d001a0d9c0d38cb117a504764528847115a226408e881c80bf316c65a805f1855034e2ad80d282d7222c1ea885c8293052402183a100261b0c0e5416386d20d94208414982b205240218b61171a0e8400986c302c3019c59841599006093c42341498742004c3618043001a0e8c4514141853a05020a2c2bb16b61fea0a0c2ad03c904ce2e485bd103d047629c869681cf004c1d085a9028a06cc36140e3826608f2070c6c307c61fca06dc365071d034e1d5836906c603842e9819501b5010e1b280430a6e0d8c07340bb86c60d941cf4043817609141d583a10086038c05a825d04ae226445885c501a6164c030814881a7091405d8043023a075407180b504ba095c0a0889911621714018836906ca14d406988b10aba052601a8663108e200c4568321058220f20a0c04301c602d408e80bb03b209741d0801304ae1b0c10781bd07822c4c279889f0f4a00d2071c0bb00260e841ef80e304b61b0c093c3570379038e093811d008605042af88470c0e038a0a0c3df017604741d580430af2157421d839d0d1e135c5b58b2500da2eca093c3df017604740ea836900260d940308535087619741ce87a5037904761d580430af22f1c05d811d0086226412b880306ca0da400b83a10756164c00986c306c612541048b7a823b010c1d58579178e02d60a087ee808702ec1d5836906c60e841b280b50cc6038c01a81bf109a22f412e825b066a15f402180170a1e164c2d0865a80870eac1b183a103b215442aa8042816b0e741d5836906c604740ac857d0a26143c05a81830c02207435088ac823b0e740068013074204740a486c3024d052605d83ab04ae15f40a4415981760d8c00680130742065412e82570a26038434786c31036135c42b414d848e1fe20a4c00d0176095c025825b06c607642ad811d0aaa1a2c34781bd067613341198660824f08040de411d86be1e9208ac58310dd02ee458803506b202ea085c2c3052606b43fe880502c60b3a050c16101421aaa05dc8b1006a03ac13380bb0a6e198c122836906ca03f43458d2f108e22b445282bd0b7a31940d787ae81fb22c401a860701d502ee458803501d603f405d810b0d1d02ee458803501d603f413386070f7a14dc01a866306d20d943e8868b0b7a0b0469785f90aca1cd42198c0b089a1f143a880a102c202ea085c607006903f61ac803481d70d8c1b280e780aa0e7c42e40e186d20d8c26240db8afa143a067c1090455032626781fa815717441a740a587960452049c3350ef1020e0468aec806b188c01a407f9abe1d3a030c36906ca139a01ac39d00c210c403f814f006a06fc00988b501260294041881d05da0bfc419879501b611343b681490f5a2d3c24e865d0155020e03f8413012601fc1ce81bf116a10cc43f80a50bde00c4122808d029e07cc2de85e506d20d8c05080c90d9a1b544338d570dc61cb44448537087e21c41ec80830ca20fbc2478625037205ac2d0850f1131032618b8418814b053c0df8061116a0cd401a80e306c20acc16982c909ca1db440e80a5172a22243f7872d0606219c1448794814b14dc052407f80c201fc456409380c222b203fc1bf00c222d4018836906ca16f442e807f0f9e0b142a585fd0e661afc3d888031a5e15941c7407f829e00d40df88b501c616f442e807f048a024c1b4836509ca185c0d681af1006021e69788a480ff053c0df88b5066a00d4071836105a60b24272876d103a152c5ca88890fde1cb418188670f2a01fc1544061810e112c03040b9830e1f2c3dc818b0f6901860438441029e06fc018836500c20634524812710f2209c36782db086a113c3ea88a911061dcc15b80b880c3))) (q (q (ReplayFast.packedGroup 6 0x11401a86850cc62074160836906c61bac39786ed0a6e061c0a885d90a2a060c627405f808a00d434288ac80a3011401a8685115a017402280350cf6198c1b48365114a22d402f83250a6e021440e88250e56092c0288271054620cc29a861318c1014601a85f100a1021601a80450cf6017c29b805d116a0c942f882c10cc600741b4836706ca09bc2ee85b90c1a17fc39587370496208432783450b061c6c0ac4081861601e203ec2c10cc617fa02ec01d108d011e0d980e2808b007401a836906ce02c402380450739011e00e8035008e017423c884680f3094c3f7405186d20d9c31740458d1a18ba00ec01d00260e841f1800d010e01241a681bc803b01440068087009200d41d4836906ce006c179830501be00740228361053e0a5c05380790c6a03b43bd4045803a01440068087009200d41b483670376020200ec099006a0074043800d009201441808305008a176c1b1801b01220d9c206864700f9011600d800d01221e2c3f18085008a2f6c5598bdd156207d40da8be2814f003400d87668133014400680870092004c1d084a880f30c14180829f05a206d4656810c80a30d64028839d014e01e4126888a80f3029c02882450062023401a80790bb6136c1b48367074217b42248445085e16e4061809910fe05ac2488bae8133021c3c7876502d6055c04c40a7848a00c4046803500f2176c26d88b481330d5c5b24079803a21c202ec5d109b50146043801d006a0d8c1b3887108fa176c2068301039d007601a8301001a0fa400d808701320074520804900a200d4009879500ba222c0af847500f22f846478aab18f62b5c56c806304520d7409b8c4c80f30da41b186630d0e207445685cf028a060c049818900f2226200ec035060e00d4180800d07d2006c04c8049006a01440e183a9003a0bcc18280df033e024c05381730f2a03b402e836906ce2b3c5688634814f070c00e800d033e0fa400d8099014e1e046b8874c814f070c00e800d033e02145a24093903a06143f74087860e00d2041c27d0da61afc0e440798bb2082a030c36906ce128c09185f100be17646ac405f86d20d94066852c80a300d41d5800d00260e84030866300621f3c16880510536017c122825d04b61974046804b0b2a164c0cd8855019206f202fc29b05a200c401a83ab0752004c1d0801b06c20c1c179830501be017c0d986d91002101c09480e7037233cc066858f0aa215ea02fc03505a20c141d083ab11760da41b285950b2618540db80170aa205c40ef4051806a024c0b1808700f2200c041808707620e84009821f0d8600d402883050fdd01461248c5b1856017c67682f300a201140f4879f02ce1e0a043c163006a024c12e825b0fde0bcc4018083170e07a44194083916a1614452407986621fca030c7cf006a0e741b4836700c201e42f883b1010301ec3174079873a0d6c01a839d0cfa0e841d5858f00c205ec00983a101c10186006801307420d7c12e825b0101010e0388b62806b01e40a78061008600d434786070176047201ac079029e018401a8043001a135c09a80490612012a03fc16116c101e61d5803505fa15f403c807d86b633cc018407980860ec409a806180c21f3c01a806100d6094417e87ee806b018403c88b101d614dc07e88ad026601ac02183b1103a00d433181c118da060c03e82ef05e202e409d87950bbe017203ec0350cc631b40c1835b075601f4181857d02d901f63ca801b0752037c01a8663104a0704396807d0dba03b423884890c5631ac341860f106901e603087cf01fa22b409f80b501d614dc07e836906ca0b140a4839d116204cc632872b0e66092c35f8083039a06b40d780a700f21a0c043810a80f306ac05a80eb01fa018402183ab074201fc2a7858f01c601e2053c36906ca1a2c452854f1a5e1fe2041c0eb0a6e03f405a813f029222c40998c650e6e208416280610106029c0a680eb0a6e0b1407e80b5027e0524458813318ca1ccc35f81cd014e020c395824b073a0184341844d00ff0a440d5836510ca045403f414d873a0da41b2868b089a159441c8d2f0299029e075853701fa02d409f8149116204cc63287330d7e0b143ae854f03fa1da2041c0eb01fa02d409f8149116204cc1ce868f0d1217bc19a876d0a6e319439986bf058a010c1b1808307420b4c1d881cd03560ac405388a2829314dc3318035104621842e1854f114e06bc3a9413f80860d8c1b28b84816b04fc0218061016a03f407585610ace0eac2bc841702220d8c0a48d01077e34320a4c363077a0f0c681413f8086018405a800d009204fa05ac01d001a06941d58579016904fe00e800d034a0eac163411d82d62e3205ac0b50172334a079cbb301af01a459e40cd8756003400c80130742006c1b2828704c6163a035c7cf04aa211a030c04307560e840a481b3116200d407980d703060334198806b032a047403086810b1e08ea08ec0350cc60da41b2881d115a31b429b80d3802e05da035c149019a0b4406b818301e601ac45880350cc606cc02180b501a620744568c6d0a6e0792066c0d7030603cc03588b1006a198c08e80b501a6211c40e88ad16d2033208ec0d700d622c40a481b300860eac1d08195023a0184071858f029222c403580d7023a00d433f833b05b204fc0ea85710366010c1b183a1047233cc0b4816b15ea) (ReplayFast.packedGroup 6 0x2ec45140bf81e2029a05dc6fd00de0532057c81506e1021e1e5823301261cc4250882a80d701bc5c8406980de2e2a02dcb351635015e09080568097012c582401b80361b44683401b80362f440348c20803701bc00d404b9582018c566403591760372019c035009600cc09a805b018e0e1202dc087006701ac02c83d30ad208cc32e80b11176016c4158033067a0ac4108835304c9012e01a807900e2012c04383b51711021e01a813500ff086c6a0404b86f615c4152806b00b20f4c0258569081e22ec3bb85310b663382035c035037a01ac03f8137166d01fe01a81bd0ad2048c01a81bd1036009c1c2806b80f201c4033807f1036009c59980c71aa100d601a818300d602bc08a803500d6085c1c280351a8602bc039808700f6012c01640af806a350c451856919ce00d46a188a30fee0ba401a8d4300d62c7204ac23106a20992035c3bb00d615c415280351a8601cc0438569022200d46a180f701c101ce10680ae80d700d46a185691146339c0358063076e2ce2035c0351a86228c3fb8d4301c100d6025837b017601ac0f18055073e01cc01a899a80e701ac25c807300de2912039c0bb097201ac5c483c1162d01ae05d807300b204b41e9804b097201ac08181e300f6021c3ce80bf06aa0a0416e817908820252043c0c9154501ae25c80f7163a03dc03983d30ad200fc3e684b9009602ec096805900f62a8c067879d05662d341aa803503c6051c2b880e9005e117c2308647021201ac40a88eb11b2021c47185c502a623b207bc0bb097203dc03783b701ea2c7a07bc4b9029903d6323822e819f049402b80050f3a03b41aa837506f2111c07b40c9950a01bc54c40bb80e60164025837b081e20c439e81290a6204942d6809280e704fc086856919ce01cc053c3bb075901ae05d8587019d01860ed805d842e328a025c1390ad215c403580a700c2012c02e8ce716660ef40644061814e01ac0de82330162018410880f4814f01ac086856900d602c40998139042215b42e58b0a80d7029c09a8c7d018e009c1c2806b00e22e3c1de8b88826b132c527813500e22c72053c4b9027e01ec0538145029205361dd8b16829301bc1d64145827e01ec0538072827f12e445141398272019c03c813f021a04fc09c80630ad2339c1d6413f8272019c03c84b9048604e62b48139026e339c108856d070904f61de8b9a8277013c0de4139827212e42b48ce7042215b43208b9a827312e416f4137971a01945b2413387a622ec3df4129807e08cc1e9840f00b204b441587770176021a091c21b0f2d047608d8cc6822b2ddc5508aa30ad20446049845f08c22f9c07140a9817a02a2086c1050fc1011634f8044811732742d6846f0b4a145203bc00701161d2442c407580ee01d4237410b8cf6215207ec5930c3e08e2075c0eb0e0103b60208819010100d65d88b8d038a2dda016c03f0ad20f4c3e687a307ba00b4285857f006a02140a0819d01da0fd2077c297054607946ae400d8126003419740ed82fe13a429487a9034d03ae15387770c3d039e2b4821704f5038e10b8d6081870fd432a80c281c30ed41a540df8406122a06dc2030f99034e11980610f7d03461db83b517390336082840a81932ce40018bbd00962efa05ec3cf08ce15bc04040a787a615a404988bb0b36029a05dc5690f6502e641d8484816b088c41440b3879e0214054404b8426012a054c3cf117634f404040a78c8e15e203cc3bb00f1028e108863310b100360068392814300342ba409f801a11ea04cc00d0165024e006813c81230034403408d801a1f4a043c00d10a502160068404810700340c74081801a0eca00fc00d003d00d6006857f080a00d203ec4bf198501e6588806b90161d2c088863a80c317c46a5404b8cba0014025405f841e2d2a02ec2130ad9014609c82cc808f08342808a8b03b208cc3b54045815200c45f440358346002c0bf85e30b7100c60db85510eed0076088874a8037018c62b40198be60caa009c1b30b25003600e8847006a014402288ad00ba14dc0238031073a007400680190026006c1b2866d116a136c14b82a3011a098c122806b00f2138c0c3405d8a6e0da41b285a70bb2034c030404580a214dc0238031008a112c06d885c80a3011c1ce801d006a211c02e88ad0cda22d402885d90162136a028c01d108e00d40228047073a0174456866d116a34c43d6832302aa1854028881d056a00c402f8871013e2174219887f014602f4444848f0e6e0e9c410833b02b20d0a02fc047008a00d41d5836306ce176c23e840d16a21a640e7405d808e00c4022844101de00d4022844f0eda011c22088710ba217b4028881d006200741b4836306ce1b3c03587cf011a020c2dc8183012615dc2aa4051808e00c41ce8045003a00d41b2826f0bba136c42388b50cda22b4220844f086a112c3b6887f10ba027c06882db0f9e22940d7806b0141011e01a80450d0a014402385dd010e020402e805f0582198c042832500fa0d12043c51b06d20d8c29b8497030e066428a407d8dda16ec02e807d00bd0206023805d010200d2042c045006a19ec45a4047808a00d433d88b5006a0114042801d00d609141d083ab0cf6014428d858f008e0562042c085103a0174192805f058200d43318833010e30fc1a4408782ba0bec3ca408580ba0c9402f80510a36)) (q (ReplayFast.packedGroup 6 0x8341198034801b00cc003800d003500462b484fb0a1202a2006c127001700bc6a1802f01ce002c0198007073e006c012802f0072003400b8011079e15a445d88af0de205040ce81b70f52085c4218897026a04bc2c6805680231b5c0b2805c8017005c1e78569117600bc10685710066001c034800b0466103c13481b7064e075c028400b800e00cc0208007005e0034106839f00660054008800b0072059400b8029099e06f2014c6f100621634132400b801609dc4574017805e350c0178217005e005c3fb80550066001c00d83d3005e1fdc2b88033000e01a401c8569033a00b442a829f0165005e019800700720154006802f0ad2005c3dd8073007e0f4c04f803d02ca00541cf819d10aa00c200bc02f042e15c4019800700d200e4035807307a601542b48141033a215405982d7000e0e7c01780390c8605942b4858f002e01142d9802880e700cc003801b00d700343dd802e80ab0154073802e80ab0034019800700aa0e7c4578baa80ab003401c802f00ba1b5a006c5710066001c034802f0ad213ec2858509001a02a400a839f10b500c6524803101fd003601780070066003402a804b8ad20f4c04980eb06ed00c63378a2a801b001c01c802f002a142c1cf80310c8e0032018c0390aee00c404a8854806300cc00380390c6603c4017806b0062350c03985770b2208c402580150a160e7c122857100d2060c0e88be7013a10741eb8a33082a1c0c364807517360ef468d4075966a081c4ed406b805e350c03980390aee0ca2034c2a51605015e267840280ab350c00d40419a3e30ec0318c66807b347c61d806f172d00a62148608804b01ac68e4015871a026c02a400d89b2003451b401198720f046874007805e15c40038011011e1e1c1e585690a4a187c11088bb0a06031406a88550216036433e8d33022a076c0d0842705c100460038569005e140c54583cb0a4a1c9c07e81d30735001e003802f0ad2038c00883cb0ad222ea008c0070ae2023c008802f0a12035439c837f0ee90046017850901aa0f2c2b48b43016218c43a3873917ce118c00a87c2801b010407b808b177232f2003c02f042e15a42bd8011000e00bc0068d43005d003603d88a30b620032008c02f000e02c40128011099e0382012c3cb0ad222ec01e8775017a0cbc3dd4011800e0f2c2b488bb016200bc06a80a30f762d0c0438be70a1201d42128465015204442528015001e0f9c08681bd06ae04ac0e8825e800f00bc6a1802f002201ec0148007042e1bcc1e58025006e01a40ad805680d316c41e58355137d00964518011800e00bc10b86f3168602bc1ab83070fce06f2003c02f042e15a42bd802f042e1bcc6a18011014200bc2848011004a085c37984d91a8601ec01480d5079615a401c8633000e22ec3ba85b907ca228c01b86df024a024464d404180fa0e0465f4025805e350c0178217002200a401286f3014100a6017821701aa15a402086cb0eea0484235846d00f633545f380be804b00bc10b85690af6004401782170de60f2c2b4850b007218cc01280ef117601dc5f3877507ca0f841ee817d00d200dc092809105d60c4404180c10051020e10b80ef0306350c041408b897612cc65d40838226051c065809714b6293450980b7118101a6017802518fa228a01cc02f042e2162008c02f042e1bcc3fb87bb168602bc0588025011613640668011000e03a2008c0d5079615a445d87bb0a1201a40518be71686085c3798775117e0f941ee80110706020c1344011879615a445d8be70836009410b873f0022040c06e8595046200e4175827f0621040e186816f033e059422c408b805e350c04540f7898612fc25b8cc081bb085c42a833702960372045c02f1686085c37980af0fee022c074c0f7027a2f02045c103005e02c41e5856911761eec0518be703da1dd41f283cb0ad222ec058802f042e022c0744103805e1eec10b86f30d9e09a2059c19d028207940cd81b30b3102865cb8099847e2eda04bc4b1070900e61e58231045a00e404c8386810b00e421182b080eb142406a83cb0ad202a41d78be7084a129a014c02f00520f2c2b488bb0a12035405080b3010a01d4081809680270674168801280d3010403440ad815a007a092c3cb022208da091c5f319d504861e585b107a10326064852e821b0f2c2c6810d07b60e2a035c06b1645045634786530c6d004e0a0801303c9044619e83390b29004e0cd8012821b176c6ac408b8796022a081c3f717cd03fe5368a690cda28b207bcb3f1651022e017820d011503a613481d70072020a06ec23101b9038637e81bc81bb20ac19a8260811708c4415833504c901f666b807c805f00bc063808b005e037403f8b9a81bb1fb4045c02f018e022a067c02710210326216838a817f190c2bf408b805e00cc0458ba900fe0ef45cc408b805e15c4152808b18fa00142b4803d079e020410d88590c8602cc293849f147d022e01980bf005e2f3c07f821b1a821c3401e85690eea0324045857a81930f2c2b48525117d02fe1db8ba8817704c432b842a815f0f2c11980870e6220ac19e885480d333543ba402f80d22c74057802f0c8e03c411784ca815f01a40578b9a805f01a458e8069005d02be6068069806602bc58d80bf00d102be05f88a30176029c1da8b19150a15c4152809308c2117c05740bb817e) (q (ReplayFast.packedGroup 6 0x12c001836e80030014000801901ea011400780038006005c4558004800700141228007008a06a40018018800f33cc06380048003000c00080051156017a001c147026a00046798045003a0012000c147000a00340048001000e051c0018037079a08440028647007e013405883f307fe023401c84df019100260268005016200540028647020200ec00580110002001c0a3800300660f341088041007e198c00d8023021e09cc0048047002607dc072878c8037001432381010076001c0208043003611a4023400b8002001c0a38003079a08440028647007e0134058800b0f460fe406d4015802a00aa005c045000a30dc00740018002002a00dc64d09760082007c3c1001100160168055001e005c01680490096001c020801b005e00d4002401b8002003c024804b000e0094005400f8092012c01687ab000b0f1400440018052009c01e8001000a015c022400580b20012000c001008d001600b80291156009a000c005005a000402d80268003009c00080291156005a000c245001e15c4018806100360894007872900761c6408f8d39003e000405a8032806300c401ec3bf001d00c6014869b008900a6002802c801f009c002804b018e00b2002c027001e00a4002400f80620f0c0074031803200c402e803d009e014403082270d6a18e434a86a300a600041de81eb09560112018c0050d5e0ef4018405d877a00140d88044809f008c002c04f002e0f0c00284b901e5003e025800f00ab0ef4022400f80aa1eac007800480ab003c09d402780ba0022007c3bd008a009c02e8009008202c4007802f0786012c02a8035893200d428e8d41043200cc07c8010803f007c029405d82ea018c1e0804501ea0172031c3c700950186013804080bf0dbc02540038082000c0174027800e012c1e3802680af0ff408340278012015c43d802680bb0f14016402782ea015c00480270402001202dc8ab0009015e003805680930f0c016403d807a012202cc0650031015e02583bf008900f608b803c80ab01143d5801680930474024403d823600f2002c005026d01460028cde809b0014551404b800a2eca024c0051979011e0028bae808b00145cd4043800a2d32020c005176900f60028ca6807700145ac4035800a2ec2019c005170500c60028cee805f00145d3402d800a2eb2015c005176d00660028b64802f00145c64011800a2dda005c005166d002658e800587720ed40028009174601c4037807910f62c92004c3b5000a01c403c84b9076a00140378b1906d60ed4002800900de001c00b8b1300162c8c0088b1480170ed4002806f014e2f3458c4009876a00245cc807f00120ed40158b1a80130ed4002800901ae002c03f8009076a001412289b6801700241da800a801300641da8ba30012001443d8c7680330024152802d000e009c25a8018805b002406380d080130ed4002802f0012001c1da8005048a0092015c06f000900261da800880330e5c5b8841b005600dc1e6803f00320dd2014c20f020a013200fc6a50b15001600283b7171e007c00e8b88803f00140a64019806200a2005c8a3000b00141db8b9d11560014004c3bb163100161db8009000a009c02f4005876e001400480b10016001c00c807900da240a00cc03d000e0ee4019400b876e0014004800b003201e408c8b6c80330edc1dc800901620eec5928a8507fa00ea005c1bd077203d401940098d5e0dca002c005076e033c00f887b16ce019c59c400581620edc1b98019000a00d4005803f079a16c4004400b801600b201ac035000b00b400283c70d6100b65428b0b007e0f340168009164900b62b8802c8033013c1db8373037a02c4002c39710220ff41b88005003100f632e800500b2034c1fe84d306f21ddc11a8109107d00562688014801320441cb837107fa00242838a9280770844323810901bd00d61fe8811072e0dc426980090069006608484d3003208543b78792807315fc65081230fbd00d627c850707fa006442788148037193400d402d86de2c92007c02d001d00ce59e8063164900c61028030803f0e5c00f40318a0e00c2007c00f072e1c143c2800500761e841ba400f87320f24382841f099e081401d800f0262116c04240318fbe03b200fc52f006e00fc01381e7193201240c0801f0e45003e1e484cf0e0a107c002800f07e20c72016c3cf005a0e5c102402d872e02941e584cf083e1e1405d85270196030c2cb401f8112007a014c3870a3202b200dc01b1726006c1dc8b8c804b0e5c1ca401b99e6006c0128043005100960168cf3003600945d2402d803600b46798ba2805b00b400d8a66805b006c1df8b9a8053006c6798b9a803700b400d8029005f01bc592402d803601c443d807880530ee400d402589aa04241ad863e80372ecc00d887b003600941fe8b41013100961e383c31879006e09a801d193d005e1dd8b26802b191c1088ce7178a02e2009c1430cb21874040400d818e04d2005c06d1655001e017800b001a0f4c2b480070ae200cc03488bb008e2f64281813500c22a1a008c1f101f500360198007001600bc5ec800c801700e431e800a801b016c5d3400b805e350c01780e7005e15c4019800700d200e4006803f002600440054013800e15c4019806900720034025802f0017002c00a83d3015615a41cf8025002622ba00ac3d30ad2) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20255 : (runProg 6 (evenMask 217) (s20255,get4 s20255 0) p20255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h38 h56 h68 h85 h94 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s20255 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4406 u56 56) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1111,(R (R Z5504 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u108 Z2156 108),(R Z6938 u104 104),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u108 Z3090 108)⟩,⟨⟨Z472,Z4646,Z472,Z472⟩,⟨(R u94 Z1345 94),(R (R Z5871 u56 56) u120 120),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2371,Z7209,Z2371,Z2371⟩,Z3297⟩,⟨⟨(R u94 Z707 94),Z5100,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1539 94),Z6564,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2579,Z7646,Z2579,Z2579⟩,Z3719⟩,⟨⟨(R Z878 u85 85),(R (R Z5308 u56 56) u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R (R Z6808 u4 4) u68 68) u85 85),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R (R Z2805 u102 102) u120 120),Z4140⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4462,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1151,(R (R Z5702 u56 56) u120 120),Z1151,Z1151⟩,⟨(R u108 Z2203 108),Z6973,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3155⟩,⟨⟨(R u27 Z522 27),Z4692,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1383 91),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2424,Z7303,Z2424,Z2424⟩,Z3384⟩,⟨⟨Z745,Z5154,Z745,Z745⟩,⟨(R u27 Z1558 27),(R (R Z6726 u4 4) u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2618,(R Z7803 u104 104),Z2618,Z2618⟩,Z3825⟩,⟨⟨Z931,(R (R Z5386 u56 56) u120 120),Z931,Z931⟩,⟨(R u101 Z1894 101),(R (R Z6844 u4 4) u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2931 121),Z4210⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4528,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1199,(R (R Z5779 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u108 Z2261 108),Z7022,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3201⟩,⟨⟨(R u108 Z595 108),(R (R Z5038 u56 56) u120 120),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1401 27),Z6068,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2451,Z7474,Z2451,Z2451⟩,Z3519⟩,⟨⟨Z774,Z5176,Z774,Z774⟩,⟨Z1626,(R (R Z6748 u4 4) u68 68),Z1626,Z1626⟩,Z2656,Z3876⟩,⟨⟨(R u91 Z982 91),Z5444,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u38 (R u37 Z1912 37) 38),(R (R Z6873 u4 4) u68 68),(R u38 (R u37 Z1912 37) 38),(R u38 (R u37 Z1912 37) 38)⟩,(R u57 Z2949 57),Z4278⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4584,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1249 u120 120),Z5835,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2310 101),Z7134,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3263⟩,⟨⟨Z671,Z5081,Z671,Z671⟩,⟨(R Z1468 u30 30),(R Z6320 u104 104),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u121 Z2519 121),Z7554,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3589⟩,⟨⟨(R u8 Z794 8),Z5206,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1657,(R (R Z6781 u4 4) u68 68),Z1657,Z1657⟩,(R Z2695 u120 120),Z4090⟩,⟨⟨Z1037,Z5474,Z1037,Z1037⟩,⟨(R u121 Z2102 121),Z6911,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2981 121),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4430,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u94 Z1132 94),(R (R Z5555 u56 56) u120 120),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2161,(R Z6946 u85 85),Z2161,Z2161⟩,(R u108 Z3098 108)⟩,⟨⟨Z492,(R (R Z4658 u56 56) u120 120),Z492,Z492⟩,⟨Z1357,(R (R Z5962 u4 4) u68 68),Z1357,Z1357⟩,⟨(R Z2379 u102 102),Z7251,(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u94 Z713 94),(R (R Z5111 u56 56) u120 120),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1543 94),(R Z6618 u104 104),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2585,(R Z7664 u104 104),Z2585,Z2585⟩,Z3752⟩,⟨⟨Z898,Z5317,Z898,Z898⟩,⟨Z1814,(R (R Z6819 u4 4) u68 68),Z1814,Z1814⟩,(R (R (R Z2829 u39 39) u53 53) u56 56),Z4154⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4470,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1173,Z5707,Z1173,Z1173⟩,⟨Z2222,Z6979,Z2222,Z2222⟩,(R Z3180 u30 30)⟩,⟨⟨(R u91 Z546 91),Z4708,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1388 91),(R (R Z6012 u4 4) u68 68),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2431,Z7383,Z2431,Z2431⟩,Z3433⟩,⟨⟨Z755,Z5160,Z755,Z755⟩,⟨(R u27 Z1565 27),(R (R Z6730 u4 4) u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2633,Z3854⟩,⟨⟨Z935,Z5395,Z935,Z935⟩,⟨(R u101 Z1898 101),(R (R Z6850 u4 4) u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2935 121),Z4226⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),Z4544,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u8 Z1204 8),(R (R Z5785 u56 56) u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z2265 108),Z7037,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3205⟩,⟨⟨(R u108 Z607 108),Z5066,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1421 91),Z6092,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2462 108),(R Z7491 u85 85),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3531⟩,⟨⟨Z778,Z5184,Z778,Z778⟩,⟨Z1631,(R (R Z6754 u4 4) u68 68),Z1631,Z1631⟩,Z2663,Z3881⟩,⟨⟨(R Z1012 u4 4),(R (R Z5450 u56 56) u120 120),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1995 101),(R (R Z6882 u4 4) u68 68),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2953 57),Z4288⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4594,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z5847 u56 56) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u101 Z2317 101),(R Z7149 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3268⟩,⟨⟨Z676,Z5085,Z676,Z676⟩,⟨(R u94 Z1483 94),(R Z6410 u85 85),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2537,(R Z7574 u85 85),Z2537,Z2537⟩,Z3596⟩,⟨⟨Z807,Z5219,Z807,Z807⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6789 u4 4) u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u101 Z2729 101),Z4104⟩,⟨⟨Z1044,Z5479,Z1044,Z1044⟩,⟨Z2117,(R Z6919 u85 85),Z2117,Z2117⟩,(R u57 (R u27 Z3014 27) 57),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4442,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u94 Z1136 94),(R (R Z5582 u56 56) u120 120),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R Z2191 u44 44),Z6953,(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z506,Z4668,Z506,Z506⟩,⟨(R u27 Z1371 27),(R (R Z5976 u4 4) u68 68),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2388,Z7278,Z2388,Z2388⟩,Z3320⟩,⟨⟨(R u94 Z717 94),Z5131,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1547 94),(R (R Z6716 u4 4) u68 68),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2589,(R Z7742 u104 104),Z2589,Z2589⟩,Z3760⟩,⟨⟨Z918,(R (R Z5359 u56 56) u120 120),Z918,Z918⟩,⟨Z1821,(R (R Z6825 u4 4) u68 68),Z1821,Z1821⟩,(R Z2854 u120 120),Z4166⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4498 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1183,Z5759,Z1183,Z1183⟩,⟨(R u108 Z2253 108),Z6995,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3192⟩,⟨⟨(R u91 Z557 91),(R (R Z4716 u56 56) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1393 91),Z6034,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2437,(R Z7420 u85 85),Z2437,Z2437⟩,Z3445⟩,⟨⟨Z760,Z5165,Z760,Z760⟩,⟨(R u91 Z1584 91),(R (R Z6736 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2644,Z3861⟩,⟨⟨(R u91 Z964 91),(R (R Z5404 u56 56) u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1903 101),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2941 121),Z4250⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4552,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u8 Z1213 8),Z5805,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u108 Z2269 108),(R Z7074 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3234⟩,⟨⟨Z621,Z5072,Z621,Z621⟩,⟨(R u91 Z1425 91),Z6180,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2473 108),Z7506,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3566⟩,⟨⟨Z783,(R (R Z5189 u56 56) u120 120),Z783,Z783⟩,⟨Z1640,(R (R Z6760 u4 4) u68 68),Z1640,Z1640⟩,Z2677,Z4060⟩,⟨⟨Z1016,Z5464,Z1016,Z1016⟩,⟨(R u101 Z1999 101),Z6892,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2973 121),Z4304⟩⟩,⟨⟨⟨(R u8 Z373 8),(R (R Z4608 u56 56) u120 120),(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5852,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2329,(R Z7180 u104 104),Z2329,Z2329⟩,Z3276⟩,⟨⟨Z684,Z5090,Z684,Z684⟩,⟨(R u94 Z1529 94),(R Z6464 u104 104),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2557,(R Z7593 u85 85),Z2557,Z2557⟩,Z3620⟩,⟨⟨Z819,Z5256,Z819,Z819⟩,⟨(R Z1759 u102 102),(R (R (R Z6793 u4 4) u68 68) u85 85),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2753,Z4116⟩,⟨⟨Z1096,Z5487,Z1096,Z1096⟩,⟨(R Z2141 u44 44),(R Z6924 u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 (R u91 Z3040 91) 121),Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4450,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1140,Z5685,Z1140,Z1140⟩,⟨(R u108 Z2197 108),(R Z6965 u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z510,(R (R Z4680 u56 56) u120 120),Z510,Z510⟩,⟨(R u91 Z1379 91),(R (R Z5984 u4 4) u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2406 u39 39) u45 45),Z7297,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3335⟩,⟨⟨Z728,Z5148,Z728,Z728⟩,⟨(R u94 Z1551 94),(R (R Z6721 u4 4) u68 68),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2593,Z7764,Z2593,Z2593⟩,Z3820⟩,⟨⟨Z924,Z5377,Z924,Z924⟩,⟨Z1847,(R (R Z6839 u4 4) u68 68),Z1847,Z1847⟩,Z2858,Z4184⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4516,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1195 u85 85),Z5772,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2257 108),Z7005,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u94 Z3197 94)⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4728,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1397 27),(R Z6052 u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2444,Z7450,Z2444,Z2444⟩,Z3463⟩,⟨⟨Z770,Z5172,Z770,Z770⟩,⟨(R u91 Z1596 91),(R (R Z6742 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2649,Z3868⟩,⟨⟨(R u91 Z973 91),(R (R Z5413 u56 56) u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u38 (R u37 Z1908 37) 38),(R (R Z6869 u4 4) u68 68),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,(R u121 Z2945 121),Z4264⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4566,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1229,(R (R Z5813 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u108 Z2273 108),Z7115,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3258⟩,⟨⟨Z665,Z5077,Z665,Z665⟩,⟨(R u91 Z1429 91),Z6212,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2485 u104 104),Z7528,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3572⟩,⟨⟨Z789,Z5193,Z789,Z789⟩,⟨(R u94 Z1647 94),(R (R (R Z6771 u4 4) u68 68) u104 104),(R u94 Z1647 94),(R u94 Z1647 94)⟩,Z2687,Z4078⟩,⟨⟨Z1028,Z5468,Z1028,Z1028⟩,⟨(R u57 Z2067 57),Z6903,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2977 121),Z4320⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4620,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1329 u30 30),(R (R Z5863 u56 56) u120 120),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2348,Z7192,Z2348,Z2348⟩,Z3291⟩,⟨⟨Z701,Z5095,Z701,Z701⟩,⟨(R u94 Z1535 94),Z6556,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2573,(R Z7620 u85 85),Z2573,Z2573⟩,Z3713⟩,⟨⟨(R Z829 u72 72),Z5296,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1763 u102 102),(R (R Z6800 u4 4) u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R (R Z2800 u102 102) u120 120),Z4130⟩,⟨⟨Z1102,Z5493,Z1102,Z1102⟩,⟨Z2148,Z6932,Z2148,Z2148⟩,Z3074,Z4384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z4408 u56 56) u120 120),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1114,(R (R Z5505 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u108 Z2157 108),Z6940,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u108 Z3092 108)⟩,⟨⟨Z475,Z4648,Z475,Z475⟩,⟨(R u94 Z1350 94),(R (R Z5954 u4 4) u68 68),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2374,Z7211,Z2374,Z2374⟩,Z3300⟩,⟨⟨(R u94 Z709 94),Z5101,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1540 94),(R Z6570 u104 104),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2580,Z7649,Z2580,Z2580⟩,Z3721⟩,⟨⟨Z883,Z5310,Z883,Z883⟩,⟨Z1801,(R (R (R (R Z6810 u4 4) u68 68) u85 85) u104 104),Z1801,Z1801⟩,Z2806,Z4144⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4464,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1152,(R (R Z5703 u56 56) u120 120),Z1152,Z1152⟩,⟨(R u108 Z2205 108),Z6976,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3158⟩,⟨⟨(R u27 Z531 27),(R (R Z4694 u56 56) u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1384 91),(R (R (R Z6000 u4 4) u68 68) u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2427,(R Z7320 u85 85),Z2427,Z2427⟩,Z3386⟩,⟨⟨Z747,Z5155,Z747,Z747⟩,⟨(R u27 Z1559 27),(R (R Z6727 u4 4) u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2621,(R Z7807 u104 104),Z2621,Z2621⟩,Z3830⟩,⟨⟨Z932,Z5388,Z932,Z932⟩,⟨(R u101 Z1895 101),(R (R Z6845 u4 4) u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2932 121),Z4214⟩⟩,⟨⟨⟨Z247,Z4530,Z247,Z247⟩,⟨(R Z1200 u85 85),Z5780,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2262 108),Z7024,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u94 Z3202 94)⟩,⟨⟨(R u108 Z598 108),Z5057,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1402 27),(R Z6070 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2455,Z7478,Z2455,Z2455⟩,Z3524⟩,⟨⟨Z775,Z5177,Z775,Z775⟩,⟨(R Z1627 u30 30),(R (R Z6749 u4 4) u68 68),(R Z1627 u30 30),(R Z1627 u30 30)⟩,Z2657,Z3878⟩,⟨⟨Z989,Z5445,Z989,Z989⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R Z6875 u4 4) u68 68),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,(R u57 Z2950 57),Z4282⟩⟩,⟨⟨⟨(R u8 Z357 8),Z4586,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5837,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u101 Z2311 101),Z7135,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3264⟩,⟨⟨Z672,Z5082,Z672,Z672⟩,⟨(R Z1469 u30 30),Z6336,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2523 121),(R Z7568 u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3591⟩,⟨⟨(R u8 Z795 8),Z5212,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6783 u4 4) u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R Z2696 u120 120),Z4094⟩,⟨⟨(R Z1038 u68 68),Z5475,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u121 Z2106 121),Z6914,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2982 121),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4434,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1133,Z5557,Z1133,Z1133⟩,⟨Z2162,Z6947,Z2162,Z2162⟩,Z3100⟩,⟨⟨Z497,(R (R Z4660 u56 56) u120 120),Z497,Z497⟩,⟨(R u27 Z1363 27),(R (R Z5970 u4 4) u68 68),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2380 u102 102),Z7252,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u94 Z714 94),Z5112,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1544 94),(R (R Z6713 u4 4) u68 68),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2586,Z7673,Z2586,Z2586⟩,Z3754⟩,⟨⟨Z901,Z5319,Z901,Z901⟩,⟨Z1817,(R (R Z6820 u4 4) u68 68),Z1817,Z1817⟩,(R (R (R Z2830 u39 39) u53 53) u56 56),Z4156⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4474,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1180,(R (R Z5713 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u108 Z2250 108),Z6980,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3181 u30 30)⟩,⟨⟨(R u91 Z550 91),(R (R Z4710 u56 56) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1389 91),(R (R Z6018 u4 4) u68 68),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2432,Z7385,Z2432,Z2432⟩,Z3436⟩,⟨⟨Z757,(R (R Z5161 u56 56) u120 120),Z757,Z757⟩,⟨(R u27 Z1566 27),(R (R Z6733 u4 4) u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2639,Z3858⟩,⟨⟨Z936,(R (R Z5399 u56 56) u120 120),Z936,Z936⟩,⟨(R u101 Z1899 101),(R (R Z6852 u4 4) u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2936 121),(R (R Z4238 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),Z4546,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1206,Z5796,Z1206,Z1206⟩,⟨(R u108 Z2266 108),Z7038,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3211⟩,⟨⟨(R u108 Z610 108),(R (R Z5069 u56 56) u120 120),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1422 91),Z6132,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2465,(R Z7495 u85 85),Z2465,Z2465⟩,Z3539⟩,⟨⟨(R u8 Z779 8),Z5185,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u94 Z1634 94),(R (R Z6755 u4 4) u68 68),(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2667,Z3886⟩,⟨⟨(R Z1013 u4 4),Z5451,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1996 101),Z6885,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2954 57),Z4292⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4596,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5848 u56 56) u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2320 101),Z7173,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3270⟩,⟨⟨Z678,Z5086,Z678,Z678⟩,⟨(R Z1499 u85 85),(R Z6412 u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2544,(R Z7575 u85 85),Z2544,Z2544⟩,Z3613⟩,⟨⟨Z809,Z5220,Z809,Z809⟩,⟨Z1712,(R (R Z6790 u4 4) u68 68),Z1712,Z1712⟩,(R u101 Z2732 101),(R (R Z4106 u56 56) u120 120)⟩,⟨⟨(R (R Z1065 u5 5) u53 53),Z5481,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2135,Z6920,Z2135,Z2135⟩,(R u57 (R u27 Z3015 27) 57),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4444,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1137,(R (R Z5634 u56 56) u120 120),Z1137,Z1137⟩,⟨(R Z2193 u44 44),Z6956,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z3118 57)⟩,⟨⟨Z507,Z4670,Z507,Z507⟩,⟨(R u27 Z1374 27),(R (R (R Z5978 u4 4) u68 68) u85 85),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2389,Z7279,Z2389,Z2389⟩,Z3321⟩,⟨⟨Z719,(R (R Z5134 u56 56) u120 120),Z719,Z719⟩,⟨(R u94 Z1548 94),(R (R Z6717 u4 4) u68 68),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2590,(R Z7745 u104 104),Z2590,Z2590⟩,Z3762⟩,⟨⟨Z920,Z5360,Z920,Z920⟩,⟨Z1824,(R (R Z6826 u4 4) u68 68),Z1824,Z1824⟩,(R Z2855 u120 120),(R (R Z4174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4500 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1184,(R (R Z5764 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u108 Z2254 108),Z6996,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u94 Z3193 94)⟩,⟨⟨(R u91 Z558 91),(R (R Z4718 u56 56) u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1394,Z6036,Z1394,Z1394⟩,⟨Z2438,(R Z7426 u104 104),Z2438,Z2438⟩,Z3446⟩,⟨⟨Z761,(R (R Z5168 u56 56) u120 120),Z761,Z761⟩,⟨(R u91 Z1585 91),(R (R Z6738 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2645,Z3862⟩,⟨⟨(R u91 Z967 91),Z5405,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R (R Z6860 u4 4) u68 68) u104 104),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,(R u121 Z2942 121),Z4254⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z4554,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u8 Z1215 8),(R (R Z5807 u56 56) u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2270 108),(R Z7097 u85 85),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3239⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z5073,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1426 91),Z6194,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2474 108),Z7509,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3568⟩,⟨⟨Z784,Z5190,Z784,Z784⟩,⟨(R u94 Z1643 94),(R (R Z6764 u4 4) u68 68),(R u94 Z1643 94),(R u94 Z1643 94)⟩,Z2681,Z4062⟩,⟨⟨Z1019,Z5465,Z1019,Z1019⟩,⟨(R u101 Z2000 101),Z6898,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2974 121),Z4310⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4614,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5853 u56 56) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2341,Z7182,Z2341,Z2341⟩,Z3277⟩,⟨⟨Z686,Z5092,Z686,Z686⟩,⟨(R u94 Z1530 94),Z6536,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2560,(R Z7594 u85 85),Z2560,Z2560⟩,Z3649⟩,⟨⟨Z822,Z5275,Z822,Z822⟩,⟨(R Z1760 u102 102),(R (R Z6794 u4 4) u68 68),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2771,Z4120⟩,⟨⟨Z1098,Z5488,Z1098,Z1098⟩,⟨(R u108 Z2144 108),Z6926,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 (R u91 Z3041 91) 121),Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4454 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1141 94),Z5696,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u108 Z2198 108),(R Z6968 u85 85),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z511,Z4684,Z511,Z511⟩,⟨(R u91 Z1380 91),(R (R Z5990 u4 4) u68 68),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2414,Z7298,Z2414,Z2414⟩,Z3337⟩,⟨⟨Z733,Z5150,Z733,Z733⟩,⟨(R u94 Z1552 94),(R (R Z6722 u4 4) u68 68),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2594,(R Z7770 u104 104),Z2594,Z2594⟩,Z3822⟩,⟨⟨Z925,(R (R Z5378 u56 56) u120 120),Z925,Z925⟩,⟨(R u108 Z1852 108),(R (R (R Z6840 u4 4) u68 68) u104 104),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u57 Z2917 57),Z4190⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4518,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1196 u85 85),Z5774,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2258 108),Z7008,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3198⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4730,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1398 27),Z6056,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2445,(R Z7462 u104 104),Z2445,Z2445⟩,Z3465⟩,⟨⟨Z771,Z5173,Z771,Z771⟩,⟨(R u91 Z1597 91),(R (R Z6744 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2650,Z3873⟩,⟨⟨(R u91 Z977 91),(R (R Z5414 u56 56) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u38 (R u37 Z1909 37) 38),(R (R Z6870 u4 4) u68 68),(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,Z2946,Z4270⟩⟩,⟨⟨⟨(R Z350 u72 72),(R (R Z4574 u56 56) u120 120),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1232,(R (R Z5819 u56 56) u120 120),Z1232,Z1232⟩,⟨(R u108 Z2274 108),Z7116,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3259⟩,⟨⟨Z666,Z5078,Z666,Z666⟩,⟨(R u91 Z1430 91),Z6254,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2488,Z7529,Z2488,Z2488⟩,Z3575⟩,⟨⟨Z790,Z5201,Z790,Z790⟩,⟨(R u94 Z1648 94),(R (R Z6773 u4 4) u68 68),(R u94 Z1648 94),(R u94 Z1648 94)⟩,Z2688,Z4082⟩,⟨⟨Z1030,(R (R Z5469 u56 56) u120 120),Z1030,Z1030⟩,⟨(R u121 Z2093 121),(R Z6904 u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2978 121),Z4326⟩⟩,⟨⟨⟨Z455,Z4622,Z455,Z455⟩,⟨(R Z1330 u30 30),(R (R Z5864 u56 56) u120 120),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2358,Z7196,Z2358,Z2358⟩,Z3293⟩,⟨⟨(R u94 Z703 94),Z5096,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1536 94),Z6558,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2574,(R Z7629 u85 85),Z2574,Z2574⟩,Z3715⟩,⟨⟨(R u1 Z836 1),Z5301,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1765,(R (R Z6802 u4 4) u68 68),Z1765,Z1765⟩,(R (R Z2802 u102 102) u120 120),Z4132⟩,⟨⟨Z1105,Z5496,Z1105,Z1105⟩,⟨Z2150,(R Z6933 u85 85),Z2150,Z2150⟩,(R Z3075 u44 44),Z4386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4412,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1117 u30 30),Z5530,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R u108 Z2158 108),Z6941,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u108 Z3094 108)⟩,⟨⟨Z478,Z4650,Z478,Z478⟩,⟨(R u94 Z1351 94),(R (R Z5956 u4 4) u68 68),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R Z2376 u102 102),(R Z7217 u85 85),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3302⟩,⟨⟨(R u94 Z711 94),Z5106,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1541 94),(R Z6572 u104 104),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2583,Z7650,Z2583,Z2583⟩,Z3722⟩,⟨⟨Z894,Z5312,Z894,Z894⟩,⟨Z1812,(R (R (R Z6815 u4 4) u68 68) u85 85),Z1812,Z1812⟩,Z2824,Z4146⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4466,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1158,(R (R Z5704 u56 56) u120 120),Z1158,Z1158⟩,⟨Z2207,Z6977,Z2207,Z2207⟩,Z3161⟩,⟨⟨(R u91 Z541 91),(R (R Z4696 u56 56) u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1385 91),(R (R Z6006 u4 4) u68 68),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2429,Z7333,Z2429,Z2429⟩,Z3388⟩,⟨⟨Z752,Z5158,Z752,Z752⟩,⟨(R u27 Z1560 27),(R (R Z6728 u4 4) u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2626,(R Z7811 u104 104),Z2626,Z2626⟩,Z3833⟩,⟨⟨Z933,Z5390,Z933,Z933⟩,⟨(R u101 Z1896 101),(R (R Z6847 u4 4) u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2933 121),Z4218⟩⟩,⟨⟨⟨(R u8 Z261 8),(R (R Z4538 u56 56) u120 120),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1201,(R (R Z5783 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u108 Z2263 108),Z7026,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u94 Z3203 94)⟩,⟨⟨Z603,Z5058,Z603,Z603⟩,⟨(R u27 Z1403 27),(R Z6072 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2460 u44 44),Z7482,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3525⟩,⟨⟨Z776,Z5181,Z776,Z776⟩,⟨(R Z1628 u30 30),(R (R Z6750 u4 4) u68 68),(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2661,Z3879⟩,⟨⟨Z1002,Z5447,Z1002,Z1002⟩,⟨(R u38 (R u37 Z1914 37) 38),(R (R Z6877 u4 4) u68 68),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,(R u57 Z2951 57),Z4284⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4588,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5841,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u101 Z2313 101),(R Z7137 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3265⟩,⟨⟨Z673,Z5083,Z673,Z673⟩,⟨(R Z1470 u30 30),Z6362,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2525 121),(R Z7572 u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3593⟩,⟨⟨Z796,Z5214,Z796,Z796⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6785 u4 4) u68 68) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2698 u120 120),Z4096⟩,⟨⟨(R Z1040 u68 68),(R (R Z5477 u56 56) u120 120),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u121 Z2109 121),Z6916,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 (R u27 Z3003 27) 57),Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4436,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1134,Z5564,Z1134,Z1134⟩,⟨Z2168,Z6949,Z2168,Z2168⟩,Z3105⟩,⟨⟨Z499,Z4664,Z499,Z499⟩,⟨(R u27 Z1364 27),(R (R Z5972 u4 4) u68 68),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2381 u102 102),Z7254,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R Z3315 u120 120)⟩,⟨⟨Z715,Z5113,Z715,Z715⟩,⟨(R u94 Z1545 94),(R (R Z6714 u4 4) u68 68),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2587,Z7675,Z2587,Z2587⟩,Z3755⟩,⟨⟨Z911,Z5320,Z911,Z911⟩,⟨Z1818,(R (R (R Z6821 u4 4) u68 68) u104 104),Z1818,Z1818⟩,Z2850,Z4162⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4478,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1181,(R (R Z5734 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u108 Z2251 108),Z6981,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u91 Z554 91),(R (R Z4712 u56 56) u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1390 91),(R (R Z6020 u4 4) u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2433,(R Z7398 u85 85),Z2433,Z2433⟩,Z3437⟩,⟨⟨Z758,Z5162,Z758,Z758⟩,⟨(R u27 Z1570 27),(R (R Z6734 u4 4) u68 68),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2641,Z3859⟩,⟨⟨(R u27 Z941 27),Z5401,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1901 101),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2939 121),(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),Z4548,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u8 Z1207 8),(R (R Z5798 u56 56) u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2267 108),Z7047,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3219⟩,⟨⟨(R Z612 u68 68),Z5070,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1423 91),Z6136,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2467 108),(R Z7498 u85 85),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3563⟩,⟨⟨Z780,(R (R Z5187 u56 56) u120 120),Z780,Z780⟩,⟨(R u94 Z1635 94),(R (R (R Z6756 u4 4) u68 68) u104 104),(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2675,Z4052⟩,⟨⟨(R Z1014 u4 4),Z5452,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1997 101),Z6886,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2955 57),(R (R Z4298 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u8 Z368 8),Z4598,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5849 u56 56) u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2322 101),Z7174,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3271⟩,⟨⟨Z680,Z5087,Z680,Z680⟩,⟨(R u94 Z1527 94),Z6454,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2553,(R Z7576 u85 85),Z2553,Z2553⟩,Z3616⟩,⟨⟨Z813,Z5221,Z813,Z813⟩,⟨Z1726,(R (R Z6791 u4 4) u68 68),Z1726,Z1726⟩,(R u101 Z2734 101),(R (R Z4108 u56 56) u120 120)⟩,⟨⟨(R (R Z1066 u5 5) u53 53),Z5485,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R Z2138 u44 44),Z6922,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4354 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4446,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 Z1138 94),Z5670,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R Z2194 u44 44),(R Z6959 u85 85),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3132 121)⟩,⟨⟨Z508,Z4672,Z508,Z508⟩,⟨(R u27 Z1377 27),(R (R (R Z5980 u4 4) u68 68) u85 85),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2392,Z7280,Z2392,Z2392⟩,Z3326⟩,⟨⟨Z724,Z5135,Z724,Z724⟩,⟨(R u94 Z1549 94),(R (R (R Z6718 u4 4) u68 68) u85 85),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2591,Z7754,Z2591,Z2591⟩,Z3763⟩,⟨⟨Z922,Z5361,Z922,Z922⟩,⟨Z1830,(R (R Z6827 u4 4) u68 68),Z1830,Z1830⟩,(R Z2856 u120 120),(R (R Z4176 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4512,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,Z5766,Z1193,Z1193⟩,⟨(R u108 Z2255 108),Z6998,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u94 Z3194 94)⟩,⟨⟨Z560,(R (R Z4720 u56 56) u120 120),Z560,Z560⟩,⟨(R u27 Z1395 27),Z6044,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2439,Z7432,Z2439,Z2439⟩,Z3447⟩,⟨⟨Z764,Z5170,Z764,Z764⟩,⟨(R u91 Z1586 91),(R (R Z6739 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2646,Z3863⟩,⟨⟨(R u91 Z970 91),Z5409,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u38 (R u37 Z1906 37) 38),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u38 (R u37 Z1906 37) 38),(R u38 (R u37 Z1906 37) 38)⟩,(R u121 Z2943 121),Z4256⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4558,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u8 Z1218 8),(R (R Z5811 u56 56) u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2271 108),Z7108,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3251⟩,⟨⟨Z645,Z5074,Z645,Z645⟩,⟨(R u91 Z1427 91),Z6196,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2477,Z7525,Z2477,Z2477⟩,Z3569⟩,⟨⟨(R u8 Z785 8),Z5191,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u94 Z1644 94),(R (R Z6767 u4 4) u68 68),(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2682,Z4070⟩,⟨⟨Z1022,Z5466,Z1022,Z1022⟩,⟨(R u8 Z2029 8),Z6901,(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R u121 Z2975 121),Z4312⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4616,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5854,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2342,Z7188,Z2342,Z2342⟩,Z3280⟩,⟨⟨Z689,Z5093,Z689,Z689⟩,⟨(R u94 Z1533 94),(R Z6538 u104 104),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2568,(R Z7595 u85 85),Z2568,Z2568⟩,Z3707⟩,⟨⟨(R Z824 u72 72),(R (R Z5281 u56 56) u120 120),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1761 u102 102),(R (R Z6796 u4 4) u68 68),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2784,Z4122⟩,⟨⟨Z1099,Z5491,Z1099,Z1099⟩,⟨(R u108 Z2145 108),Z6927,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3052,Z4376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4456 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1144 u85 85),(R (R Z5698 u56 56) u120 120),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u108 Z2200 108),(R Z6970 u85 85),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z512,Z4686,Z512,Z512⟩,⟨(R u91 Z1381 91),(R (R Z5992 u4 4) u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2418,(R Z7299 u104 104),Z2418,Z2418⟩,Z3339⟩,⟨⟨Z737,Z5152,Z737,Z737⟩,⟨Z1553,(R (R (R Z6723 u4 4) u68 68) u104 104),Z1553,Z1553⟩,⟨Z2600,(R Z7772 u104 104),Z2600,Z2600⟩,Z3823⟩,⟨⟨Z929,Z5379,Z929,Z929⟩,⟨(R u108 Z1858 108),(R (R Z6842 u4 4) u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u57 Z2924 57),Z4202⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4522,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1197 u85 85),(R (R Z5775 u56 56) u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2259 108),(R Z7010 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u94 Z3199 94)⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4732,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1399 27),Z6062,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2449,(R Z7463 u104 104),Z2449,Z2449⟩,Z3508⟩,⟨⟨Z772,(R (R Z5174 u56 56) u120 120),Z772,Z772⟩,⟨(R u91 Z1598 91),(R (R Z6745 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2651,Z3874⟩,⟨⟨(R u91 Z979 91),Z5424,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u38 (R u37 Z1910 37) 38),(R (R Z6871 u4 4) u68 68),(R u38 (R u37 Z1910 37) 38),(R u38 (R u37 Z1910 37) 38)⟩,(R u57 Z2947 57),Z4272⟩⟩,⟨⟨⟨Z352,(R (R Z4576 u56 56) u120 120),Z352,Z352⟩,⟨Z1238,Z5821,Z1238,Z1238⟩,⟨(R u101 Z2304 101),(R Z7129 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3260⟩,⟨⟨Z668,Z5079,Z668,Z668⟩,⟨Z1446,Z6304,Z1446,Z1446⟩,⟨(R u57 Z2490 57),(R Z7540 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3578⟩,⟨⟨(R u8 Z791 8),(R (R Z5204 u56 56) u120 120),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1649,(R (R Z6779 u4 4) u68 68),Z1649,Z1649⟩,Z2693,Z4084⟩,⟨⟨Z1033,Z5470,Z1033,Z1033⟩,⟨(R u121 Z2096 121),Z6905,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2979 121),Z4328⟩⟩,⟨⟨⟨Z459,(R (R Z4634 u56 56) u120 120),Z459,Z459⟩,⟨Z1331,(R (R Z5869 u56 56) u120 120),Z1331,Z1331⟩,⟨Z2367,Z7197,Z2367,Z2367⟩,Z3294⟩,⟨⟨Z704,(R (R Z5098 u56 56) u120 120),Z704,Z704⟩,⟨(R u94 Z1537 94),Z6560,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2577,Z7643,Z2577,Z2577⟩,Z3716⟩,⟨⟨(R u65 Z859 65),Z5305,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1773,(R (R Z6803 u4 4) u68 68),Z1773,Z1773⟩,(R (R Z2803 u102 102) u120 120),Z4136⟩,⟨⟨Z1107,Z5497,Z1107,Z1107⟩,⟨(R u108 Z2154 108),Z6936,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R Z3076 u44 44),Z4396⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4426,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1121 u30 30),Z5552,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2160,Z6943,Z2160,Z2160⟩,(R u108 Z3095 108)⟩,⟨⟨Z488,Z4652,Z488,Z488⟩,⟨(R u94 Z1352 94),(R (R Z5958 u4 4) u68 68),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R Z2377 u102 102),Z7232,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3303⟩,⟨⟨Z712,Z5108,Z712,Z712⟩,⟨(R u94 Z1542 94),(R Z6616 u104 104),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2584,(R Z7652 u104 104),Z2584,Z2584⟩,Z3724⟩,⟨⟨Z896,Z5315,Z896,Z896⟩,⟨Z1813,(R (R (R Z6816 u4 4) u68 68) u85 85),Z1813,Z1813⟩,(R (R (R Z2827 u39 39) u53 53) u56 56),Z4150⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4468,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1164,Z5705,Z1164,Z1164⟩,⟨Z2211,Z6978,Z2211,Z2211⟩,Z3172⟩,⟨⟨(R u91 Z544 91),Z4704,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),(R (R Z6008 u4 4) u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2430,(R Z7372 u104 104),Z2430,Z2430⟩,Z3432⟩,⟨⟨Z754,Z5159,Z754,Z754⟩,⟨(R u27 Z1564 27),(R (R Z6729 u4 4) u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2632,Z7836,Z2632,Z2632⟩,Z3841⟩,⟨⟨Z934,Z5394,Z934,Z934⟩,⟨(R u101 Z1897 101),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2934 121),Z4222⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z4540 u56 56) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1202,(R (R Z5784 u56 56) u120 120),Z1202,Z1202⟩,⟨(R u108 Z2264 108),Z7035,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u94 Z3204 94)⟩,⟨⟨(R u108 Z604 108),Z5065,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1404 27),Z6088,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2461 u44 44),(R Z7489 u85 85),(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3530⟩,⟨⟨Z777,(R (R Z5183 u56 56) u120 120),Z777,Z777⟩,⟨(R Z1629 u30 30),(R (R Z6752 u4 4) u68 68),(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2662,Z3880⟩,⟨⟨Z1011,Z5448,Z1011,Z1011⟩,⟨(R u38 (R u37 Z1915 37) 38),(R (R Z6878 u4 4) u68 68),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,(R u57 Z2952 57),Z4286⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4590,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z5843 u56 56) u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u101 Z2316 101),Z7144,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3267⟩,⟨⟨Z675,(R (R Z5084 u56 56) u120 120),Z675,Z675⟩,⟨(R u94 Z1476 94),Z6364,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u121 Z2529 121),(R Z7573 u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3595⟩,⟨⟨Z806,Z5215,Z806,Z806⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6787 u4 4) u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2699 u120 120),Z4098⟩,⟨⟨(R Z1041 u68 68),Z5478,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z2112,Z6917,Z2112,Z2112⟩,(R u57 (R u27 Z3012 27) 57),Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4438,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u94 Z1135 94),Z5570,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2170,(R Z6951 u104 104),Z2170,Z2170⟩,(R u57 Z3106 57)⟩,⟨⟨Z501,Z4666,Z501,Z501⟩,⟨(R u27 Z1365 27),(R (R Z5974 u4 4) u68 68),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2382,(R Z7266 u104 104),Z2382,Z2382⟩,(R Z3316 u120 120)⟩,⟨⟨(R u94 Z716 94),Z5129,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1546 94),(R (R Z6715 u4 4) u68 68),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2588,Z7737,Z2588,Z2588⟩,Z3756⟩,⟨⟨Z913,Z5356,Z913,Z913⟩,⟨Z1819,(R (R Z6823 u4 4) u68 68),Z1819,Z1819⟩,(R Z2853 u120 120),Z4164⟩⟩,⟨⟨⟨Z88,Z4488,Z88,Z88⟩,⟨Z1182,(R (R Z5757 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u108 Z2252 108),(R Z6993 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u94 Z3188 94)⟩,⟨⟨(R u91 Z555 91),(R (R Z4714 u56 56) u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1391 91),(R (R Z6022 u4 4) u68 68),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2434,Z7408,Z2434,Z2434⟩,Z3443⟩,⟨⟨Z759,Z5163,Z759,Z759⟩,⟨(R u27 Z1572 27),(R (R (R Z6735 u4 4) u68 68) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2642,Z3860⟩,⟨⟨(R u27 Z945 27),Z5403,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1902 101),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2940 121),Z4246⟩⟩,⟨⟨⟨Z300,Z4550,Z300,Z300⟩,⟨(R u8 Z1209 8),Z5800,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2268 108),Z7072,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3233⟩,⟨⟨Z618,Z5071,Z618,Z618⟩,⟨(R u91 Z1424 91),Z6178,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2468 108),Z7502,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3564⟩,⟨⟨(R u8 Z782 8),(R (R Z5188 u56 56) u120 120),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u94 Z1636 94),(R (R Z6758 u4 4) u68 68),(R u94 Z1636 94),(R u94 Z1636 94)⟩,Z2676,Z4058⟩,⟨⟨(R Z1015 u4 4),Z5453,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1998 101),Z6891,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2956 57),(R (R Z4300 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u8 Z369 8),(R (R Z4606 u56 56) u120 120),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5850,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2325,Z7178,Z2325,Z2325⟩,Z3274⟩,⟨⟨Z682,Z5088,Z682,Z682⟩,⟨(R u94 Z1528 94),Z6456,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2554,(R (R Z7589 u85 85) u104 104),Z2554,Z2554⟩,Z3619⟩,⟨⟨Z816,Z5233,Z816,Z816⟩,⟨Z1752,(R (R Z6792 u4 4) u68 68),Z1752,Z1752⟩,(R u101 Z2740 101),Z4114⟩,⟨⟨Z1095,Z5486,Z1095,Z1095⟩,⟨(R Z2140 u44 44),Z6923,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4356 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4448,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u94 Z1139 94),(R (R Z5676 u56 56) u120 120),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R Z2195 u44 44),(R Z6961 u85 85),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z3136 121)⟩,⟨⟨Z509,(R (R Z4678 u56 56) u120 120),Z509,Z509⟩,⟨(R u91 Z1378 91),(R (R Z5982 u4 4) u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2401,Z7282,Z2401,Z2401⟩,Z3331⟩,⟨⟨Z726,Z5136,Z726,Z726⟩,⟨(R u94 Z1550 94),(R (R Z6719 u4 4) u68 68),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2592,Z7756,Z2592,Z2592⟩,Z3784⟩,⟨⟨Z923,Z5376,Z923,Z923⟩,⟨(R u108 Z1846 108),(R (R Z6828 u4 4) u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R Z2857 u120 120),Z4182⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4514,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1194,(R (R Z5770 u56 56) u120 120),Z1194,Z1194⟩,⟨(R u108 Z2256 108),(R Z7001 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3195⟩,⟨⟨(R Z588 u44 44),Z4724,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1396 27),(R Z6050 u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2443,Z7447,Z2443,Z2443⟩,Z3462⟩,⟨⟨Z768,Z5171,Z768,Z768⟩,⟨(R u91 Z1592 91),(R (R (R Z6740 u4 4) u68 68) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2647,Z3864⟩,⟨⟨(R u91 Z971 91),(R (R Z5412 u56 56) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u38 (R u37 Z1907 37) 38),(R (R (R Z6862 u4 4) u68 68) u104 104),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,(R u121 Z2944 121),Z4262⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4562,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1228,(R (R Z5812 u56 56) u120 120),Z1228,Z1228⟩,⟨(R u108 Z2272 108),Z7109,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3257⟩,⟨⟨Z647,Z5076,Z647,Z647⟩,⟨(R u91 Z1428 91),Z6210,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2480 108),Z7527,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3570⟩,⟨⟨(R u8 Z788 8),Z5192,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u94 Z1646 94),(R (R Z6769 u4 4) u68 68),(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2683,Z4072⟩,⟨⟨Z1026,Z5467,Z1026,Z1026⟩,⟨Z2064,Z6902,Z2064,Z2064⟩,(R u121 Z2976 121),Z4318⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4618,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,(R (R Z5857 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2345,(R Z7189 u85 85),Z2345,Z2345⟩,Z3283⟩,⟨⟨(R u94 Z700 94),Z5094,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1534 94),(R Z6540 u104 104),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2570,(R (R Z7606 u85 85) u104 104),Z2570,Z2570⟩,Z3708⟩,⟨⟨(R Z825 u72 72),Z5290,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1762,(R (R (R Z6798 u4 4) u68 68) u104 104),Z1762,Z1762⟩,Z2797,Z4126⟩,⟨⟨Z1101,Z5492,Z1101,Z1101⟩,⟨(R u108 Z2147 108),Z6928,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R Z3073 u44 44),Z4382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4460,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,Z5700,Z1148,Z1148⟩,⟨(R u108 Z2201 108),Z6972,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u27 Z518 27),Z4688,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1382 91),(R (R Z5994 u4 4) u68 68),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2420,Z7301,Z2420,Z2420⟩,Z3341⟩,⟨⟨Z739,(R (R Z5153 u56 56) u120 120),Z739,Z739⟩,⟨(R u27 Z1554 27),(R (R Z6725 u4 4) u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2616,(R Z7775 u104 104),Z2616,Z2616⟩,Z3824⟩,⟨⟨Z930,Z5383,Z930,Z930⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6843 u4 4) u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,(R u57 Z2929 57),Z4208⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4526,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1198 u85 85),Z5776,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2260 108),(R Z7013 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u94 Z3200 94)⟩,⟨⟨Z592,Z4960,Z592,Z592⟩,⟨(R u27 Z1400 27),Z6064,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2450,(R Z7467 u104 104),Z2450,Z2450⟩,Z3512⟩,⟨⟨Z773,Z5175,Z773,Z773⟩,⟨Z1606,(R (R Z6747 u4 4) u68 68),Z1606,Z1606⟩,Z2655,Z3875⟩,⟨⟨(R u91 Z980 91),Z5437,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u38 (R u37 Z1911 37) 38),(R (R Z6872 u4 4) u68 68),(R u38 (R u37 Z1911 37) 38),(R u38 (R u37 Z1911 37) 38)⟩,(R u57 Z2948 57),Z4274⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4582,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R Z1248 u72 72),Z5826,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2307 101),Z7133,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3262⟩,⟨⟨Z669,Z5080,Z669,Z669⟩,⟨Z1447,(R Z6318 u104 104),Z1447,Z1447⟩,⟨(R u121 Z2516 121),Z7553,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3579⟩,⟨⟨(R u8 Z792 8),Z5205,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1652,(R (R (R Z6780 u4 4) u68 68) u85 85),Z1652,Z1652⟩,(R Z2694 u120 120),Z4088⟩,⟨⟨(R Z1036 u68 68),Z5471,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u121 Z2100 121),Z6907,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2980 121),Z4330⟩⟩,⟨⟨⟨Z471,(R (R Z4636 u56 56) u120 120),Z471,Z471⟩,⟨(R u94 Z1344 94),(R (R Z5870 u56 56) u120 120),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2368,Z7205,Z2368,Z2368⟩,Z3296⟩,⟨⟨(R u94 Z705 94),Z5099,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1538 94),Z6562,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2578,(R Z7644 u104 104),Z2578,Z2578⟩,Z3718⟩,⟨⟨(R u65 Z866 65),(R (R Z5307 u56 56) u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1774,(R (R (R Z6806 u4 4) u68 68) u85 85),Z1774,Z1774⟩,(R Z2804 u102 102),Z4138⟩,⟨⟨Z1108,(R (R Z5503 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u108 Z2155 108),Z6937,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R Z3077 u44 44),Z4404⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20255 ok20255)
