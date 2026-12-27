import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s30630 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408153) (lf 57349) (lf 57349)) (node (lf 18144022470681) (lf 1035935129564659776) (lf 18144022470681) (lf 18144022470681)) (node (lf 869299194036617376) (lf 8264925063722461151272) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108608659625) (lf 120955809267726) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7379454317793297612932) (lf 3260747) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15503515811) (lf 963857191340261406) (lf 15503515811) (lf 15503515811)) (node (lf 16040845519) (lf 9298276008120105762874) (lf 16040845519) (lf 16040845519)) (node (lf 132507191861423) (lf 122056126218266) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 83417800140907063963435012) (lf 3416479) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131403519221927) (lf 9150395792063801491480) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698569883) (lf 8781343808202534502408) (lf 14698569883) (lf 14698569883)) (node (lf 13872528070710125199416) (lf 140750642741316) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 981871590655615122) (lf 1008913529518686238) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543157) (lf 8412616103305648078876) (lf 4362543157) (lf 4362543157)) (node (lf 140752589668572) (lf 8707655913298387664908) (lf 140752589668572) (lf 140752589668572)) (lf 70927023841377))) (node (node (node (lf 873787397950718084) (lf 3277089) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863954589) (lf 1008922877850550356) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670172896167502018) (lf 8486403086197690269736) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9150634525732254580904) (lf 8559982885914686996500) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918820095555379332) (lf 3539287) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318121824393) (lf 1008908580776837178) (lf 97318121824393) (lf 97318121824393)) (node (lf 14430134419) (lf 9298276015816687157320) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 8560280126788628873242) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7822230220957683957892) (lf 107214061830190) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1369129474381414440) (lf 9298194924635115274264) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 139103322218701) (lf 127552476479496) (lf 139103322218701) (lf 139103322218701)) (node (lf 8255266875) (lf 140750642741316) (lf 8255266875) (lf 8255266875))) (node (node (lf 10478164982626875817996) (lf 1116999921246863400) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12416524441) (lf 8486529180390187106332) (lf 12416524441) (lf 12416524441)) (node (lf 7315726437) (lf 140746884644876) (lf 7315726437) (lf 7315726437)) (lf 141304358904033))) (node (node (node (lf 13221601413) (lf 3391797) (lf 13221601413) (lf 13221601413)) (node (lf 7084274890716363292816) (lf 1117015865977405536) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 7047028745) (lf 8412616112101741101100) (lf 7047028745) (lf 7047028745)) (node (lf 2056427) (lf 120956211920916) (lf 2056427) (lf 2056427))) (node (node (lf 79724190736521) (lf 3539303) (lf 79724190736521) (lf 79724190736521)) (node (lf 15772000419) (lf 1008923973939626070) (lf 15772000419) (lf 15772000419)) (node (lf 134705007206549) (lf 8117197971152999383048) (lf 134705007206549) (lf 134705007206549)) (node (lf 1666398940121808978) (lf 130852622024736) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 14429708439) (lf 878287699444989976) (lf 14429708439) (lf 14429708439)) (node (lf 132503030833297) (lf 8486258964412544385052) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825364418591) (lf 8560280116893024223240) (lf 69825364418591) (lf 69825364418591)) (node (lf 14020102025499227619420) (lf 129757136912476) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 990879889489035404) (lf 954870335063883822) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4228341791) (lf 8412471989217083588638) (lf 4228341791) (lf 4228341791)) (node (lf 1099005867797004484) (lf 9445399576558056931342) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 9482770504547611443392))) (node (node (node (lf 22541666164741) (lf 3350935) (lf 22541666164741) (lf 22541666164741)) (node (lf 6778429481) (lf 1144052856904466556) (lf 6778429481) (lf 6778429481)) (node (lf 1794253) (lf 8412553066105004310580) (lf 1794253) (lf 1794253)) (node (lf 8855504637150434525356) (lf 8707854076080038838292) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1812111379) (lf 3424627) (lf 1812111379) (lf 1812111379)) (node (lf 129754184654988) (lf 6862900447727854010392) (lf 129754184654988) (lf 129754184654988)) (node (lf 122060220809366) (lf 7231790284410349322248) (lf 122060220809366) (lf 122060220809366)) (node (lf 7852564565) (lf 129754184122416) (lf 7852564565) (lf 7852564565))) (node (node (lf 6789122479188201341064) (lf 878300893853155356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 134152768102548) (lf 1080959578549895196) (lf 134152768102548) (lf 134152768102548)) (node (lf 9371950412022486253726) (lf 7231790286609372577804) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023726687) (lf 9445777921807710224476) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 122606352326811) (lf 1135014320561684532) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738356162593) (lf 9371846796239801221150) (lf 35738356162593) (lf 35738356162593)) (node (lf 1908841) (lf 8707655914397899292686) (lf 1908841) (lf 1908841)) (lf 3195149)))) (node (node (node (node (lf 286739) (lf 3162395) (lf 286739) (lf 286739)) (node (lf 53328528793625) (lf 1144021520621748288) (lf 53328528793625) (lf 53328528793625)) (node (lf 9445602264933327044768) (lf 9150395800859894513704) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835915977) (lf 130851414065166) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 122891) (lf 3244369) (lf 122891) (lf 122891)) (node (lf 8486285992611741450374) (lf 1144001176435408926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 22549364808) (lf 9371900862525073948744) (lf 22549364808) (lf 22549364808)) (node (lf 9372026984762366017742) (lf 107762474844186) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 99516071190675) (lf 3383707) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745419407) (lf 8486340027006813945880) (lf 11745419407) (lf 11745419407)) (node (lf 68725987057749) (lf 8707583853505326350344) (lf 68725987057749) (lf 68725987057749)) (node (lf 140754200461544) (lf 1933420) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1286173) (lf 1135014319085289502) (lf 1286173) (lf 1286173)) (node (lf 4362543129) (lf 8412670146501176623132) (lf 4362543129) (lf 4362543129)) (node (lf 140752589652128) (lf 122055186694156) (lf 140752589652128) (lf 140752589652128)) (lf 70927023611969))) (node (node (node (lf 73733) (lf 3375401) (lf 73733) (lf 73733)) (node (lf 106113677910161) (lf 1117009268907638868) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412670172895966150788) (lf 9371846801737359360040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315742819) (lf 87970862596116) (lf 7315742819) (lf 7315742819))) (node (node (lf 1171471) (lf 3342685) (lf 1171471) (lf 1171471)) (node (lf 128105521225897) (lf 1144016569598197818) (lf 128105521225897) (lf 128105521225897)) (node (lf 51132995624981) (lf 9150621011627589025888) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153054011731837160) (lf 1310752) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5838675991) (lf 109964250185800) (lf 5838675991) (lf 5838675991)) (node (lf 132503030849709) (lf 7895918118056491204636) (lf 132503030849709) (lf 132503030849709)) (node (lf 8265136760400524181660) (lf 8117450172732132589576) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980598971) (lf 8781641078763290329156) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682651) (lf 878307491996762156) (lf 121506840682651) (lf 121506840682651)) (node (lf 172631513350203) (lf 9150620974244193681436) (lf 172631513350203) (lf 172631513350203)) (node (lf 7315693637) (lf 8560289126291302236172) (lf 7315693637) (lf 7315693637)) (lf 141304224751841))) (node (node (node (lf 73735) (lf 3359031) (lf 73735) (lf 73735)) (node (lf 8265006124671624741008) (lf 131956697751652) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7047028745) (lf 9150611975841031946284) (lf 7047028745) (lf 7047028745)) (node (lf 1639370194860933164) (lf 8117450179329202356244) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 97316511015049) (lf 3178861) (lf 97316511015049) (lf 97316511015049)) (node (lf 128655344124076) (lf 1135030261064368224) (lf 128655344124076) (lf 128655344124076)) (node (lf 1098999269653364884) (lf 5460875831733246869512) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056419) (lf 107763951239216) (lf 2056419) (lf 2056419))) (node (node (lf 18143619751945) (lf 900827138058944536) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607889) (lf 7822194192156302082076) (lf 132504104607889) (lf 132504104607889)) (node (lf 140202833862871) (lf 8707863076682223829000) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180253) (lf 129757271130206) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 18144022421519) (lf 1116999921649516590) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523341855) (lf 8264925058224903012382) (lf 8523341855) (lf 8523341855)) (node (lf 7047274595) (lf 84671925010446) (lf 7047274595) (lf 7047274595)) (lf 3227907))) (node (node (node (lf 9740205152083657170950) (lf 3522881) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 10773348927599102148612) (lf 837755302262030364) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 1925327) (lf 9371846808334429126708) (lf 1925327) (lf 1925327)) (node (lf 1957999) (lf 8781695095570539806740) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (node (lf 61026184060943) (lf 9297870665461944008728) (lf 61026184060943) (lf 61026184060943)) (node (lf 8255152219) (lf 8559955857719852957704) (lf 8255152219) (lf 8255152219)) (node (lf 16712114405) (lf 8560280138883256778800) (lf 16712114405) (lf 16712114405))) (node (node (lf 828750302635278472) (lf 963877533110681628) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 466967) (lf 8412526031313100505116) (lf 466967) (lf 466967)) (node (lf 8657838175) (lf 84671790792716) (lf 8657838175) (lf 8657838175)) (node (lf 141304358985967) (lf 9445777922907221852254) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 87421577519247) (lf 954870335869190202) (lf 87421577519247) (lf 87421577519247)) (node (lf 11806492703664705568816) (lf 8486511167091189219358) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 66527500755017) (lf 120955809267726) (lf 66527500755017) (lf 66527500755017)) (lf 3326221)))) (node (node (node (node (lf 1335429) (lf 3293467) (lf 1335429) (lf 1335429)) (node (lf 53330676293661) (lf 1026930679290298440) (lf 53330676293661) (lf 53330676293661)) (node (lf 1859779) (lf 8412553059507934543912) (lf 1859779) (lf 1859779)) (node (lf 136904835899593) (lf 9445732842930482954254) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1206988890263601156) (lf 3375445) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3288670217) (lf 1035920282936459304) (lf 3288670217) (lf 3288670217)) (node (lf 22549364808) (lf 8486529204579442917448) (lf 22549364808) (lf 22549364808)) (node (lf 9372026984762097385646) (lf 8707745992987516633114) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 99516071190661) (lf 3277185) (lf 99516071190661) (lf 99516071190661)) (node (lf 8781505959783715618958) (lf 9371846792941266337816) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12839492374438441861204) (lf 8191147077034557440008) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 140754200363192) (lf 130856648556636) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 15944730714125) (lf 878300894658461736) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639513) (lf 8265105201110486532124) (lf 8120639513) (lf 8120639513)) (node (lf 15504023779) (lf 8191237151226128269324) (lf 15504023779) (lf 15504023779)) (lf 70926620958785))) (node (node (node (lf 4630618117) (lf 3440943) (lf 4630618117) (lf 4630618117)) (node (lf 123705863938201) (lf 1026938375871692886) (lf 123705863938201) (lf 123705863938201)) (node (lf 179227241021446) (lf 1080989266169593896) (lf 179227241021446) (lf 179227241021446)) (node (lf 16040960235) (lf 96766955749396) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365063) (lf 3375457) (lf 87420906365063) (lf 87420906365063)) (node (lf 1044936280432255142) (lf 1026930675867746376) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 12544200348022960848916) (lf 9371981942711529554020) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1153054011731804336) (lf 130852622024736) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 5838725143) (lf 123158389719136) (lf 5838725143) (lf 5838725143)) (node (lf 106114751783057) (lf 9150296715071022415900) (lf 106114751783057) (lf 106114751783057)) (node (lf 9298167940976408625308) (lf 8781532959386884407304) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16846119099) (lf 9445732872617296904260) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521223348365) (lf 1026927928967725100) (lf 88521223348365) (lf 88521223348365)) (node (lf 16845856923) (lf 1144046257217454108) (lf 16845856923) (lf 16845856923)) (node (lf 130307497681093) (lf 6493920524759159963662) (lf 130307497681093) (lf 130307497681093)) (lf 141304224555201))) (node (node (node (lf 188423) (lf 3506487) (lf 188423) (lf 188423)) (node (lf 1368227) (lf 131956831969382) (lf 1368227) (lf 1368227)) (node (lf 127556839309448) (lf 8412553062806469427246) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104396091627) (lf 8781532965983954173972) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 97317584773261) (lf 3342701) (lf 97317584773261) (lf 97317584773261)) (node (lf 3288702989) (lf 131956831551590) (lf 3288702989) (lf 3288702989)) (node (lf 1761367) (lf 7231763262812585050120) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8117450194722365145136) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345598996) (lf 1035935126880305176) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8855301943827497320592) (lf 9150359765465805717532) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 140202699612319) (lf 8781695088973470040072) (lf 140202699612319) (lf 140202699612319)) (node (lf 139104664527069) (lf 130857453863016) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 52228882915351) (lf 900827139937992756) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114341567) (lf 8412526032412612132894) (lf 17114341567) (lf 17114341567)) (node (lf 13208364209916567371814) (lf 8781343811501069385742) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3514795))) (node (node (node (lf 110511187370117) (lf 3227973) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154452519) (lf 1026906486611935260) (lf 3154452519) (lf 3154452519)) (node (lf 1053962173398220994) (lf 8486457139288823463994) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1648386740300103782) (lf 87971265249306) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 945840594210685075) (lf 3449251) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11142328850567662002214) (lf 8486258962213521129496) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 104576584825608357357961242) (lf 6493947543058389352456) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549845) (lf 8707863098672456384560) (lf 16980549845) (lf 16980549845))) (node (node (lf 32437673631771) (lf 131954482839580) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564857) (lf 7896044218846057807900) (lf 1564857) (lf 1564857)) (node (lf 6510321697) (lf 87970325725196) (lf 6510321697) (lf 6510321697)) (lf 140203773386943)) (node (node (lf 122608365592719) (lf 1116999922454822970) (lf 122608365592719) (lf 122608365592719)) (node (lf 11806492703664302850080) (lf 9150611968144450551838) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 66527500738601) (lf 130851414065166) (lf 66527500738601) (lf 66527500738601)) (lf 3293455)))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 1597575) (lf 1597575)) (node (lf 10625756967207516209176) (lf 1135017070347386952) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1459221259681832964) (lf 7379562412976084877352) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 132506789159081) (lf 84672327663636) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112710479126669) (lf 3408215) (lf 112710479126669) (lf 112710479126669)) (node (lf 7046766601) (lf 131952939237420) (lf 7046766601) (lf 7046766601)) (node (lf 6107586579) (lf 1080990367828721736) (lf 6107586579) (lf 6107586579)) (node (lf 132507192107185) (lf 127553684439066) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6641530511650192507012) (lf 107212853870620) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416622121) (lf 8486511163792654336024) (lf 35737416622121) (lf 35737416622121)) (node (lf 12839492374438441811996) (lf 107761266884616) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389615707) (lf 122058944790596) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129505521685) (lf 1008913530189774888) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622837) (lf 1080987066340999196) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 122055186694156) (lf 1876069) (lf 1876069)) (lf 141304359002337))) (node (node (node (lf 9463472261) (lf 3260721) (lf 9463472261) (lf 9463472261)) (node (lf 106113677861009) (lf 1144031966183538774) (lf 106113677861009) (lf 106113677861009)) (node (lf 7047028805) (lf 9298194933431208296488) (lf 7047028805) (lf 7047028805)) (node (lf 16040943843) (lf 8707655917696434176020) (lf 16040943843) (lf 16040943843))) (node (node (lf 927828394321764486) (lf 3408231) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11745468579) (lf 1144024266179592264) (lf 11745468579) (lf 11745468579)) (node (lf 121510330785941) (lf 5682227753418909384712) (lf 121510330785941) (lf 121510330785941)) (node (lf 958547) (lf 120957017227296) (lf 958547) (lf 958547))) (node (node (lf 14429659287) (lf 16107724944) (lf 14429659287) (lf 14429659287)) (node (lf 97318390276241) (lf 6641584557038233780252) (lf 97318390276241) (lf 97318390276241)) (node (lf 69825498701911) (lf 127552476479496) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889492573) (lf 8781713136357328388164) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 720662262378037388) (lf 1144021519279570988) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362592303) (lf 6641584558137745408030) (lf 4362592303) (lf 4362592303)) (node (lf 134706081079493) (lf 8191020979543525720078) (lf 134706081079493) (lf 134706081079493)) (lf 141303419248833))) (node (node (node (lf 11208302727) (lf 3440955) (lf 11208302727) (lf 11208302727)) (node (lf 6778363939) (lf 138554572824700) (lf 6778363939) (lf 6778363939)) (node (lf 876635) (lf 8486529190285791756334) (lf 876635) (lf 876635)) (node (lf 132507057627309) (lf 129752305074196) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 792721505079378060) (lf 3309935) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11879686285) (lf 6641530511643681980440) (lf 11879686285) (lf 11879686285)) (node (lf 14899929298) (lf 8707502788712033533960) (lf 14899929298) (lf 14899929298)) (node (lf 8121131061) (lf 8781532981377116962864) (lf 8121131061) (lf 8121131061))) (node (node (lf 88520954929289) (lf 1144021517937393688) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825639445) (lf 7379481341585722294300) (lf 3825639445) (lf 3825639445)) (node (lf 8265145767599913156766) (lf 78074720927756) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1153060609606910172) (lf 140753461313646) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 86441664369572614550798358) (lf 1026927929504596020) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819226783) (lf 8412553054010376405022) (lf 12819226783) (lf 12819226783)) (node (lf 1071984270166999206) (lf 96766553096206) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3211529))) (node (node (node (lf 110512261243017) (lf 3211591) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745435815) (lf 1144000076923781148) (lf 11745435815) (lf 11745435815)) (node (lf 15906611405) (lf 8486529196882861523002) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735783) (lf 8781442897289941483546) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 7896017195049270280216) (lf 12819243183) (lf 12819243183)) (node (lf 14832853147) (lf 8117261021547782684680) (lf 14832853147) (lf 14832853147)) (node (lf 16443416757) (lf 122058944790596) (lf 16443416757) (lf 16443416757))) (node (node (lf 102815008792731) (lf 878307491057238046) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564823) (lf 1080966175619760156) (lf 1564823) (lf 1564823)) (node (lf 141302345490653) (lf 96766418878476) (lf 141302345490653) (lf 141302345490653)) (lf 1153061708313116862)) (node (node (lf 8191210140627843104910) (lf 954870336271843392) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115288670369) (lf 8412490009113151242280) (lf 106115288670369) (lf 106115288670369)) (node (lf 13282196222757233557544) (lf 8560172033800502018062) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3195157))))) (node (node (node (node (node (lf 286725) (lf 3473689) (lf 286725) (lf 286725)) (node (lf 35736342749213) (lf 131954483134528) (lf 35736342749213) (lf 35736342749213)) (node (lf 1153027620231119024) (lf 9150368779262130241576) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136905372803303) (lf 122055320911886) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7379454317793767399558) (lf 3342667) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11745419399) (lf 1008893187614048286) (lf 11745419399) (lf 11745419399)) (node (lf 14966972559) (lf 8265042170506912530496) (lf 14966972559) (lf 14966972559)) (node (lf 140203773485231) (lf 127553684439066) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980732527781374738436) (lf 3441021) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015240155279) (lf 7896044216647034552344) (lf 105015240155279) (lf 105015240155279)) (node (lf 16846119067) (lf 9445426594857286320136) (lf 16846119067) (lf 16846119067)) (node (lf 1693423836756607032) (lf 1802332) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 981886983952629915) (lf 1035935127282958366) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825639449) (lf 1080973872201269276) (lf 3825639449) (lf 3825639449)) (node (lf 123709958095008) (lf 107761535320076) (lf 123709958095008) (lf 123709958095008)) (lf 70927023841345))) (node (node (node (lf 1089541) (lf 3326241) (lf 1089541) (lf 1089541)) (node (lf 88521357598865) (lf 1026937276360065108) (lf 88521357598865) (lf 88521357598865)) (node (lf 7822338331541218279556) (lf 1080973873006575656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9150666052578913616040) (lf 8707556838504631844884) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 918828891648401540) (lf 3490139) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 128104984289447) (lf 131953878761530) (lf 128104984289447) (lf 128104984289447)) (node (lf 8043744303020015894674) (lf 9372062992111659581512) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057856689) (lf 8707863086577828479002) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7822230220957885309060) (lf 107214464483380) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 97318524526761) (lf 6198817663272125448220) (lf 97318524526761) (lf 97318524526761)) (node (lf 139103322218653) (lf 129751499767816) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114833147) (lf 8191345268403510935620) (lf 17114833147) (lf 17114833147))) (node (node (lf 10478164982626875768844) (lf 1135014319756378152) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 16711622825) (lf 1080989265364287516) (lf 16711622825) (lf 16711622825)) (node (lf 7047258181) (lf 8560280119092047478796) (lf 7047258181) (lf 7047258181)) (lf 141304358904001))) (node (node (node (lf 13221666949) (lf 3424565) (lf 13221666949) (lf 13221666949)) (node (lf 8264866511433774596240) (lf 1135030264486920288) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 7047028805) (lf 8486403088396713525292) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 127553281785876) (lf 1941613) (lf 1941613))) (node (node (lf 88520417992845) (lf 3228009) (lf 88520417992845) (lf 88520417992845)) (node (lf 15772115117) (lf 131955757809750) (lf 15772115117) (lf 15772115117)) (node (lf 134704470204565) (lf 8190984947447971807240) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056437) (lf 8560280130087163756576) (lf 2056437) (lf 2056437))) (node (node (lf 7895918115861830975622) (lf 878300893584719896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751733905) (lf 1080956280014962716) (lf 106114751733905) (lf 106114751733905)) (node (lf 12913153249393756520478) (lf 8707854069482969071624) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 14020088513050675347548) (lf 130856648556636) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1302559) (lf 1008913530592428078) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 8486258965512056012830) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820260036) (lf 6493947546356924235790) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 9482761497348356702400))) (node (node (node (lf 40134926082057) (lf 3375425) (lf 40134926082057) (lf 40134926082057)) (node (lf 6778331141) (lf 711654512695427100) (lf 6778331141) (lf 6778331141)) (node (lf 1925325) (lf 8486340042399976734772) (lf 1925325) (lf 1925325)) (node (lf 9298240007368015970476) (lf 8781641052375011262484) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5570207763) (lf 3473779) (lf 5570207763) (lf 5570207763)) (node (lf 1433647) (lf 8264852997332330070040) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 81372987424776) (lf 1794139) (lf 1794139)) (node (lf 7852564533) (lf 130853695766576) (lf 7852564533) (lf 7852564533))) (node (node (lf 720660063086346376) (lf 878307490923020316) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 134152768102548) (lf 7379508363183486566428) (lf 134152768102548) (lf 134152768102548)) (node (lf 1843297) (lf 81373255860236) (lf 1843297) (lf 1843297)) (node (lf 14093889002893577404510) (lf 8781713149551467921500) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 88521357582479) (lf 1144021519816441908) (lf 88521357582479) (lf 88521357582479)) (node (lf 35737953509409) (lf 9150539910550412492830) (lf 35737953509409) (lf 35737953509409)) (node (lf 66527500755045) (lf 8781442890692871716878) (lf 66527500755045) (lf 66527500755045)) (lf 3244301)))) (node (node (node (node (lf 9518673074317735018500) (lf 3195163) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 53330676293663) (lf 954873085252239432) (lf 53330676293663) (lf 53330676293663)) (node (lf 1153027619828400288) (lf 7379535391378320605224) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 136905372803301) (lf 140747018862606) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 221195) (lf 3260753) (lf 221195) (lf 221195)) (node (lf 1384489) (lf 837761899331797032) (lf 1384489) (lf 1384489)) (node (lf 22549364808) (lf 9371909869724328706120) (lf 22549364808) (lf 22549364808)) (node (lf 9372026984762366017710) (lf 8117450182627737239578) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108257235091) (lf 3408255) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226767) (lf 9150422813661565763608) (lf 12819226767) (lf 12819226767)) (node (lf 53332555767837) (lf 7231916385199915925512) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410180968632) (lf 1949806) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 18143888236565) (lf 1144021518340046878) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120705081) (lf 1080980469271134236) (lf 8120705081) (lf 8120705081)) (node (lf 6913040483) (lf 127552744914956) (lf 6913040483) (lf 6913040483)) (lf 70926889590881))) (node (node (node (lf 4630585349) (lf 3457321) (lf 4630585349) (lf 4630585349)) (node (lf 123705863954577) (lf 1135023667417153620) (lf 123705863954577) (lf 123705863954577)) (node (lf 6912925769) (lf 8486511172588747358248) (lf 6912925769) (lf 6912925769)) (node (lf 8255283307) (lf 7231844334202947633172) (lf 8255283307) (lf 8255283307))) (node (node (lf 1215988393071165446) (lf 3162463) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 128104984289417) (lf 954873081829687368) (lf 128104984289417) (lf 128104984289417)) (node (lf 64327672045637) (lf 1080990369707769956) (lf 64327672045637) (lf 64327672045637)) (node (lf 9445818464107210014896) (lf 120957017227296) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2080563219) (lf 116561319952468) (lf 2080563219) (lf 2080563219)) (node (lf 106114751783081) (lf 8264852999531353325596) (lf 106114751783081) (lf 106114751783081)) (node (lf 9298167940976811344028) (lf 8191237149027105013768) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17114816747) (lf 8560289157077627813956) (lf 17114816747) (lf 17114816747))) (node (node (lf 86322065875085) (lf 900814488306286603) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414197357364863002) (lf 9298194926834138529820) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 7852564549) (lf 9445732841830971326476) (lf 7852564549) (lf 7852564549)) (lf 141304224751809))) (node (node (node (lf 1543626759) (lf 3408183) (lf 1543626759) (lf 1543626759)) (node (lf 8265006124671490523280) (lf 1117018065000661092) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 128106595131529) (lf 9150620983040286703660) (lf 128106595131529) (lf 128106595131529)) (node (lf 1639378441399517228) (lf 8191237155624174780436) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 97317584773263) (lf 3195245) (lf 97317584773263) (lf 97317584773263)) (node (lf 128655344107682) (lf 1144037460319125600) (lf 128655344107682) (lf 128655344107682)) (node (lf 1098995421161226388) (lf 5682236760618164142088) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056403) (lf 1441840) (lf 2056403) (lf 2056403))) (node (node (lf 31338296188949) (lf 954870333587488792) (lf 31338296188949) (lf 31338296188949)) (node (lf 7084346957107568115856) (lf 8264916049926136627228) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 123710025162911) (lf 8781650052977196253192) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224719085) (lf 130856782774366) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 34636831121423) (lf 1135014320159031342) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953575611) (lf 9150368773764572102686) (lf 12953575611) (lf 12953575611)) (node (lf 57731273482279) (lf 8191048001141289992206) (lf 57731273482279) (lf 57731273482279)) (lf 3252619))) (node (node (node (lf 9740205152083657170948) (lf 3547567) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 10773348927599370584068) (lf 900805697045331996) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 1794243) (lf 9150620987438333214772) (lf 1794243) (lf 1794243)) (node (lf 69826438324327) (lf 8781713109969049321492) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161191059) (lf 3375481) (lf 14161191059) (lf 14161191059)) (node (lf 61026049777679) (lf 6641584554839210524696) (lf 61026049777679) (lf 61026049777679)) (node (lf 6241869851) (lf 8707529810309797806088) (lf 6241869851) (lf 6241869851)) (node (lf 16712114389) (lf 8707854091473201627184) (lf 16712114389) (lf 16712114389))) (node (node (lf 828750302635262088) (lf 1008913529384468508) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 516119) (lf 8486313007608072929308) (lf 516119) (lf 516119)) (node (lf 6510338081) (lf 7231817308207136849932) (lf 6510338081) (lf 6510338081)) (node (lf 141304358887647) (lf 8781713150650979549278) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 105014032031887) (lf 963877535123947578) (lf 105014032031887) (lf 105014032031887)) (node (lf 11806492703664705568800) (lf 9150593953745941037086) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66527500754985) (lf 122055320911886) (lf 66527500754985) (lf 66527500754985)) (lf 3162383)))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 1597573) (lf 1597573)) (node (lf 53330676293657) (lf 1035937878545055816) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 8486340035802906968104) (lf 1613893) (lf 1613893)) (node (lf 136904835899561) (lf 8707908115977032499214) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1206988891270258698) (lf 3391829) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 7046832169) (lf 131952670801960) (lf 7046832169) (lf 7046832169)) (node (lf 1728595) (lf 1080989268317077576) (lf 1728595) (lf 1728595)) (node (lf 9372022478413690945710) (lf 8781532969282489057306) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117108257235077) (lf 3309953) (lf 117108257235077) (lf 117108257235077)) (node (lf 1450033) (lf 7896161310237346398232) (lf 1450033) (lf 1450033)) (node (lf 12839366271999406669852) (lf 8560081958509419560968) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056315) (lf 129757271130206) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069845) (lf 878307491728326696) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526453) (lf 9371909845535072895004) (lf 12953526453) (lf 12953526453)) (node (lf 15772459235) (lf 8560172032700990390284) (lf 15772459235) (lf 15772459235)) (lf 14167680482238421467200))) (node (node (node (lf 172037) (lf 3457327) (lf 172037) (lf 172037)) (node (lf 106113677893777) (lf 131955758227542) (lf 106113677893777) (lf 106113677893777)) (node (lf 179227241136134) (lf 9298185926231953539112) (lf 179227241136134) (lf 179227241136134)) (node (lf 15906726115) (lf 8117360107336654782484) (lf 15906726115) (lf 15906726115))) (node (node (lf 96217938927759) (lf 3490145) (lf 96217938927759) (lf 96217938927759)) (node (lf 1044931881915957384) (lf 1035937875122503752) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12544308438262509879316) (lf 1117024664285020260) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153054011597586608) (lf 107762877497376) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10268893331) (lf 125357412974692) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607919) (lf 9297870667660967264284) (lf 132504104607919) (lf 132504104607919)) (node (lf 1826911) (lf 9445615746041636225032) (lf 1826911) (lf 1826911)) (node (lf 9372081034554964132026) (lf 8707908145663846449220) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121506840682645) (lf 131954482970668) (lf 121506840682645) (lf 121506840682645)) (node (lf 137451705688218) (lf 9298275991627431346204) (lf 137451705688218) (lf 137451705688218)) (node (lf 134706081112293) (lf 81373390077966) (lf 134706081112293) (lf 134706081112293)) (lf 141303956250849))) (node (node (node (lf 319495) (lf 3522871) (lf 319495) (lf 319495)) (node (lf 1859747) (lf 1117019164512288870) (lf 1859747) (lf 1859747)) (node (lf 127556839309448) (lf 9150422825756193669166) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104396091621) (lf 120956211920916) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 97317584773257) (lf 3162479) (lf 97317584773257) (lf 97317584773257)) (node (lf 7315267629) (lf 1117019161089736806) (lf 7315267629) (lf 7315267629)) (node (lf 6376054867) (lf 78074452492296) (lf 6376054867) (lf 6376054867)) (node (lf 8389599349) (lf 8191237171017337569328) (lf 8389599349) (lf 8389599349))) (node (node (lf 10330428896601853558792) (lf 131954482806808) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8855301943827497287824) (lf 9297933718055750565916) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 140202699579599) (lf 9445777875628221857800) (lf 140202699579599) (lf 140202699579599)) (node (lf 9445872513900345131228) (lf 140753058660456) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 34636696870927) (lf 954870335466537012) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325103) (lf 8486313008707584557086) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777123) (lf 87970459942926) (lf 131407277777123) (lf 131407277777123)) (lf 3547567))) (node (node (node (lf 92919001391241) (lf 3293509) (lf 92919001391241) (lf 92919001391241)) (node (lf 6912548903) (lf 131951865495580) (lf 6912548903) (lf 6912548903)) (node (lf 14832738501) (lf 9150539925943575281722) (lf 14832738501) (lf 14832738501)) (node (lf 1648378493627318318) (lf 7231916395095520575514) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1220629) (lf 3473785) (lf 1220629) (lf 1220629)) (node (lf 91277957943850287122137102) (lf 9150341748868272947224) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14967087323) (lf 84671522357256) (lf 14967087323) (lf 14967087323)) (node (lf 16980549813) (lf 8781650074967428808752) (lf 16980549813) (lf 16980549813))) (node (node (lf 85232590831888008332066826) (lf 1116999920441557020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515687) (lf 8264979100320919928860) (lf 1515687) (lf 1515687)) (node (lf 70925010313249) (lf 7231844329804901122060) (lf 70925010313249) (lf 70925010313249)) (lf 1153061709118554334)) (node (node (lf 7010483411371519295630) (lf 1135014320964337722) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115691323553) (lf 9150620975343705309214) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139051561) (lf 107761669537806) (lf 57731139051561) (lf 57731139051561)) (lf 3326223)))) (node (node (node (node (lf 1335443) (lf 3440927) (lf 1335443) (lf 1335443)) (node (lf 88521357631641) (lf 1144024264971190283) (lf 88521357631641) (lf 88521357631641)) (node (lf 11953940565910847266820) (lf 7822320299542938452008) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 136904835670185) (lf 7231817312605183361044) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112711552868493) (lf 3424599) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339370061833) (lf 1008901983707070510) (lf 31339370061833) (lf 31339370061833)) (node (lf 14430150867) (lf 9150620998433449492552) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363561) (lf 129752707727386) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7822122132367603810436) (lf 107212988088350) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416605737) (lf 9150593950447406153752) (lf 35737416605737) (lf 35737416605737)) (node (lf 139103053766813) (lf 1114120) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615675) (lf 127556503011396) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129505521677) (lf 1026927928699289640) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526441) (lf 9150593952646429409308) (lf 12953526441) (lf 12953526441)) (node (lf 7315693667) (lf 127552744914956) (lf 7315693667) (lf 7315693667)) (lf 141304359002305))) (node (node (node (lf 10000343173) (lf 3309873) (lf 10000343173) (lf 10000343173)) (node (lf 123705863905425) (lf 1026943873429831776) (lf 123705863905425) (lf 123705863905425)) (node (lf 4899512329) (lf 9371981909726180720680) (lf 4899512329) (lf 4899512329)) (node (lf 16846282987) (lf 8781442893991406600212) (lf 16846282987) (lf 16846282987))) (node (node (lf 927837190414786694) (lf 3424615) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550791341) (lf 1008922874427998292) (lf 12550791341) (lf 12550791341)) (node (lf 117112149942421) (lf 76974940848136) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007715) (lf 122056528871456) (lf 1007715) (lf 1007715))) (node (node (lf 10671546515) (lf 136352529252472) (lf 10671546515) (lf 10671546515)) (node (lf 132503030833321) (lf 7379454319987958022172) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332690001951) (lf 129751499767816) (lf 53332690001951) (lf 53332690001951)) (node (lf 68727329366109) (lf 9445795923012080205892) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117288054694580748428) (lf 878300895061114926) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362592287) (lf 6862945487022662680606) (lf 4362592287) (lf 4362592287)) (node (lf 9003074085041039229124) (lf 8559955861018387841038) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 9482770506747171700960))) (node (node (node (lf 10134610055) (lf 3473723) (lf 10134610055) (lf 10134610055)) (node (lf 6778429475) (lf 139654084452478) (lf 6778429475) (lf 6778429475)) (node (lf 181426532859914) (lf 9298194936729743179822) (lf 181426532859914) (lf 181426532859914)) (node (lf 139104127590573) (lf 130851816718356) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 792721505079378056) (lf 3482023) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 15906250925) (lf 7895909108658213191704) (lf 15906250925) (lf 15906250925)) (node (lf 122060220809366) (lf 5682263782215928414216) (lf 122060220809366) (lf 122060220809366)) (node (lf 8389566565) (lf 120958090969136) (lf 8389566565) (lf 8389566565))) (node (node (lf 88520954912905) (lf 878288799225069596) (lf 88520954912905) (lf 88520954912905)) (node (lf 1387172460663054356) (lf 7822203199355556839452) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 9371954918371161194654) (lf 8559928838321111941132) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1139548161054703836) (lf 8560289170271767347292) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 86441664369572614550765582) (lf 1035935128759353396) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 8486340030305348829214) (lf 17114325167) (lf 17114325167)) (node (lf 127558852821158) (lf 8117360104038119899150) (lf 127558852821158) (lf 127558852821158)) (lf 3227913))) (node (node (node (lf 6198790635083801870468) (lf 3227975) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342766215) (lf 756691608480841758) (lf 11342766215) (lf 11342766215)) (node (lf 14832738445) (lf 9150611983537613340730) (lf 14832738445) (lf 14832738445)) (node (lf 132507192058031) (lf 107762474844186) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702671) (lf 8264952076524132401176) (lf 11879702671) (lf 11879702671)) (node (lf 14967070931) (lf 8191047997842755108872) (lf 14967070931) (lf 14967070931)) (node (lf 9298276040562678857908) (lf 127556503011396) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 102815008776339) (lf 900827138461597726) (lf 102815008776339) (lf 102815008776339)) (node (lf 1368215) (lf 9150422815860589019164) (lf 1368215) (lf 1368215)) (node (lf 123710025212065) (lf 96766418878476) (lf 123710025212065) (lf 123710025212065)) (lf 1148555359906676926)) (node (node (lf 8191210140627843072142) (lf 963877535526600768) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197695665) (lf 6641611585233067819048) (lf 141300197695665) (lf 141300197695665)) (node (lf 132506789404901) (lf 8707745986390446866446) (lf 132506789404901) (lf 132506789404901)) (lf 3227925))))) (node (node (node (node (node (lf 90119) (lf 3490073) (lf 90119) (lf 90119)) (node (lf 53328528793629) (lf 1116999922857476160) (lf 53328528793629) (lf 53328528793629)) (node (lf 1153027620231119008) (lf 6862999535715749363752) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132506789404873) (lf 127552879132686) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7379454317793767399556) (lf 3178833) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15503581351) (lf 1116979578671136798) (lf 15503581351) (lf 15503581351)) (node (lf 16040714383) (lf 9371846814931498893376) (lf 16040714383) (lf 16040714383)) (node (lf 140203773452463) (lf 129752707727386) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980840614172431630340) (lf 3539325) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 131404458762415) (lf 8264979098121896673304) (lf 131404458762415) (lf 131404458762415)) (node (lf 1810525) (lf 87970057289736) (lf 1810525) (lf 1810525)) (node (lf 1693419988130267192) (lf 1818718) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 981886983818403986) (lf 131954482855966) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639541) (lf 9150485866255372320796) (lf 8120639541) (lf 8120639541)) (node (lf 1153045214564941984) (lf 1146892) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023808609))) (node (node (node (lf 872488965) (lf 3195173) (lf 872488965) (lf 872488965)) (node (lf 106113677910169) (lf 1035944475614822484) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412634141899923931268) (lf 9150485872852442087464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 8781343814799604269076) (lf 1925227) (lf 1925227))) (node (node (lf 918828892453732493) (lf 3195229) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 128104447402121) (lf 1116994971833925690) (lf 128104447402121) (lf 128104447402121)) (node (lf 1744981) (lf 9372081006510169096264) (lf 1744981) (lf 1744981)) (node (lf 141303419347121) (lf 8781713113267584204826) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1237015) (lf 107214867136570) (lf 1237015) (lf 1237015)) (node (lf 106114751783085) (lf 6862900449926877265948) (lf 106114751783085) (lf 106114751783085)) (node (lf 139103053717661) (lf 130851011411976) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599019) (lf 8560280149878373056580) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521223397525) (lf 1144021519011135528) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622809) (lf 9150611967044938924060) (lf 16711622809) (lf 16711622809)) (node (lf 64328745918533) (lf 8707854071681992327180) (lf 64328745918533) (lf 64328745918533)) (lf 141304358772929))) (node (node (node (lf 1105927) (lf 3506485) (lf 1105927) (lf 1105927)) (node (lf 8265006124671624773784) (lf 1144037463741677664) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4899512329) (lf 1080973873275011116) (lf 4899512329) (lf 4899512329)) (node (lf 68726792478765) (lf 130851816718356) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 97316511015053) (lf 3309929) (lf 97316511015053) (lf 97316511015053)) (node (lf 102266259734690) (lf 1144031962760986710) (lf 102266259734690) (lf 102266259734690)) (node (lf 1098999269653364932) (lf 8559919828922833928200) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007267) (lf 8781650066171335786528) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 878304192119652376) (lf 1253401) (lf 1253401)) (node (lf 132504104607913) (lf 9150341751067296202780) (lf 132504104607913) (lf 132504104607913)) (node (lf 12913288357932669026334) (lf 8781641045777941495816) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 141304224768237) (lf 140752253354076) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 18144022454287) (lf 1026927929101942830) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228243487) (lf 9150341752166807830558) (lf 4228243487) (lf 4228243487)) (node (lf 1099008067021611204) (lf 84671925010446) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3162371))) (node (node (node (lf 9740205143286557491204) (lf 3408193) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6778429485) (lf 756690508969213980) (lf 6778429485) (lf 6778429485)) (node (lf 1695939) (lf 9150422829054728552500) (lf 1695939) (lf 1695939)) (node (lf 9298226494919463764140) (lf 8707863083279293595668) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10109185061857406386195) (lf 3506547) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 26941189316623) (lf 8412426949922274918424) (lf 26941189316623) (lf 26941189316623)) (node (lf 6376104027) (lf 8117233999950018412552) (lf 6376104027) (lf 6376104027)) (node (lf 7852433461) (lf 140749300564016) (lf 7852433461) (lf 7852433461))) (node (node (lf 828750302635278484) (lf 900827138327379996) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16376045716) (lf 7896017197248293535772) (lf 16376045716) (lf 16376045716)) (node (lf 6510338141) (lf 8117234002149041668108) (lf 6510338141) (lf 6510338141)) (node (lf 14093889002893577404478) (lf 8707908159957497610334) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 105014166282383) (lf 878307492936286266) (lf 105014166282383) (lf 105014166282383)) (node (lf 70922862469153) (lf 8265105202209998159902) (lf 70922862469153) (lf 70922862469153)) (node (lf 57731273498697) (lf 107761669537806) (lf 57731273498697) (lf 57731273498697)) (lf 3260685)))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 1106053) (lf 1106053)) (node (lf 35736342732825) (lf 963880284506996808) (lf 35736342732825) (lf 35736342732825)) (node (lf 1614019) (lf 7822257249148155150376) (lf 1614019) (lf 1614019)) (node (lf 132506789388489) (lf 8560280120191559106574) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155085) (lf 3293521) (lf 1155085) (lf 1155085)) (node (lf 2751782921) (lf 900812294115098664) (lf 2751782921) (lf 2751782921)) (node (lf 2752584) (lf 9150593976835685220424) (lf 2752584) (lf 2752584)) (node (lf 8855513644349823500462) (lf 8191237158922709663770) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516339658901) (lf 3441023) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452239) (lf 9297996766251510611992) (lf 16040452239) (lf 16040452239)) (node (lf 68725987057693) (lf 96766150443016) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754200461496) (lf 2097280) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 18143888236557) (lf 878296496611885096) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825541145) (lf 9150539909450900865052) (lf 3825541145) (lf 3825541145)) (node (lf 7181475939) (lf 129751768203276) (lf 7181475939) (lf 7181475939)) (lf 70926889590849))) (node (node (node (lf 1409392645) (lf 3522857) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454623) (lf 1144030866671910996) (lf 123708011454623) (lf 123708011454623)) (node (lf 179227241136200) (lf 9150593959243499175976) (lf 179227241136200) (lf 179227241136200)) (node (lf 8255299691) (lf 87970862596116) (lf 8255299691) (lf 8255299691))) (node (node (lf 1215997189164187654) (lf 3211615) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 128105521160329) (lf 963880281084444744) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132995510293) (lf 9150621013826612281444) (lf 51132995510293) (lf 51132995510293)) (node (lf 1085498367919587504) (lf 127554087092256) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5838659603) (lf 117660831580246) (lf 5838659603) (lf 5838659603)) (node (lf 97318524493969) (lf 8412426952121298173980) (lf 97318524493969) (lf 97318524493969)) (node (lf 9298167940976811278492) (lf 8560172030501967134728) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114816731) (lf 8707863109667572662340) (lf 17114816731) (lf 17114816731))) (node (node (lf 121506572230805) (lf 900827139401121836) (lf 121506572230805) (lf 121506572230805)) (node (lf 1414197357364863002) (lf 1117024659453181980) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 130307766132963) (lf 9445777877827245113356) (lf 130307766132963) (lf 130307766132963)) (lf 141304224686305))) (node (node (node (lf 2617368583) (lf 3424567) (lf 2617368583) (lf 2617368583)) (node (lf 1335331) (lf 1135032463510175844) (lf 1335331) (lf 1335331)) (node (lf 15570903236) (lf 1117024660526923820) (lf 15570903236) (lf 15570903236)) (node (lf 13429788191944845590572) (lf 8560172037099036901396) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 88520417976457) (lf 3244397) (lf 88520417976457) (lf 88520417976457)) (node (lf 128655344124066) (lf 131956697333860) (lf 128655344124066) (lf 128655344124066)) (node (lf 9003002017000365523092) (lf 6493893499862860808200) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1859795) (lf 129754184122416) (lf 1859795) (lf 1859795))) (node (node (lf 31338296188937) (lf 1008913529116033048) (lf 31338296188937) (lf 31338296188937)) (node (lf 8855301943827497320616) (lf 8486276978811053899804) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 140202833862815) (lf 9445732839631948070920) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719069) (lf 140752387571806) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 52229017165839) (lf 1144021519413788718) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575599) (lf 6862999530218191224862) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 8559982882616152113166) (lf 7449944167) (lf 7449944167)) (lf 3318163))) (node (node (node (lf 84122371432583) (lf 3178821) (lf 84122371432583) (lf 84122371432583)) (node (lf 10773348927599370633220) (lf 954848892573876252) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 1925315) (lf 9150485882748046737466) (lf 1925315) (lf 1925315)) (node (lf 61030076833839) (lf 87971265249306) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (node (lf 61027123585039) (lf 6862945483724127797272) (lf 61027123585039) (lf 61027123585039)) (node (lf 6376087579) (lf 8781316786604770230280) (lf 6376087579) (lf 6376087579)) (node (lf 16712114357) (lf 8781641067768174051376) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269787) (lf 1026927927893983260) (lf 1269787) (lf 1269787)) (node (lf 319511) (lf 9150395794262824747036) (lf 319511) (lf 319511)) (node (lf 70925010329633) (lf 84671790792716) (lf 70925010329633) (lf 70925010329633)) (lf 141304358756543)) (node (node (lf 122606218076303) (lf 1008913531397734458) (lf 122606218076303) (lf 122606218076303)) (node (lf 11806492703664705503264) (lf 9298167906335885885470) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 57731273269289) (lf 127552879132686) (lf 57731273269289) (lf 57731273269289)) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 1204359) (lf 1204359)) (node (lf 10625756950164884652056) (lf 131954818703432) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 55531042054213) (lf 9150422822457658785832) (lf 55531042054213) (lf 55531042054213)) (node (lf 136905372803273) (lf 8781713106670514438158) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9887652997285959254020) (lf 3490133) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3825541129) (lf 1116985076229275688) (lf 3825541129) (lf 3825541129)) (node (lf 5839167571) (lf 9150611991234194735176) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 120956614574106) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136316053) (lf 109964249595915) (lf 117110136316053) (lf 117110136316053)) (node (lf 26941189365801) (lf 8265105198911463276568) (lf 26941189365801) (lf 26941189365801)) (node (lf 12839492374438441861148) (lf 8707655911099364409352) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8523849851) (lf 130857453863016) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129237069837) (lf 900827139132686376) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622761) (lf 8412724189696705167388) (lf 12416622761) (lf 12416622761)) (node (lf 15504007331) (lf 8707745985290935238668) (lf 15504007331) (lf 15504007331)) (lf 14167680482238421270592))) (node (node (node (lf 4630683653) (lf 3178801) (lf 4630683653) (lf 4630683653)) (node (lf 123705863938193) (lf 1117010368419266646) (lf 123705863938193) (lf 123705863938193)) (node (lf 1646665) (lf 1080990365681238056) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 8191147083631627206676) (lf 16846266603) (lf 16846266603))) (node (node (lf 113810124972175) (lf 3514795) (lf 113810124972175) (lf 113810124972175)) (node (lf 1044936279962468488) (lf 131954818285640) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12544308438262509764628) (lf 1117024664419237990) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007733) (lf 8191237162221244547104) (lf 1007733) (lf 1007733))) (node (node (lf 10671562903) (lf 126456924602470) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849681) (lf 9371657643955939688476) (lf 132503030849681) (lf 132503030849681)) (node (lf 53332690034775) (lf 120955406614536) (lf 53332690034775) (lf 53332690034775)) (node (lf 2072701) (lf 8781695121958818873412) (lf 2072701) (lf 2072701))) (node (node (lf 121506840682637) (lf 1116999921515298860) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 9372062967922403770396) (lf 1564735) (lf 1564735)) (node (lf 130307766132933) (lf 7231790287708884205582) (lf 130307766132933) (lf 130307766132933)) (lf 141303956250817))) (node (node (node (lf 9597689991) (lf 3359035) (lf 9597689991) (lf 9597689991)) (node (lf 3020234787) (lf 1135033563021803622) (lf 3020234787) (lf 3020234787)) (node (lf 15570903176) (lf 9150485876150976970798) (lf 15570903176) (lf 15570903176)) (node (lf 132507057823917) (lf 122055723565076) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 720655664502898824) (lf 3211631) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 59926672416781) (lf 1135033559599251558) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376054807) (lf 8190993954647226564616) (lf 6376054807) (lf 6376054807)) (node (lf 8121131109) (lf 8560172052492199690288) (lf 8121131109) (lf 8121131109))) (node (node (lf 10330428900450345598984) (lf 1116999920173121560) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8855301943827363070096) (lf 9371720694350722990108) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 140202699579551) (lf 8781713103371979554824) (lf 140202699579551) (lf 140202699579551)) (node (lf 1153060609606975724) (lf 130857722298476) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 52228882915343) (lf 963877534721294388) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 9150395795362336374814) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777063) (lf 87970459942926) (lf 131407277777063) (lf 131407277777063)) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 3342661) (lf 110511187435657) (lf 110511187435657)) (node (lf 6912598055) (lf 1116978479159509020) (lf 6912598055) (lf 6912598055)) (node (lf 15906480325) (lf 8486511182484352008250) (lf 15906480325) (lf 15906480325)) (node (lf 1648386740300103726) (lf 96767358402586) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 15944596496403) (lf 3506553) (lf 15944596496403) (lf 15944596496403)) (node (lf 11142328850567594819598) (lf 6862972505321892069400) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832853203) (lf 7231817306008113594376) (lf 14832853203) (lf 14832853203)) (node (lf 16443547861) (lf 1605700) (lf 16443547861) (lf 16443547861))) (node (node (lf 85232590957989897477251082) (lf 1135014318951071772) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515671) (lf 8412553052910864777244) (lf 1515671) (lf 1515671)) (node (lf 8657838113) (lf 87970325725196) (lf 8657838113) (lf 8657838113)) (lf 1153061709118554302)) (node (node (lf 8191075032088930599054) (lf 1144021520219095098) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197744817) (lf 9298194927933650157598) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500509225) (lf 8117450176030667472910) (lf 66527500509225) (lf 66527500509225)) (lf 3358995)))) (node (node (node (node (lf 1597587) (lf 3490079) (lf 1597587) (lf 1597587)) (node (lf 88521357631633) (lf 1144024269602144328) (lf 88521357631633) (lf 88521357631633)) (node (lf 112713432342661) (lf 8265042157312772997160) (lf 112713432342661) (lf 112713432342661)) (node (lf 9150666052579048063144) (lf 84672327663636) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 112711552966797) (lf 3473751) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727649128457) (lf 131953476108340) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698586323) (lf 1117024662405972040) (lf 14698586323) (lf 14698586323)) (node (lf 132507192074417) (lf 130852219371546) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7822230220957885309074) (lf 107213659177000) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1369121227842879528) (lf 8486529178191163850776) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 139103322218709) (lf 120955406614536) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833435) (lf 129755526299716) (lf 8523833435) (lf 8523833435))) (node (node (lf 51129237020685) (lf 1035935127954047016) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526425) (lf 9298167905236374257692) (lf 12953526425) (lf 12953526425)) (node (lf 6778806341) (lf 129751768203276) (lf 6778806341) (lf 6778806341)) (lf 141304358969585))) (node (node (node (lf 13221568645) (lf 3326257) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454617) (lf 1035951072684589152) (lf 123708011454617) (lf 123708011454617)) (node (lf 860233) (lf 1117024660258488360) (lf 860233) (lf 860233)) (node (lf 1958123) (lf 107762072190996) (lf 1958123) (lf 1958123))) (node (node (lf 927837191354318991) (lf 3457383) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 15772016813) (lf 1035944472192270420) (lf 15772016813) (lf 15772016813)) (node (lf 134705007206597) (lf 7231754255613330292744) (lf 134705007206597) (lf 134705007206597)) (node (lf 1007699) (lf 127554087092256) (lf 1007699) (lf 1007699))) (node (node (lf 14429642899) (lf 138551552508028) (lf 14429642899) (lf 14429642899)) (node (lf 106114751766673) (lf 8264898035527627112476) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825498701855) (lf 130851011411976) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658419804) (lf 122060555403356) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990879889489084564) (lf 878307492130979886) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8523358271) (lf 7822176178857304195102) (lf 8523358271) (lf 8523358271)) (node (lf 1099008067021611234) (lf 8707529813608332689422) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 9482770506747171569856))) (node (node (node (lf 11208351879) (lf 3506491) (lf 11208351879) (lf 11208351879)) (node (lf 3557138473) (lf 1135043458626453624) (lf 3557138473) (lf 3557138473)) (node (lf 1695949) (lf 7379535397975390371892) (lf 1695949) (lf 1695949)) (node (lf 9298240007368016167116) (lf 140747421515796) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 792721505079361672) (lf 3359091) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 15906218125) (lf 8412417942723020161048) (lf 15906218125) (lf 15906218125)) (node (lf 14430126230) (lf 6493920521460625080328) (lf 14430126230) (lf 14430126230)) (node (lf 8389566549) (lf 122057602613296) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715094446217) (lf 878294296783290396) (lf 101715094446217) (lf 101715094446217)) (node (lf 12349513876) (lf 8264925057125391384604) (lf 12349513876) (lf 12349513876)) (node (lf 9371954918371161129118) (lf 9445372553860781031436) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1153060609204256988) (lf 8707863122861712195676) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 88521357615255) (lf 131954483036212) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325151) (lf 9150422816960100646942) (lf 17114325151) (lf 17114325151)) (node (lf 130857454854310) (lf 8191147080333092323342) (lf 130857454854310) (lf 130857454854310)) (lf 3326217))) (node (node (node (lf 7379382255801213173892) (lf 3162443) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503532199) (lf 837756401773658142) (lf 15503532199) (lf 15503532199)) (node (lf 15906480269) (lf 9150620990736868098106) (lf 15906480269) (lf 15906480269)) (node (lf 140203907735759) (lf 1261594) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801155093) (lf 3375485) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 8412526029114077249560) (lf 16040468655) (lf 16040468655)) (node (lf 16846151899) (lf 8559982879317617229832) (lf 16846151899) (lf 16846151899)) (node (lf 2039929) (lf 129755526299716) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 954870333990141982) (lf 120409073901723) (lf 120409073901723)) (node (lf 104465954029718) (lf 9297996768450533867548) (lf 104465954029718) (lf 104465954029718)) (node (lf 141302345490593) (lf 8117360102938608271372) (lf 141302345490593) (lf 141302345490593)) (lf 2105473)) (node (node (lf 8191210140077751713934) (lf 1008913531800387648) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197695649) (lf 6862972514117985091624) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835916005) (lf 8781532962685419290638) (lf 136904835916005) (lf 136904835916005)) (lf 3277077))))) (node (node (node (node (node (lf 155655) (lf 3522841) (lf 155655) (lf 155655)) (node (lf 35736342749209) (lf 1135014321366990912) (lf 35736342749209) (lf 35736342749209)) (node (lf 1153027620231053472) (lf 8486313014205142695976) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 132506789404841) (lf 129751902421006) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 106507) (lf 3211601) (lf 106507) (lf 106507)) (node (lf 15503515783) (lf 1134993977180651550) (lf 15503515783) (lf 15503515783)) (node (lf 130856783569038) (lf 9150539933640156676168) (lf 130856783569038) (lf 130856783569038)) (node (lf 140203773255855) (lf 130852219371546) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 83418980840616371454885892) (lf 3359103) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131403519221903) (lf 8412553050711841521688) (lf 131403519221903) (lf 131403519221903)) (node (lf 68725987057755) (lf 87970057289736) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283625) (lf 1900648) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 981886983952621714) (lf 1116999920575774750) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543145) (lf 9371846795140289593372) (lf 4362543145) (lf 4362543145)) (node (lf 140752589668512) (lf 120955675049996) (lf 140752589668512) (lf 140752589668512)) (lf 70927023808577))) (node (node (node (lf 1409359877) (lf 3309861) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954585) (lf 131955624009812) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670170696942895236) (lf 9298059825442386935848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976939) (lf 6493974571253223391252) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828892453707908) (lf 3277149) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716705222793) (lf 1135009370343440442) (lf 101716705222793) (lf 101716705222793)) (node (lf 51132995625029) (lf 9150621006130030886998) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419314353) (lf 107762877497376) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2080579607) (lf 107215269789760) (lf 2080579607) (lf 2080579607)) (node (lf 97318524526737) (lf 7822131141761518780444) (lf 97318524526737) (lf 97318524526737)) (node (lf 9298167940976811344076) (lf 107761266884616) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599003) (lf 8707854102468317904964) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223397517) (lf 878300894926897196) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 9371972895929856196636) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 8781641047976964751372) (lf 7852630117) (lf 7852630117)) (lf 141304224751857))) (node (node (node (lf 1006706695) (lf 3522869) (lf 1006706695) (lf 1006706695)) (node (lf 8265006124671624773776) (lf 1035953271707844708) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729259970569) (lf 8486529189186280128556) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792429613) (lf 107762072190996) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 88520417992841) (lf 3441003) (lf 88520417992841) (lf 88520417992841)) (node (lf 128654538801314) (lf 1035951069262037088) (lf 128654538801314) (lf 128654538801314)) (node (lf 990909030104334484) (lf 8707493781512778776584) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007251) (lf 9445777888822361391136) (lf 2007251) (lf 2007251))) (node (node (lf 18143619768329) (lf 878307490654584856) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030800529) (lf 6862963500321660567580) (lf 132503030800529) (lf 132503030800529)) (node (lf 123710025195679) (lf 8560289124092278980616) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224768221) (lf 127558247841886) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 52229017165851) (lf 131954482987054) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523341871) (lf 9297915704756752678942) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 7231817309306648477710) (lf 1892455) (lf 1892455)) (lf 3195139))) (node (node (node (lf 9740205152082650513412) (lf 3440961) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10773348927599370633250) (lf 783712106733486108) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 1794255) (lf 9297996781644673400884) (lf 1794255) (lf 1794255)) (node (lf 9298240007367613317292) (lf 8707908119275567382548) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10134659219) (lf 3539315) (lf 10134659219) (lf 10134659219)) (node (lf 34637904994319) (lf 9150296712871999160344) (lf 34637904994319) (lf 34637904994319)) (node (lf 6241869907) (lf 8191020976244990836744) (lf 6241869907) (lf 6241869907)) (node (lf 16980582645) (lf 8191345257408394657840) (lf 16980582645) (lf 16980582645))) (node (node (lf 828746454143238280) (lf 954870333855924252) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516153) (lf 8264952078723155656732) (lf 516153) (lf 516153)) (node (lf 53332690051105) (lf 8559955859918876213260) (lf 53332690051105) (lf 53332690051105)) (node (lf 14093889002893577273406) (lf 8781695136252470034526) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 122606352326799) (lf 900827140340645946) (lf 122606352326799) (lf 122606352326799)) (node (lf 11806208975238511067168) (lf 8412724190796216795166) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 57731273498665) (lf 1163278) (lf 57731273498665) (lf 57731273498665)) (lf 3293453)))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 53328528777241) (lf 1008916280780783688) (lf 53328528777241) (lf 53328528777241)) (node (lf 1728707) (lf 8264979106917989695528) (lf 1728707) (lf 1728707)) (node (lf 132506789388457) (lf 8560289127390813863950) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1206980094170578948) (lf 3342673) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3825606697) (lf 1026913083681701928) (lf 3825606697) (lf 3825606697)) (node (lf 2752608) (lf 9371954905720602493000) (lf 2752608) (lf 2752608)) (node (lf 9372026984762365821102) (lf 8560172040397571784730) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117108525703317) (lf 3539327) (lf 117108525703317) (lf 117108525703317)) (node (lf 131403384938639) (lf 1080973871932833816) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725718556701) (lf 8117360100739585015816) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905574121656) (lf 127558113624156) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 51129505521691) (lf 878297596123529256) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639529) (lf 9371900838335818137628) (lf 8120639529) (lf 8120639529)) (node (lf 7181492323) (lf 107761535320076) (lf 7181492323) (lf 7181492323)) (lf 70926889394241))) (node (node (node (lf 106501) (lf 3408175) (lf 106501) (lf 106501)) (node (lf 106113677893785) (lf 1008923977362178134) (lf 106113677893785) (lf 106113677893785)) (node (lf 179226167279622) (lf 8486529186987256873000) (lf 179226167279622) (lf 179226167279622)) (node (lf 13355992209000642732130) (lf 7231916391796985692180) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1215997190170861578) (lf 3318163) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 828759099802173576) (lf 1008916277358231624) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 64327672045589) (lf 9298194966416557129828) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153054011731837104) (lf 129753110380576) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2080563207) (lf 123154966773771) (lf 2080563207) (lf 2080563207)) (node (lf 132503030849705) (lf 1080950782456741916) (lf 132503030849705) (lf 132503030849705)) (node (lf 9298154428528259072156) (lf 8707745983091911983112) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114816699) (lf 8781650085962545086532) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506572230797) (lf 1008913530458210348) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325083) (lf 1135039057962696732) (lf 12819325083) (lf 12819325083)) (node (lf 128108474425541) (lf 5682263785514463297550) (lf 128108474425541) (lf 128108474425541)) (lf 141304224686273))) (node (node (node (lf 122887) (lf 3473719) (lf 122887) (lf 122887)) (node (lf 811043) (lf 1144039662764933220) (lf 811043) (lf 811043)) (node (lf 13490487432) (lf 8486313017503677579310) (lf 13490487432) (lf 13490487432)) (node (lf 1639378441399468076) (lf 8707745989688981749780) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 97316510998665) (lf 3309933) (lf 97316510998665) (lf 97316510998665)) (node (lf 1417261) (lf 1117018061578109028) (lf 1417261) (lf 1417261)) (node (lf 1098999269653250196) (lf 78074452492296) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 137455329886418) (lf 107763951239216) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 84626873552489231146975240) (lf 1026927927625547800) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8855234388183685070992) (lf 1080958479038251036) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 140202699612375) (lf 8707908112678497615880) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224653533) (lf 129757942218856) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 17044242358287) (lf 878307492533633076) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953575583) (lf 8264952079822667284510) (lf 12953575583) (lf 12953575583)) (node (lf 7047274535) (lf 8707556835206096961550) (lf 7047274535) (lf 7047274535)) (lf 3326211))) (node (node (node (lf 110511187370119) (lf 3195205) (lf 110511187370119) (lf 110511187370119)) (node (lf 1368103) (lf 1008892088102420508) (lf 1368103) (lf 1368103)) (node (lf 1925339) (lf 8412670162993851039802) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 7231844337501482516506) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161240211) (lf 3424633) (lf 14161240211) (lf 14161240211)) (node (lf 11142112670088899641358) (lf 8264898033328603856920) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6107586587) (lf 9445399573259522048008) (lf 6107586587) (lf 6107586587)) (node (lf 16980549861) (lf 8560289146082511536176) (lf 16980549861) (lf 16980549861))) (node (node (lf 17044376608787) (lf 1035935127148740636) (lf 17044376608787) (lf 17044376608787)) (node (lf 1396149973103722518) (lf 7822257242551085383708) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 8657838173) (lf 8559982881516640485388) (lf 8657838173) (lf 8657838173)) (lf 140204578824415)) (node (node (lf 122606218043535) (lf 131954483085370) (lf 122606218043535) (lf 122606218043535)) (node (lf 96718788228421268019740704) (lf 8486529181489698734110) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500738633) (lf 129751902421006) (lf 66527500738633) (lf 66527500738633)) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 1335431) (lf 1335431)) (node (lf 10625756967207516225564) (lf 1117002671837872200) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1459212463588810756) (lf 9297996775047603634216) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 136905372803241) (lf 6493947549655459119124) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 95118293082253) (lf 3359063) (lf 95118293082253) (lf 95118293082253)) (node (lf 7046897705) (lf 1008900884195442732) (lf 7046897705) (lf 7046897705)) (node (lf 5704933395) (lf 9371972920119112007752) (lf 5704933395) (lf 5704933395)) (node (lf 141303419363565) (lf 122056126218266) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117110136348821) (lf 107212585435160) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622125) (lf 8412679151501408124952) (lf 35737416622125) (lf 35737416622125)) (node (lf 12839492372788973043740) (lf 8781442887394336833544) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389615723) (lf 120959433146436) (lf 8389615723) (lf 8389615723))) (node (node (lf 18143888187405) (lf 954870334661230632) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622745) (lf 8486511165991677591580) (lf 12416622745) (lf 12416622745)) (node (lf 8634112179769926238370) (lf 120955675049996) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304359002353))) (node (node (node (lf 565253) (lf 3211569) (lf 565253) (lf 565253)) (node (lf 123708011454621) (lf 1135024766928781398) (lf 123708011454621) (lf 123708011454621)) (node (lf 598085) (lf 9150620980841263448104) (lf 598085) (lf 598085)) (node (lf 1941739) (lf 8560081965106489327636) (lf 1941739) (lf 1941739))) (node (node (lf 783713206245908614) (lf 3359079) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1044936280432255112) (lf 1117002668415320136) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 121510330785989) (lf 9298276032309361573990) (lf 121510330785989) (lf 121510330785989)) (node (lf 958563) (lf 8560172043696106668064) (lf 958563) (lf 958563))) (node (node (lf 10268893319) (lf 16107307019) (lf 10268893319) (lf 10268893319)) (node (lf 106114751766697) (lf 6420223628153316507676) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332690034719) (lf 122054918258696) (lf 53332690034719) (lf 53332690034719)) (node (lf 68727732019293) (lf 9445777908613570691140) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121506572181645) (lf 1135014320024813612) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592315) (lf 9372080982320913285148) (lf 4362592315) (lf 4362592315)) (node (lf 134705812644037) (lf 81373390077966) (lf 134705812644037) (lf 134705812644037)) (lf 141303956119745))) (node (node (node (lf 10134560903) (lf 3391803) (lf 10134560903) (lf 10134560903)) (node (lf 6778331171) (lf 136355549569144) (lf 6778331171) (lf 6778331171)) (node (lf 127556839309448) (lf 8486511175887282241582) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104396091565) (lf 127553281785876) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 792713258540826760) (lf 3285391) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 7315234829) (lf 6198808653873847435288) (lf 7315234829) (lf 7315234829)) (node (lf 1540282755446358038) (lf 8559928836122088685576) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 8121131093) (lf 8707746005082144538672) (lf 8121131093) (lf 8121131093))) (node (node (lf 84122774184073) (lf 1135014318682636312) (lf 84122774184073) (lf 84122774184073)) (node (lf 1482805) (lf 6862972507520915324956) (lf 1482805) (lf 1482805)) (node (lf 9371954918371161194702) (lf 9445795890026731372552) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1153060609606975708) (lf 140753327095916) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 52228882882575) (lf 1008913530995081268) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325179) (lf 9297969747952281223198) (lf 17114325179) (lf 17114325179)) (node (lf 130857454854370) (lf 7231916388498450808846) (lf 130857454854370) (lf 130857454854370)) (lf 3178761))) (node (node (node (lf 110512261177481) (lf 3162439) (lf 110512261177481) (lf 110512261177481)) (node (lf 11342766243) (lf 1134992877669023772) (lf 11342766243) (lf 11342766243)) (node (lf 13758931085) (lf 9150593969139103825978) (lf 13758931085) (lf 13758931085)) (node (lf 140203907735787) (lf 8191147086930162090010) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46730922074131) (lf 3539321) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702695) (lf 6862999526919656341528) (lf 11879702695) (lf 11879702695)) (node (lf 16846135515) (lf 84671522357256) (lf 16846135515) (lf 16846135515)) (node (lf 16443547829) (lf 120959433146436) (lf 16443547829) (lf 16443547829))) (node (node (lf 85232590957988797898440714) (lf 1144021518205829148) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564839) (lf 8486340029205837201436) (lf 1564839) (lf 1564839)) (node (lf 12987084341976450695200) (lf 8560009903114404757516) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1153061709118423230)) (node (node (lf 8191210140627843104918) (lf 900827140743299136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197744801) (lf 9298275992726942973982) (lf 141300197744801) (lf 141300197744801)) (node (lf 13282128667113555558440) (lf 8191237152325639897102) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3178773)))) (node (node (node (node (lf 1597603) (lf 3178785) (lf 1597603) (lf 1597603)) (node (lf 106113677910173) (lf 963886881576763476) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377215173) (lf 8412616109902717845544) (lf 125908377215173) (lf 125908377215173)) (node (lf 8855486620552901755048) (lf 8117261028144852451348) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 774704907479523460) (lf 3490135) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 89464347826477860678582280) (lf 954865385248292922) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14295916691) (lf 1144046260170244168) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363505) (lf 140747824168986) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7822230218758660702340) (lf 107213927612460) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1369129474381430828) (lf 9150620972045170425880) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 123709890928797) (lf 122054918258696) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523833403) (lf 130855037943876) (lf 8523833403) (lf 8523833403))) (node (node (lf 10478164982626875818004) (lf 131954482937896) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16711688377) (lf 9371954881531346681884) (lf 16711688377) (lf 16711688377)) (node (lf 59930430971973) (lf 130851279847436) (lf 59930430971973) (lf 59930430971973)) (lf 141304358969537))) (node (node (node (lf 10000375941) (lf 3375413) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454609) (lf 131956429316192) (lf 123708011454609) (lf 123708011454609)) (node (lf 598025) (lf 1080962878158569516) (lf 598025) (lf 598025)) (node (lf 1925347) (lf 1212436) (lf 1925347) (lf 1925347))) (node (node (lf 927837191354310790) (lf 3506535) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12550774947) (lf 1135023663994601556) (lf 12550774947) (lf 12550774947)) (node (lf 121510330671253) (lf 76974940848136) (lf 121510330671253) (lf 121510330671253)) (node (lf 811091) (lf 129753110380576) (lf 811091) (lf 811091))) (node (node (lf 10671546503) (lf 139651064135806) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607917) (lf 8412471988117571960860) (lf 132504104607917) (lf 132504104607917)) (node (lf 69825364451359) (lf 140746616209416) (lf 69825364451359) (lf 69825364451359)) (node (lf 14020102025499227619436) (lf 127558113624156) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 990879889489084556) (lf 900827139535339566) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228341807) (lf 8264898036627138740254) (lf 4228341807) (lf 4228341807)) (node (lf 1062977070778040516) (lf 8781316789903305113614) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 9482770506746634698944))) (node (node (node (lf 1122313) (lf 3522875) (lf 1122313) (lf 1122313)) (node (lf 6778363945) (lf 1144050657881211000) (lf 6778363945) (lf 6778363945)) (node (lf 1679555) (lf 8264979113515059462196) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167084) (lf 8560280123490093989908) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (node (lf 130304007577741) (lf 6198817661073102192664) (lf 130304007577741) (lf 130304007577741)) (node (lf 14899929238) (lf 81372987424776) (lf 14899929238) (lf 14899929238)) (node (lf 8389566517) (lf 127555160834096) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715631349897) (lf 878296495806578716) (lf 101715631349897) (lf 101715631349897)) (node (lf 16376070325) (lf 8412499009715336232988) (lf 16376070325) (lf 16376070325)) (node (lf 9371954918370892693662) (lf 81373255860236) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2089087) (lf 8707908158857985982556) (lf 2089087) (lf 2089087))) (node (node (lf 88521357615247) (lf 1116999922052169780) (lf 88521357615247) (lf 88521357615247)) (node (lf 1581121) (lf 8265006123018195828766) (lf 1581121) (lf 1581121)) (node (lf 130857387704486) (lf 8560081961807954444302) (lf 130857387704486) (lf 130857387704486)) (lf 3178765))) (node (node (node (lf 7379454313395251101828) (lf 3195211) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745419427) (lf 954849992085504030) (lf 11745419427) (lf 11745419427)) (node (lf 1062970472097415308) (lf 9298194943326812946490) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735727) (lf 120956614574106) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801187861) (lf 3391869) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524477583) (lf 8486313005409049673752) (lf 97318524477583) (lf 97318524477583)) (node (lf 14967070875) (lf 8707556831907562078216) (lf 14967070875) (lf 14967070875)) (node (lf 1693423836756607080) (lf 130855037943876) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 837756402579759250) (lf 963877533244899358) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 9371783744745506291740) (lf 1515577) (lf 1515577)) (node (lf 141302345474209) (lf 8191147079233580695564) (lf 141302345474209) (lf 141302345474209)) (lf 70927023841401)) (node (node (lf 1318945) (lf 1026927930309902400) (lf 1318945) (lf 1318945)) (node (lf 141300197630113) (lf 7379481348182792060968) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608659657) (lf 9445615749340171108366) (lf 128108608659657) (lf 128108608659657)) (lf 3375385))))))
set_option maxRecDepth 524288 in
private def p30630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ce09a9074a1e3144c877c8a5110d232e46588fb110d432e3df90cb0d1d438623990e08ff31f64035c8fb0ff101a6035800100d1438620690e10a4d208625e84b70c7108663f288210431438625e84b721c143b60a084dc8ff723a43fd489b91e2226a40fc4110c7e11c2404c80911f2207a875c017058943a602a80c10175439e18690b8a0cb13cc83250e581823f7a871c0550072030403f482390c2208a870c4710c7318ec31c86cea1bf0b3400b80be91bb0e4c200489391ba224a86ec1450235436e1d382caa1b313fc0c1509384a60b322bec57d2125435e3b5868ea1ab256c1148962a1a7104436750cf834e433c05050d1873a1002867c461030143360ad807ca1970b8c1ef831ea19311bc16647e990c21fa2863c69b0ed21a3a410c8d71041431602a80c12101430e1d390c18c7a42fe17082c8914b23ec45250bd8522019a85dc69b217318f434750b78c7a0b3400f8470a16b22ec478890ca167030c84f800d017142c631e8470a15f02fc02a80dca15b13cc3b585790ab942ae2bd847b036a13cc2ae85290a5a1dbc3788754a153015406080b8a14f03a43ae50a580aa031c05c50a38c7a0b32850c4ff0301427e23d80c3213b06d4050509b804a024284cc3070175425e0128066901f235c40750958d3e1a3a849c76b0ab9424601e8080a11f3e4404843fd87ee0ff41be4f919f22192a846c6ad053a308a845cf3d0ae23aea844c15f00f9421e0a2821301020a2c19050858e6a192a841c7c30cfe1ef2840c30d017520ee457883aa0ff079c2ac503b806240ea83ec00f20f711f40535079808611cc25f84229f8311e47e05077810e00b40cb808ea0eb01fc03e83a102c941ce0f181e506f941c61398f6ca0df15c424848cf915e233a2afc477014d156e2af84670ab541b6234846f0ab141ae33e867708e141a609e84da9fff0f5c7ff5067821a0d861cb83608fd701943f588f90fad41962bd852c9107220c22d506390de221a830c09120bf122c82ec7e910c2223a82dc3d108051f6e47487daa0330e7c388c6150e21241e80c8906a0b31fb482bc8fb11954006800835aa0ab185c824505387a21e8c2045051821e0592827c171075541361ba837103e5412e4848906a0930e8c385504789da07540b9504586f21022821c237080d41061198406a07f1fb4437c8fb10dd40f60b98f950fbd40ee81a808ea073186c26750378936137281ac41720671fa44308874a06321ec47487ee908723c4421502f81fa0d6a42ac90910a9181e303902d84fa176a815c1f906b513862a4877706f21382814d00506b5184e309870a9fb70f040b88391024e3f6a813c3a30dce185c385502587b61a32806c6ef2019408e1cd83d1068a100a810c6d71f0e1c1444bd019112d3f6e0ec836f1fb6206a423c27110551f4e3e98846a03f24044494e6f832639ba80ec39320371bcc1b0484986de1c144249019921223aa415c38f1055405e32b87589c3f03fc28581711c3d405643388ef91e223ba809c15520231f4447a48db8c1a1aca415c29f0e0a20ac46d88f2a01f0e4c1b0500d8ca61d520fcc84111d907d60fa837903f13b0e1a086b29d4338640ca8e4090d31f4c4344da39d42368c0c68ec2a017227445ec8db11794026374859106e61c2a803c6ed07321c2a802d00302a1237648088008fab1f5446e86c0a007210440045918b22176a800c865108324044204fff8e5e1dda7fec7d510920dba45bc909116d3e7e0a8836f1f3e1ffa401c38d053e055441588db1005218e37b8362900b218c1f347d18fa220127fdc72f0d9d3fe61df8ff78e360ea27fac909112d3fce39187749fe30e8409c81668ffb235c3fe475d89f206023acc75d0d861d627f7c6f10eb517161b78f9f10c516fe14085950bb1102e36186cb099105ae2df86c50b89058e0b5837502c5101e2058371080d3fb60f08feb81d206027f4c1b51fcf01040504fe5836223127f1c10f118b00fc05043fb87f60fd41be47cd8f9a23127f0c8cd10e323a44384fdf88f600fc0db80a09fbb0e7c3884f8180823e027edc8f110993f6602084770145133e1d18710898f131c36384ce9faf1b0c36584c49067236c4194fd5827205a215bc27d0bb90ace1598373056d3f4e08a84ca9fa30e943884fcf874a1c3a7e6c5910bb13f2e2208fb29f930bf43464fc781221f2e3f187cb10e21062453c8d7114d3f162d48fc3806e106224ec49d0d9d3f0631b84709f7f18c4238487385ba1982135c037083209ac4398827915e209a7dec4fb0d9d3eee0278fb985d202b27dbc4ff08e1024604380909f6b00dc148843b1f6701240334fb18dce1c32056c08901593ebe17d80ba9f5b005c0088fab855601fa7d4c3a105613e9e1ce84089f4b135c36088991f47240446f487791f221da7d0c36f107e3e7e48488489f3b013c0564f8587ba1c8c7c24f9b8fbe3e6647c87ea9f2f05641be4f9591f220227c9c80b11f61fb27c8c8cf115e1f9a7c7c5a10c913e361b4836b07d53e2e28486dd0e8122ce45a88b29f130edc1d44f87892a135a7c2c54d0f321dda7c1c3d70e5e0eca7c0c47708493dfe1dd820b07dd3df61ce823902d11a163428f7b850a177a7bcccb50bce30f27bbc5e519393dd604b82e09ee704e426d42a385520a8c1be4f71876e0ee46294f6f87020fa27b6c58b0ba12c061c083891601) (ReplayFast.packedGroup 6 0x40c47ce411d8246003c08e5097a136444c84b51e58c6e0b6c1634f7781963ddc183830f03ca078c83982a307f20d4a8f1c4790cba44463a887492232444436751e1a226023a8efd113213547760ce84ad11cd476e43787db235346a484d51d983aa02aa8d0c63705b646828ebc47d007203348eac2dd0145474e24290a8a3a30b6c15586a3069d473e38b88610c5d473621c91c2a3973e6c7ce51c9818e015410d81e503c6471e47d807aa38b11e43a7865ca387168c20c51c1895a105a8dfc0d105be3f628dec7df01291dee1eb872f0ef546ee22e84690cc146e645e884aa36f0b8c18e51b58172016c1be51b38936136a8d8c6310d3219828d5c3b30d861b2439491ab0cc5116e407845aa35f18c434a8660a35b455c20b51ab8d4646aa7cbc4e50a25057e0af8f96a357170433251a78b4610e48d344478b46111c20c51a9806210ec88f825f0831469e20c85cd10da21dc21851a587a60eca8d1c8770fad468623a86a30b6a19828cfc6650a4a10a28bac69b0afa1dac8ba519d8ed6155a8cdc0e1032605ca398c731220504fe09d813f004146667cc80aa8c9b1cd432651978e72193a8cac0d105b24644008809ea327005403e519185b244827dbc4811f6d463e17180aca31b1bd42de518b806609b408391898b32461e2528428a1b71ce4325480d81c213ac04487c905c602b43f6880b0016439c12690da8f930b1c164824d074e1f244068176a30b455c20c51838dee46061cb835ea1571204855517f88ba02828bec0d122f145ee16c809e9fcf11dc7f3517985b23f628bbc0471f7145d623786888b031604121517391a622e28b8c1a51fd545be06982ab06a545b6349855b0b8e45ae2688432a2d313ac0ba516789761b3a8b2c85f121d458e0ce802d012945860218428a2bf0694488515d80220b1a8adc4ff0af945660ac88faa2971294289512389d62132873c4eb21bf03840bb50c78b9a10c2834d1231f39411e1f9914aa07b0094047503b88e6010c25f84289fb713b44724fd3808e02aa2eac5d50c393dde0658307090a02f212dc25b0f893dbe02380ac922711a4163491181d2046a484c5d50511240600380aa91ff189c174867491f70a84153837c91f311cc80c48f1874e23a624290de91cf021c81d48e5805a40f2471c2011fb5238631d90c68afb12042be48df8116411a46bc6f91fa505de045817682eb022c0ba48b58bc63dda0b9c08b02e502be04480ae81570224055487d876e3dba047c087011d024e0438092812b021c04a486b890a439a42fc86b10bd20b6435882c900f21ac403486191e221f23fac8f10fe91f3e43087ce8fe721843f9484f91f6213a005c8fb0015209647d882489e322d4278489f916a227a44ac8b51129205645a881491a7240446f48c7920223fa42bc90110ad039648480e4902f242440b48af915e244a461c8d712211f2647487c8915723a4461487b91d221ea426c8f910991f1647c87c4914723e4469488191f222aa360c8e70d8121fe47286c090fb2384360485191c61b02317c8c70c5d13c645184f088b7220422d484f90fe116a426c87d08b50dbe428836e9097213c1b747f5909a0dba3e3c84b06dd03963fa80e480171f1c00547cf8f9e002a3e4c7c900151f163e2800a9f3b02247ce5019807a1092804c7b52031184e250906887470e8c30945fd8bfa4022811c7a320452c061c58b008947103c2514423881a108a2cbc4110b2d10862068420885310342144427881a109a212c40d08490c3e242830ea0f3103483c50278f4e409a7c0c40d1f0140f6043819101c240f404a42bf80360afc0c2515790de1f6288cc4f722314536065815b220a0a9c1509073229a09028aac45d08ce14a28a9c2ff06f9236645788d8a2a316bc2db86cea29f103422a8424a0ff120c279857b20fd42662429098a29b41cc06583f306560df402d80b6a27f034423d913ea26b056c89a514b87f244f27e3c03105ae16a47e351498e520b2a8a3c0890fb21fb403280ab028a070c121513d80ae44f28a2c3f3060a0d4a8a1c5c70c3d4506068847b036a44fe16c80a4a25f021c8975133819a44ca89ec05906f944d689a811aa13b034423d909ca2771cd42cc864e9fd311cc0688fe8a2730dbc42688f110620bc289bc48109e615ec2ac5135802a01ea7f0cfe10c9144ce23d81b5226300e40505129886e00c4894848ca25f009489747dd90c21f72897d129224944b62398fe8a25706a43ae5129910e1f840475127887a1232892c43f0919448e17182c6810b0aac041c083001a0212890c63d05fa0b1a88fc049212d3e8e1b786c11f46212a187c05d061e02ea88ec3950231446e0f4837ca23313d43675117855a0df2429c36f10d6214a405c8fb1015424e31f9092a22b16642e3844f0c3d39b67368d711ad2063c6c34e6d9cda06340cd8e7e9cdb3aac0ca8e6ca2271f643f0c8fb0fc144462078470a21f0f947864f019dee1ce4780510d9f060b32885c9fd14121e145025109802a02e215ec2bd08e1441e185837ca20b015401d807aa2070f541d945738ae61452856c6cf0c72104423850aba15a42aa45dc8f11175440631e82c8907b218441e50ff873a100a87ec49b0d9d237e46f86c0a1771dac85d50fb807e06ac0748120a1bf0c3431e90dea1f31ee45a7481d916a207287bc40d089641e287ac81f0d9d)) (q (ReplayFast.packedGroup 6 0x3e7299fc43d087e34e299ecf991f39237e7c988dea6774cec61e85f319654cee2fa85ef18614ce66118c930be2327299bc627109942563b59094a66b070c2ac5333a65210dc998c88710de4702997c4e5109d14c602784308a5714ac2308530a58700c49614fa980fa01fc13c8fa8a4db00e49364f919f2202528e3c04f085d466e275919a87f3056c01d83f307f247fc89e80e7238d4cb623e88c4a65741742475329886e41ba8e3c0d3238d4c9e016819d011d4c96024842e83a700ac275808b110e2214444886f109e3e643ed84170c5218ac055806500ce12ac25388d3039e074c1c682710f8d4c8e8318416a4cb00c404747f78292062c07081030fee3e64932532180fa01fc09a88faa2ff00e48bf90e8a4db11f4936531f890a43a298ec6c30e19199e36a86fe8cbf197c23186669003018c2fa882a8e4f04a41c181510ffe20047fa884109ae1ae41ad427f804209fc1be47258e4a1c9c238531b844602cc0fd5319878e1d9298bc5e31ed94c5621b848aa62710342398470a6231b64382530f87960eca986c6dd0a1e1d02985c7150ec94c2636e8389205d4c1e3cb83db0cfe3fca982c6d702a2404438153038de61ca41d9837106bd4c063c192ff877a0faa270c6c30d8e138297ec6790ef1326e1dd83ea992b049c648c0fd02a130960bc9102984332446128c210bc6307a648cc950be217ac6484c959936179c64a52fb87764be63c6838b0e064bde80a83eaa5eb222424652f3891a1fcc05652f18c62198a977c7230eed220e04481d509da220c05552ed81a20292975c1b523294ba6279848108e14b9e01782d701214b963f98f9ca5c7159424452e18092431c9539124a5bf066c952906ea5bb15bc24452db8c4a1cd433152d98a5214c42718735109a232432552d79176226c2e886bf09ad4a1602484e5250949ce9398feaa5ab01248f0802b0fb221e44438065085e122c0a3856b041e023c47387e3247e21c437084189eef1a747bb466188de1982969c1a925a313e429452cf88de14a28cec57923394b3601f81b7014d48860139220a57b1a8c02082df0b6a4af2965c4ff259306ac7f552c7a58a417483752c5804a4b0e0cd808ea5834ab424552bf836a485295ec0a708521494333519d890246728ccd1990fad3fb60d28feca57716d48d746358c6a18cc25e84b70d9d4ae64678648a56f15c40e292b109151fce3f9888ea56b213444252b381a23f92958c8851f323f4a957c029244e449c956c7dd111d3f2e7e58430a55701248f0c02523c14aa63a785268947140425152a790f622228f6c6310d320c1c242830f23da1982952d05d011d43be8778518a547223424652a1a0ba024294fc4eb109d3f2e2f38fca906b3e6441a529d8af214b294dc4ff03f54a66318868e91071fcc44140b588ce02d47f552978dee0d7a94ac4551f01475623e91d4a51b0314946529385160d3a946c2d925194a468a9928f83de02e2946c2fb014602ec2318017058d1906437841889fb13f4320528b89fa13ec934528990a623da943c04f01554376015841721ba0192942c4e909ce00ac21d842f00ca04a494250dd894a4372942c417083210bc21884ab0b163e92907c44b241d4a0e22a9078a50342a41ec90e8a4ff120c0f890a8a4bf00e492f527d88f606bc050527b870a1c02920c0e1248149e6397927787ae1dd293ad157238149ce1ea8184a38300d48e05271955e2b042158ac6a4df120c0f690a88e7f231c39f526d819e49ae16f80a2a4d316c42dc86cea4cf01240138441218e468c91048a98fe622a2320c64108e148c6013804724421f5c7cc9230a1e743cc03e5265838a3f4a931c1af24c30b64053525f819e0b64051525380aa03248a988fb24a5497601d84bf2076046c09086f702ba0d7a92dc4790cc1496605b925783d207ac47d925586fa494e0ae9104a4a3050426f524f8c4e19227d7c0551f5d445e1529116a3a303248e8524d9f5a0b1a8e8c2fb23a1492e2798fc0a2a702e48a980baa20f0c24883524983de07c41be515387b2454a250c4a109b93e5e2b38f969f5f03247d75247835a03a40c252458fb21f8481e524390be1b02920c1c709da05ca8f0c19723c2488288dc1eb223548fe24a84d70966407c44c523d90a6228426b8f8709ce144a404c809042948ee0ae913ca47309441be52379ffa20a414f52358c723eda919c14d10a62282488c1ad122148c60e280aaa45f0384081522d839a02aa915c63705b61a8c3304f9b809e07140c680ab1f36023a914c6311f6d489e14c8fcaa44b0e5c0b45223808e01923e5c7cb011d48860a480648c9b1664326521f8c7a3eda90bc47d242d487602082dd0abd486e01c80cd014148660618a8ca42f0b74053521588fa034416f80a48ffb1ff43f2521385a2024212dc2530b2d041e12d8106a4231bb48f348e583aa2392907c4750b6a4062042c0d30109483608c86f90235482e394910282ab3ff43ff8154a413079c24190a4a40f031c242830f20e64292902c0c700aa42062429080a40715fc29652018b9a10b28ffc11902361be41af51fd8d4a47ee3a78662a3f310c417185c70d1947de88c86cf0c6a11c28fac5ef168947ce2cc8418a3e3213c45651ef881a11d423851ed8b221a328f5c28b00cd47a616d8660a3cf0e6438640eb81d6128a8efc2d10522477c88f41238862) (ReplayFast.packedGroup 6 0x1fde01387f6a57b11f495e531b87b24c6a8e6c0372399111e0148446a2cb0f3c8b253bd80764ef29fcc0c327f150361de940ca8130f0ca0453618c7e4d828bfc0c122fd4c461c29310a2b707848ad50e78326439a838c5e720e13f867f08418a59b11ec966539f80824e7a9c8c4772721096e31f825aa8ef1bcc8335037827240da1d1c6e9074551d68318418a8e7177c908861ca8e30f9418f546f888651b69a084188ce7189c339546ba682105a8afc03b02b6457a812d0250d11429e2bd85288ffb15bc247455f8082157a0d6c1ad214d04063fe8100a6c701249b15331a66241baa34c43f25514566a34807d22b201faa34c05900ae057c47d8082a19b00ec8665031809e40c47dd5033a066458aa33c3a50e1951969f0905d27e5518e01e844b1f5551862e68ad0901f50ec4079240a8bf00e416c80cf013d51760c084670171516e06182dd26dd51663488544a28f011c8a354578212008292dc63724b551562728514a8a71f5447e8740a1a7103c869545188f606dc01f80e909f243ec08d852f289f1bcc8c0524183164902a26c0c5213148be0c5922ea75b4eb4892544b8052512614893c68e131bac3845447914a415c28984590c914a4e1719292a88b1a3434583dd0c76510e2a68776a29f010c8a74fed89fe3fb2445c513114e222aa20c637058d4b4614c844900524f22958d2b120dd1cc623d92d082fb05f4398543f85224f22a1ec2cf058d50ee2b5848aa873126c26c543789ca2132a1ac43d218d110622090c6a86701540649098a2cb08949c0469187861c7c1d491650ec91a2e34884690d1550c6074817e8d0f170423a85bc8d071a0c3438470a85f1c6c3a0542d8dc60d6aa15c53b274950a637c811506c1509e36a85f1284b0e3c380542387224db2387c3c30e1d50860948150a83f21547fb541d90aa20faa0dc38107d5506636f835a899f185c267541787265056379835e9f631eac1cf8fb0a827148c2c441b9821a06e29d1c6d92745504638d83aaa81f0f6c3bc540d8f06502e38a8766a5f31b4c97c54098e3e1d9aa03c1cd1d2d49160128047248a019a431c39510c5501682e8092a80716643e5470f8e3e14f43b3404d8dda1c3a025c04b009a1fd2a00c39906c51c3e1cc870ea7ff1be408b900e9c3b38740c681911c59387670e81971ce137569ff8dd5038e380a9ffc1d5038a3aea9fec40f26fd4fee4988020a0b70e7c3cf905aa7f3077c0d390cf0142005422e80b8a7ef1bac7e75031a062431a9fac3a106f94fce0cd8092a63f0c3498f53f18ac61572972d2e5224d4fbe18e8387063d4fb60d780a6a7d701f430c807aa42700bc90953e99f06156a9f3c8ed0e094f960d588c4a7c73e649af4835906a0c729f0c571091d4f7e2368692a78f012421f93c6a167120c0f390b2a7bb178c54a53db872e0d729e5d3cb01594f6602790c6a7af01548bf821b016d4f56306816aa7a711b401053d1a56a12228aec2d922b94f3e02581c9015546668cc8064a79b4834262811aa7971fc446c8674a44f00a4913481f8bae17743649093103e0ddc27f83b2a793011c9e3c48d255a019a9e2c43f224a4ab488f53c380aa0a9c1509073016d4f0623d81af2261077607681dd03014efe1ca835ca77b039c0ab811ea777120c05c53b9a6564c9a9dbc565091d19862308660a76b00f421353b38782214a9d8c1cd26d14ebe0e58fd29f9700ac4438885111221bc43b87db1f9610629abc90d0ecd4a36221934126ad47e60278f9910ee47e4056515d818a0bec8ae80a3001a004448980baa2bb0bec22e846322ba4a328d5c2c705960be48d5417389d6063c0b953ad919619229d5c02b088a105a9d4c055018243cc85453a78062105a8b9c44b2031167e2c5859f0c5645cc7b6533590ee3e6402791c70156134499a465188f211bc328852ea5530124218457985aa024225ac4f30af24aa2258c4b50d7212c2648c38319214e960988f868ec71c543b153a3870a1c0a9d0c6ed07320d7a9cfc47708454e76016939ba6b6023a968c1af25a14e6603983a102c14e5e47b8704a72b065c7575393888a011c3ef87e31f321f6c05680ab00ce4d8c09383c504e20e347cf5391808210a29c7d2c100c94e362f78704a7171254259488b9116122a9c4c40726ee4e1e19882c6a70b4cac047505fa0be023a9c1c56309213e8e2c58fa2a7030e74202537f827213729bec37906e205a29bdc7511e114de6222848aa6ef0cf42035375807a10a29b9c1d51fa54dc6239842094d729ac536841514e14dbe23d81b501494db636b87028ea714743788752a6d715341ee877882270e4409387f48217044c0858020a6d3011c8cc80669b1b03840168d8d02ed4d9e46792a2a30b00ac8c29362826704dc0998020a6cb418c2455363888a00ac03247eb808e1fac05653618b5e174c12d535f910a12329aec885091d203e407888aa6b71f849acc88709194d5e2cf844308314d5634b92f08f9700c43e54ecd8ba61a326c6c80f0fca02526bccd7905ae0b447664d799af20b4c6c6530b8e2a4c2c3a088c712154d4e29c8f869163412c45853518b42307a9a7c45718414c8e246803526454cee0b88e7ca6734cec99c534d88de118434b865ca4f71b6493d534b8fa624129a4c85511f9308621e8c20a68f00a49a2c04700cd4d0e1299118a68321c497a503fa07e))) (q (q (ReplayFast.packedGroup 6 0x81424b40d5823a02340ff80d5059e00c4320820f0d4634143e5808f0b321f7c3f187e10cbe3e643ed8887102641bc2458d1d0aea1d3c7864d058d460b3c0188189040a3414a8b4205806251e41029378841f3f1c1078d228c830b3c7e380311bde1a8c75787cb011e16643f287e10cbe47a445388870e6a11e43208de89d5f3f1c6f786a3006206240cd8de91a0b11e4330cf1323e647a2107c0312a1d0816102820f233119062b89494823b0474690812b1bd9125e24b87ca825700c424693c9110e097c320411d859e3f1c018808d0256374c06a8eaf1a0a1a8c330841904be04740c492448cc321b443a8f990fba204a095cde70256198468d4f138d4611e48f485ad0b6646b2330c03128da19840c484968cc31a8c08ec2cf0b32197c330803104b2097c9b481c31fd60472742c5990d4605be23c91e882573f1c0188d2328da03cc018808704b2097c922934502de04ac3ed8e8511123fb49718f12a35b18dc23c91190cc61d2436784b9270614a2409d34525263dba08ec0310239125e12f92448257011c09580670fb221bc0058497082d1fae35191ba8257011c03387d900164da40b7812b033e0394409411d808e047403384a52359047608e81450c6e00c4043804724461fac3ec82e300160b2416380df2606541208ec637023a4c0c165801b2a3505be023936900ce05bca40551b8022046a91dc1cd250d48e601d807f2476020a0aec15d2471536e2e394daaa3314c48e392871f3a09d47b6900b28550c061be830106a60f443474305a7421872180c30106093f2631e8fc8860b0c141be539b80624e6a961d06f20bb4174961551783363472a29c2a3069d126624c9452aa2b04a491f4fd381221f8444387df1f32444c7e98209091542e617e90b8a3e747cc4435513a0961d9aa88c7a9242147ce43791f2aa1f1234a3cc887110a22243f08f990fb640f47e982012445440e0658055016e077ca3c8469294250cca4e8011059a440c364950f0bae0a22a87c15f089a020aa86c3ff0d4e45baa85c2d7254154262b48488aa0f10e421d8d38a333011c8cc550580220482288c4590a21347e2728d1e810b056c0425113a136444c9115503887e3f1aa2ac24d059909fe141827e8ae71ce42b940958062149c29684a5031202529dec191011d4a9621b8fc6a37b063495240e781ce1364363849b06be4ef28dbc191293246f28bac28b236d159e2b3945483cf079c8ba5501806253fe16892a0a9fb0b5495046918d222b2aa7dc5a31e9d3e460ce87391f2103de07b806491631bbc2e144f18ece22c42bb40e381c6038427854f987260df2a2ec57509214fe69fc800d001e030c0ef81a728b953de26e8560a9eb057c88b807aa9e7221c97154f1a22e057c04154ef8b9a17daa66d38b299a41c2a76c1291f0d53ae01594489fe71e6c7f954e983be44aaa73d42906c61bcc29554e59196193aa71c3cd08053e9637a84c490ff189c42744ab90fe227c9d244a78956129c7d254e1913e135a478c1c311e1537e3dc8406a9bb0f443bc44f189e221faa6dc2e30d15535e4449124a92315c476d4fd5a55a4de2435c485061a21aca4880be8c27184c090811b072e3f52842d2cd29ae0b3c84254d98d361622a62c08b29894a76279929c8f2b0f943b087948c97189c32554d788f606dc29754d5831e05da07bc0f70f8923ce45e88f2a9a7234c45c9070a9a322dca67c8eb0e09533644a88bea9972224a1d54c98faa23aaa63c437296e3c22a62c4eb266d530e9b28fc4a96b00dc2d494b481db03b40104fe1806e16a41698fe0a9830304566931f0d594a3601a928ca38700dc8e1466b8cd61512a5fd12720c64732a5ec437296d52ee09a837c82f700dc94640e782ae039c0a1413b81761194234848300420b3405b813b02f552e64378fc4a96f4d047e254b58c4e3f82845c56b211552ce01a9474a9630f6c1e687bca95f1dac43553ed89d64fb29f8c76b0d3621aa9f6c18f0a2502c600a847b035e1d7405880a08adb11ec9f6421787ca15b410b5123811613ac9f09337110923569f09123110919d6313888711aa123c33a875f27e152b627c852e8a87071c276854288b7022c276845b248152ae07481ab023552660459498a9530f3c200417b87aa05ec0fb524789f2491aa53c303017a0f3c1a8547980aa51e2a42c1c1290a06fa947c05b251d52962288928a94701748a9465188f2197c3288664a06b3aac0ce8e28812b40d404a54a181960c0c0f280b6a20b056c8825033a0664702a4fc03125434a8424651e98c6e47a2a4ec44d00fd47de23c91f69f2f066c7cb549b88f219742378526a8eb51d4a1d549989da2132948c48300aa0324948417589da071c0ba54978c6e0bec1644fab80aa032401d8faaa92b146420a848a8887110c2465493886e1232a48c1c30ebe1512a47c56322a944260d481df22121d72866c055018e43328d2c2cb234a0b1aa46c56b091d522e9b28416a91315ac9955487890602faa42c0e9030d46d636186c90b8141ce83991b4a90705041be54818f8a1f5aa3fc157220951f6018843728d951be2d1946ea8f704d40b25479819202ea8acc0d322b14f0e06393c2a247022c8915185888a4612472c4ed11c936360c88d8ca60b0e449824c958706325297dc6d325f54b8622492e0a34f00dc8d35175890245d29c6c6d52719) (ReplayFast.packedGroup 6 0x175a0f4d15d03d607a41918eb305f635d46cd82cf1b3a015406480b7038602ec241845d087a173404a8d8f1ac6366401e83530ad635bc128828b054e446c6b6924109da204440587cd115a17dc3b085990d4a47a21a5c575091d07ae0f581e905f63aa40648055016e00bc1678095224e221c3f09077011e38f401e8d6f054e0a8488d8e1c83d707a419180c900aa3acc16782fb0176120c05b802f069600f46b790f3054e0a8421a911b1d7a07ac83b808f031a38821a5c0951ba63cca0f4c1e91b090cee03f82b7067507a606481e900aa00bc17d80b7007a4a8421a90f28677326419d8c4283d71f84443943b1e8d07a61918095119a35846ca82fb012a032402a80bb0906364405b8d73291a221c40592411ad607ac0f488fb00aa032405b81eb05b6450c1a7834b00221a9442348cd9d660bec4668055019202ec24180951b2514d6234845d23f90c8e759853506460b3c064805505ae362c2d082fb017602dc241843d0b9a35d401e8d6f051617dc3e6888d1df135be03d8e850695233621e92a1000222ae24692a7218d0c8e29a86271d663adc14583230b42192446688ab1acf10f4a7743239d6614d475b82a725220a84313805501923e446b38d6f22360c8c05b4f918c4e0154064802f1f2202ec22e92a1086a024480c87e70b324ae27c8c0c906470c8c1978a989d6f00f402a80c900fe10d475b85a126ce493a77cd43b1b313ade01e80c900aa01fc21a8d9b1d6b00bc95047e988e614b229ac7e90a69392e21e939c8fd3025416b8d828a6b0254759916f1b2614d42d0924e8a6b232446888cf10ee1fa44468e4b291a35cc043843d266e12242e685350859392e7258d9120ee3ad26c9cd931c9a3adc795948920ed269e4d3826113613ace8ae8eb289bf04e426f4eb381920154a3180951b1e470c16b8eb300aa528490491c3012a0324a3191bb23323be40af82ff016e070c0ef91d11c793be604a80c900aa518c90482ab00f6003c72386271e423e4477c8ef729d246dc73d4eb39d66032402a946323b702546c74eb3812a032402a94631c8e032402a946322de025475990770fc2221ca468f189d67025475951d19df23f6c73d51c381920154a31809523a23c728ddc02f006635828d6c8cb249d45262fb9033915622226b7cda91aee116c6b74095a2ba02526c4c483251d02566c49433012a367a6c4c43720660bec8a48055019202dc0ef8fc510da189c90480951ada52646c45033a06602546ce519985f654328a4d14922df120c7d75149886e40cc04a8d751b3236742b594c2a06745241558413089a0bec81951498826032402a91d1293a00448a1c2fb23c941763a784048ec315143b08da09ba7015406482fb23a2479405b844d002243ca5fcd1c31b352d8e6238bf90bd63122489c1911cfd025621b8fc71e12025420991d108992406a3f9254908f4e0403d43b3a0ba4ca21a9cfaf05f6244a04ac2fb0129055e0ab807c812b40cc0648095086e3f1c209816b29f62ac204ac2fb06a60324155808300aa52847d68fab086e02ec05b845d08ce11a40ef8225044e0d2c8b782cf0d463f1c16683b30e5202546e9435385f6032415580831f5a3eac2f084371f8e015402f80bb016e0d4c24181350d4605941b883a5072e07dc2348313059a24040bc8b8516b22cec5b186d9108d40fe2a584daa067015406480b705b6525ca2083d500224c82789d32b01210d4e02a80c9016e0d4c742c135073a059264ecc9d193217ac6114e65806251ba716c047244137ae94d81849ba739648198f409a1312b47a04901a72a3962320c1d51cc905ce0e2890102e504ae684819b1a85035606a8f0681eb106420b8599094a194206ac0d501ea19040958e2d2586394a320c0f5041e1904351816f0b321f2c0cb8ea88c83083c23c80f50d460354018864108f248ac2cc8031083221c444482cf08f21a8c31b848b0cc61d3c71485751e1903d606a80f51c7e04ae8ee8f0281eb083c07a8de71d0a11e406982ab0d4600c4167922b069e166408ec2e3207e106207ad49f2286083c08e91dd01ea04ac69a40f59a36083c23c86a300624e6c8f4859901ea106208ed1dd0d4604746f48dd31e261f2a6e9c1971ba504768ee8e0108f21a8c08e82cf006206446e284790d4618dc8f486630b3216b42d9874f0e9210643678f0d10e203bc444912b091607842b48deaa287035471f51358832097c9a247cf910e22243f091da81eb011c018808710ea1f74911934504aa03d43e750a7a2924692823c4e910993e7e9d0811e9edf1a8c24b4893871a011c7b780ab04e2224a789c59902dd06ce27981b3214d190604887e310e21902757c46f0a5d3a1601880910fc621c4742841881ab0354a4f4def86760cbc1634d058b32450a449c127078a3e7a409c2510599198644981508c83106424bc59923d10476a0191e881ab035408e8f0686ab1664a3a411d859e3f1c01892c31e121a8c08e81890f96023c2cc87e10cbe221c24585751e1a1d3c781411da5863c0c23c86a3059e00c433040d5823a035478382cf0556083c3518ea9007600c4069815b069e01ec1718045015a1fb43f0886f011e105c0c484a52269083e7e38f08823b04743208dec823b035408e8e04840b4d9420c411d80760b3c7e382ab1ba637bc069815b0d4601ec823835481ab047406a8d211bda)) (q (ReplayFast.packedGroup 6 0x233623b81a7226122b632a8a92912311d42da865c8fd713cc29741eb887e07aa2dfc02709770a749e344a3887e4882244c025087e3f4a1a9d0c9030d0cee23d925e85f73e6444293e0854f1cd428a4253807e078a0f6c02d20bd055e2d991f68257347c68e4005800a4cda073c735211d032637b86ce816b192c467888d224901962cc80b480033aa48ae8000800f5314442400180ca032404a80e7000210d499f9079012a16fc003812b0b6a34ea095c043084a11d469d4007812a0b5c3f587e1110e0cea000c0e700ca032404a812b000e4a0c0ab848d110e22143f08877218e0004a8b808e82af094c6a04007812a33142e682fb198215c42448887111a221440588d910ee431c9008005000e13440ab8cc708ea0a9c8a1914f074e006c0f68cb909d653520f6c3b103da12ec93441ed8762128c93441578c4e21fca628671265e138c0f6412b812a055c2df88472342350c095835320dd211e246888710231f8497347eb805e02420abc095207616642da8cbf091a221c82b815705ae348a0abd24f1a45039e03280e7012a04b2073c0e700ca02540ab8cbd1a52094e01792de82af019407380950fd60ecc68e40e780ca02540738d19197e399469040e780ca0254096809500ca055c351825301ce3462129c4790d46025465e8037228647a400f82530b3216cc88c94751f82120c66147eb80ca16fa0abc1570cd702546914157812a04b404a815705ae16fa0abceb5296a32f2096c4371a4d01968ae8064816b189c9d64065819210fc05a8d85258e4b8403282fb1e7d019605a91a11b0a009421f92c700ca542c7a040659b0a009406480b5008610fc02484bf091a221c44487e10fb640f40488065031a0b5c0a289111d3502d609680b525c23c6a05ac43f025a19ac6c192c71dee1a8c321812d019211e48a182db0c6e055c00f82530cc64dec8978189031a39ec88c80b51f8119ae6c78f1d0553009415442fb812a4a0a0b7c4670a5d04b68ae812d019220440b782fb10e222249948d9685f70324408816f25c200ac21d8049083216646cb906f11121f6c17d82a722860b6c00d8017002243740df8179017e1fac6cd416f887602549a08505005610ec209804901e64eac20c85990dc21234442888910ee22043ed9469264a4d8c03384952716051c12b825f112248fc2b5816f293213b40e3866a82df03cc07287c502de1a8c22882db135520460968d9d087652da3b0d32f29e51466252939e81934574064434b872e539a12cc7350a3103260648095086e09643b0834b17f232fc43a87dd108d0d2e3b08259019210dc04a8cbf296e367435184370092211c6b187d90fb60524998886f111246146cb93ab0696122c2cc84a51b42158c3a7949a8ec335d412cc0c9012a1d840968cdf010e065c894412d8766021c21b803700924aac96a87e110de02448d493ab08321f5c3ed85ab04b221dc44487c5264a50ec096923e8ec3032404a8d07086e3f1c02491a71d7e3af43518e29086e477475580e782de1664a3e40c98192039c3b088111aea0b5c97088ac902320446ba48ad9d7a468475f4761887e4b8446688ad087e0b5c9558760919b204421f88ad908e1f6ca6b4847809248846b14811887e00a495047619cae468472c4441809211020f6ccc30ebe32e424181ed0ac116fe04a8cbe87ab120c925433ba7c234d2073c0951a3503260738d8f1d4e10fc06442a9887e542a0f5c04924424ab424641e388fa49aa0abc6a308f20bec15382db0c6e0d441e5834f0cc60aa482e40e7812a349a064d2ab1c8d02560ab833b03c60f540ab94331e9607ac0648055012a078ca1980e728c6055c0178ec11d3a3d442b5818d087a417a0f5c09503d6078e0f18157067750cc8ae8d9e83c70254064805528c6078c04a815728660cec72d94330b7e45bc76245bf832e032402a946328663ebc2418e4b1ecd0cee0ab94331c8a055c04a833b02ae50cc758433b81920154a31943320ee1f84443943b087a3d4204ac157012a50cc78f4157a2ba055a191c5a1159907a67f3803b00fa043c9cf415783d2039c0ab42a785b6525a0f5c055081a0c8a073c3d50076015406494a1220a453447d82a72392039a0abc1e907aa07ac6cc81e907aa07ac75d81e907aa0cec064805502ae518c0f58f47087a123444388850fc221dc8638001011e063474041eb83d636121eac0c909064a3c948837124a507ae19d815703d23aa4299805501920beca319433007604ec2df801b07aa17343b0858303d51d862e68533019203cc04a8505097e41e481d84350b3249740f5848d157a2b442c38523111a12c43d9877d15aa1f3480f8ad30dba359c476838f0e050f5629983d50b0615ac0f58a9b0cda3a6446a8f3e87ab41e421a925d031250ec1a9c8870fc200bc047433b82ae015420681e9064700ec074802100aa032417d825124b107ae2b58ac682af476c0f4805501920bec05b803b027609441918faf08d250cc0ab83d505920b3c0f585e10b9a10f4226833a83d700bc0f543238192495a181d1bd291907ae9508095086a3eac78d4157819201540ab80bb090602dc01d932103ee1134155947e82af00ec02a80c905fe0c0c48082ab11f611340ab41e983d23acc17d81e32786440a0f1c0c9007a103402a94a128660bec05b93c303c6077c03d815f04a2008414480f10d9a) (ReplayFast.packedGroup 6 0x2472981ca2b1346297436b882a972725744b3897512e61b744154b2996522e4c5c88541173d2e4e29e853b17252ca65958b290a722cd217fc05d05fe02da30fcde70c3e346a977c109022250a495293fb1256246496fc50b1e054b569678a6f0a1229b2967ca77157e142c56452c580ba02da484c90929393bf647588f51fea22cc9d28a8314c6142c2bb4d839dfa0b546c152b99b0a346c77a95031e11059e1cb837d11f6059c13d8277254b0444a2b527b84f649ea7cbc27901663e5a417c857105d146621a8518a2df030c56648938fc61f6c3ef8f99004a224a88ec43d224e4a9c8e3505d8106417488e916ea53718f47594fe388ee3f8a83bc437252641da455c43d1155409681292ee84334b140cd8218a4cb00448c842fb838a0bec05551d1807203040514645890a0154187807d00fe330409b93f48127065432292651cb6024c894cef50896346a322c64523a2346a322c7e5114e1f9c46787df0c86065427586450a2e12948948ef5007a112c213859905ae193a894c195011644a2049c571032a024c72d932705aa42e67548d1b1c7e021476546458e6a15bc78685651e0a158c784819509d6022ca62884d0c4a191404987e710763c2c240876b0d3642e48658ecaa52721b44388f9910ee22249439291a38e14ec245528f887a12048fc8885224d05ee947843d02f6211c6c1417b82f64a3e77d92a51b15440617e9100a4f709dc01052738a3a131a935c0f9285943be13c83109f7f12147df4e718ae243bc8374dd588c64b3a39fcdd51ce2501c6e4426d8db249ec39f88ec84cf18dc164400384da000c133525da4ba3ba41488d40a4bb0a4c14c8d0e839b3a8c0e68dce9fc73f8c9cf5251881a114a261c4c32721152e2a59250a4b31b0c36485c2a4af04d42a681f6a4ab495461885e3186949562f885eb1955494ea838f1a855f0ddc1b882aea4970b74966417382e641ba0e9c047091a074c9795245a50e1fcc98a523f8c6212048f743038c7a331a0efc1df214900c60188302a45b0334227522b90aa32f2903c19d03d946b68d6848ea407012486e51ff8a0614048a851fda6920eaa1cac3952829312613c8c4887e30f047fb43ed87e20d9c1f650018702400497f51f7847e10028f9c6d9205649ea8f4d43b0fe648b28e5c04105ba485c7ec81b501b5187ea6b843f0fb644d4054843f1d961f6c438887b28d2187c6c28025223e472c77a82991e0e474497391dba3423c228e8c7e1110e449230fc87b28d2171c43887db087e017c76591d1089e3bd4015934508320a2c2cc85e71e0e187c3518fc51e11474676591d122fa3aa28e8c43f00923b2c9108e3f23a23c0c95892b70386073473e92c909fe3c128e8c2d92599472e20c85e701a9472691687f32919470e23b91bd818244c27d9c02905223eca0d9c473036546ee0cd81971c8120260e388089d7f11f475f4ebb88f23aea8dbc02d277946ce06093d6843f087ca54508b83fe422a466c0cd119945b60749272997b0f0c65e40b1801a02c2882c0c72209417e09a931a8943050482f413d827a1282406c19310191f2604587c8820f00cc08345a5890245b22cfc5a50b3d46a601c93a8a34f0bec7dd51999f3238728c9cf9910ee54628c7c0d1036200fc8bd468f8a763c12091c04f0ed61204347868905c6171c0915185811221328b7d05d23fd2026920856b031605244045095890242528a6c2d5280a123a844c055240e031c84450338526449c2d090331acd05ce4438173110942f601c92168b5b00a485e41578b5a055a8a1c81b03b144d61489346860f1234956922280b7426402d83070d3a529ca29512d910e141c247511b80561f6c43891349fa700947e940bd890a02f2881d0a70cc9437621f938ea0b3493c82c8fbaa193093485346cd8d9a1b1426440bda10218f41868017003211c405e817d214541de21b93a6a0bf152c8d9505d801e464a81ed211023140663f085788ce717343394fe58cfe0f6c3ba4fcb801e005403f4faf802e004403f4faba396484a7cbc3d9062131261ec9482988f0cac1cd94e29883311c62085e9189120d641a80ac9f2711f475b4f91897e51427b3c1d523363e4c9434ef9808e019c449c89324453b16061912c9d8303049e04ebf835e0b7c02080a69d771d3c9014eb7834e486a07bc02701ed16f601e901908461bd42de4eb389021a4c346876b0d653ac601f92169d5700fc31fc1b1242d05ce4058f9902e506ce25f81b28b7b18fc2de4e8583c244aa410d39f1042331a732ce6520313a062528f969ccb4a2c8f74e5b832a40f225ac4790969392e02a94868b2b0a042ca85da9c3b07149434dd38362364a6cac09501a9364e0668fe69b23049c9d993969aeb0d6c0cf8815108935ce1cf86e90f6e1c326b7c23d2702101c1e6937d00ea0d3a6b6c58b29a535ae5d88bad0f0a2e6209bc135026e02e26b4cd871abe064c6b44d618ad215947a246339e9a15bc79e437b8c66165a0b3c37b06e6059a691cf99231d110e02484451f96110a68fc8871a0f1f849094cc7881a11cc9744cc39f721fcc2484cc181760f6405c4cbd8e3e0ea265cc4790e9e4d52621c1b12435307e0ca808e97f30b649764ad58dd61c32566c4771fc92b1e24090d683cf171c0f34abd88fa030c7f24a9b891a1fcc8bb49ab8c6211e497449118526307a46ac2b100f5)))) (q (q (q (ReplayFast.packedGroup 6 0x6240bd8397067a086411e929717160df41a5903b17052e2e0bd8fe727b62e0e0ad844e86fb0e5c94b820f067e08641f9822507fe2e0c19b891302b648441be817b02fe362ca7c861d02762e16206844e86fb0864107817b086a0cf41f982251706244c0ad82cf028a0df40ca8cf329f2009417f91131b890df610c820f02f60cf41f982251706244c0ad82cf072e051421a837d1a3a0bfc01291131bd1244e6b48ea1033a244a5c1c189169f50c49ed42198312083c1cb821908c22d3c0c2810902c92d3e5a782d91cd92d3e10c846308be11740c4817f28520e5c23d818d084e2d36a0a852a884f0cfc19b833d02f60e5c5698165254a4a5c1af93a10d8a187412883010bbd086619e81892852513c2138acb1cda08642974acb918a4f6a10cc46b067a513c213833f066e06240bf9429072e14ac279877b02ca44c40c692972742161c10c861c884f0624a1494ad072e05940c4820f072e042446288b5169a53e210cc13b07f505ee1cb835f04320d14199833f0692083c0bd8faf058905ee10c86f715964f6c088833f0692043404f9429084e05fc1078b4f1df6362c7878b8322ca1a940bd8f08970750c4741819514d52d3e10c86f727b6044419f83492852109c3518111021a027c95c4b4da86206141128b4d05012b2e9ed94290de60864199833f041e043416484b188c63aba10cc17f041e50a41cb91810da21bcc37686f727b603cc08682190a0a491c295823d07ea2b2c5d68b8317162e8c5d784150962407c47686ff0efa1dfc9c083d117612b2e295823d031a188c155816891f715049d243f59fbe0cf49664219a3021bdc9ed810d02121bb40bf820f043208e41a1833d0662188c1fa8b63030a11bc16443f597462d3c12f8b428433460437b86ed02fe08641f98f070546188a10ccbff27b60434084811123021bdc37686f302fe083ca14839704320fd447d81688433109c9c08b85066e188c16c938107a20f7c0a288b51ad63cdc5658218970b109c32f809f17092ffe8c086f728524f6c0888427021a1bb4379820f17fe188c19b82a30cbe027c1fa8b85916a29ac5c24bffa7b60434088917b02fe460437b942927b604442138efb02fe08f48c086f728524f6c0868109041e0e5c0b48acb812a0a04a18818d14d523ee47d923895832b2c560854115052e4e7d887b70a5506366c58e83031a3ab25c2c759175e3c047844b639d5a3a0c0c78f0e84333b1c7b08d531b5a15c410c4b4d88ce528a547ca8f193a17a42fa8c3485030f3c1404ad380de1dea567c45d08ce2ade297858895670f44a7c4285879a0a14a7c4a8f993a32d42f68c3c85030a040f948b5879e0fcca188e6c8ef708f40b446a986660f441fa86930d51194603a8f7c85430a8452b45d9872e059215acb3b0be22e12078c3630d8e03c2144c15b08ad05fe1cb835f0d8a505c9d092970bc2083c14494f907f60f440bf82cf056a194488085d88ca31dec1a48651116a32b46578cb10efe3c3245aca8f159d194678686510bce4f72328cad30be230e43bf8c3a856b0e5c1af86c527424a5c2f0834506860ad42ed80790ca2324c65585e91965194645a8ab30bde32d20bfc39706be1b149d092970bc205fc1a28337056a01e462285db188222d42f78c4a82ff4f6c0868109079e05fc1cb835f0d8a0444a0b93a1252e1784a1485db07e61dec1a4833f013e2d8c55b86510b423c22328c6511cd92ade5a885e316990a261cb93db021204449d09297041e0a2493d813b0ef60cfc19990eb27b60e5c94b93a1041e0a2412892a4955f2ea42f38b44955b2dcc5bd878516fd2a3e2f58a8e850337ac0bf413b850204ea144c01f08da0a24548c32b05990a2600f801915220a24199877a95230a14236881f803e0b32150c5f1133d083e1cb83cb27b64a5c1af93a1282e044408686c329f24c3c128820f0bc20a8417b8a9108ca006422f846b08da3fac1639165044a0cf419b805d051207ec84a881e95230bdc2f08251021a04240889429072e4a9493d913d050e1dec1a4833f058e118c2378feb22c245943be87a30f721144548477ba4aa3de465942a18bc24f6c1cb810d27424a5ca148401044a056c7f582b308d611849529161050e4d3a107c3cb27b60e5c1af94f90d86094498786c7021a0424088941727424a5ca14820f0802100c0ff823d047208940ad8fed0efa433c7f5937f08d6118423792a524f6458414182c705c24d3432e877b0d4211449298aaf15722ac45558a8d155a2adc29c8efd284d083e1e5839706be53e4361825105ee4794189826f261e4f6c086941727424a5ca14820f1fda13fc9c0816900be0a8489e945f254a103422f846d17264c0c29782c7212a0b3c19e9239086a2ffc287931b14512ffe5ff8ef687f3143c2868a20841f53e412882f723ca04340848111028a307411c822507f2433c7f592c508d6118423792a524f645841638287059e0cfc30e92531a72366c60d820f1bf13076086839702d244f404a92a503f611ac7f5413b850e4a9202ec25100ba04ea60dc02522252ffe1078da5296a369a54ac50f0a1a2aea548ca91152a17b42f58b8518aa328c6438c8d194214341e3866f0dba4c2a54acab30bea2b4a548ca95152217a45ff8c1d1676309c6148c1b078e19bc28586d32615326664c8c350bca308a64cc5e70be6326298dc6d31056) (ReplayFast.packedGroup 6 0x118c2368397041e03543dc816729f24a5c9ed88c502fe0b04952417f847a101c3db87b915a601b4157817e82df0e5ca14820f00de0354078823d080e1ee43d8816702de4a5c784821988fa19720b7c643072e50a4107806f01aa03c411e84070f721ec40b3818d0f6e53e41438397252e062423d937d226201d4039862326723c1a0b3c1891cda12c485f8161a52e4712084c45d02dd03c60c494f9079e083ca1483970212059ca1880f1169a39b2088d08b1d7103c6084820f29f20f3c0b3944f00de101c5598111072e05a41cb9297031250c4a14852b01e201d4036807302c21a6c1284161809a2d8c61085950bb6104495240f1831223140b084df01e23c120c6d297272104460c49429289e14ac10794f9079e059ca18806f0212101c5598397031a4a5c140939102220862140c189285214ac1cb932d06be4e8403a80730d8a1eec2ef86a118422d8a088c397252e50a41cb835f27421b1c36287bb26fe177c356811100ea01cc31041118ab60624295811101e210dc140418d831250a4a27820f29f20f3c0b3943102122acc037839703190a1ea638218850352dc7ae418d831214ac203929727220864a6382af031a09469d087ba831b1ed43508b6308a2063210ccef71cf6063c753418d8bba30820bfd3390c462d8a0b3c5d9021304249ed411183122a549674109841e2acca7c83cf04720fdc08492112852059c088417b83122a9c96781711d29059e2ad839705124dfa0b0c45d08c21572088c18928623c140788f730d8e1b2c3ab811115422aec5418ac902e2143c73f4111822214f499d8aa8822329fc5428a890a161e147a240f1958203c45448539150104260c49429072e2d32078c53b0a7a2b1206ac3cd29f101c695293da80df059c231820f01aa005c548817b04fe059c038865102120354078839700de05a41ff921107e64a5ca7c8287058903c60379429072e0cfc1828b4d01e103561cb835f02f6194413f80d505b20c12078c47f0d46115a06ad3db041e09fc0c680f1072e059c22e817b0ca2454c14080710dda1b1c088810908c611840b0843502fe0a0c7b9825115660feca7c80d5079a08646b5428389ba1562084c18d01e20a0c17b40f1872e0424078428382ce118c0bd820f072e005c037816907e653e414182cc85ef083c0b3817b083a0bdc1f9825129f10bfe6b0863285ef059c230817b083a117c01082f700e21174107827f072e19448a982810ab2118c8f7816102fe05a4225804d0b2a094455983fb29f22ca43548d6b1ed10a06112828085ef0e5c26e82898d8e0d7a038c289072e05ec569823d02ca0424107877b00e209441fd428982ce117c1cb817b047a059494b820f04fe1dec03c865108c611740b0843502fe48449c0858907a20f341fa903b0a4208646b7842706020bfc53a4219867e0b220b3c27f2852505c0b38219047a1ee42ea4219872e4f6c084811102f6083c14482f702ce0ccc19f839706be1b1c9ed9429252e458413f821902c205ec21a817f041e4594229815b27020b2413383d108d211bc2ae8f7316523d947958fc71b51114e17b839727b650a494b916108a605ea17bc27f28520e5c0bd820f02fe05849ed8167067e0ccc35382f7252e458422742f7a2ca0e5c1af86c728524a5c8b094172742086421a809502b64e049bf83d1059211a423784b10ac2162406a8b290c662e6c5ce82a38efe2e7a0b3c39727b60424088817b041e059c144c3ff07f605a4037825185ee09449e982cc82cf45941cb835f0d8e4f6ca14929722c2505c13f821902c205ec21a817f0c3a059c054828905fe0a8c1f9937f01aa17562c387eb0b110c0679b8d951b590a8e0b0827f282e18740bd828905fe059c0549165072e0d7c36393db28524a5c8b08219086a05fc9c0823d09ba0356594855b1b5603547984289872e0d7c36193db28524a5c8b093a102f60f44559877527020a2415185d485ff2ebc3bf8bb082cf18740bd865122ca0e5c1af86c50d8e4f6ca14929722c2505c9d0827f0432058421a817f05fe2acca7c83f326fa025403c8167116a51cc6b5858726fe1204180846f0ac10bfe8b2837705fe4e0411e88b517321e2c5d748b59bfe03546ae461d82f619449d0827f02c229d2162c61d08a50a163c58f0c84ff04349ed421995960cf49ed8111014d0636107839727b604240869431044a0a0404a816882cf02546ad8d951bf105869ed8161050a06240bd820f28520e5c0849431030a08941408461012a4a5c8b0845082c30a1410c818902f605fc1cb8167060a08e403a8b6307ea05820b3c285043205ec0bf818d047a0fcc11c82c5022204240ad9251116a0e5ca7c816704fe0d3a45ac397252e0ccc0bf8285031a08f4162821902f6083ca14818d0512458423182c8858b06241a58912850b08640c4820f28520e5c14283490d4e45941828b4f058a22d411e8b4c916b062410c828506920c1410786a722ca2d3c1628333285222d46ea82c8916b0a14353938107a2062410c8349060a083c8b28b4f058a50a41cb858709e60d7ca0b86c7159e4dfc2b04305813e04449ed42c5841e0a1419982191cda0fcca7c825105890a161828397252e0a121bec45f08d614a21a1c18f1b890c1610c8189041e50a41cb8343072a0aac9ed877b022214ac04f88b505450a16182821902f60a14328834e8433)) (q (ReplayFast.packedGroup 6 0x636098853b03b2206c40c889b10ae135c35e816082f705ec7378e2a82f7063c0cc8e1a82df10f492941698072027a080c7b90d6501c601c907a80db036403680be80df368c74c818f032a35da026c45f08da1992018c475085100b60378397005a0ddc200823d047208bc018944f27b650a4295827704f64bba018c397282a4e841cb806f005a0ddc2008239041e01340388aa7072e01bc0168377080208e41078aa500620e5c037802d06ee100411c820f02022a2a0b3c7150a7a0f242784101872e01bc0168377080208e411e820f1542083c0378397005a0ddc201840103fe08e4112850f14fa1df418288f5116615dc29e839700de00b41bb8403080208e41078aa90f462a8a038c04d072e01bc0168377080200c4201877d044a08e4038850f0dba1c6ca17890311fa23bc42a8161020201bc1cb802d06ee10041128239150905861e0904e82030c149b68367075605c453d4071872e01bc01683770802089411c8a870062083c0378397005a0ddc2008239044a08bc11e94290a564f6ca18817a809b0e5c037802d06ee100411c9429157e0e5c037802d06ee1004117823d285214ac11c8abb00620e5c037802d06ee100c3be8401045e089410794290a1a01345f18c73078205c438d83ab1cfe217ca18890506c61b44a17404d806214341cb806f005a0ddc201877d0802089410794290da601341c780710be217ac080942f120604ee4778702820350a41cb89e918de31c437b813b06c501c611c807081ab14f41e4940a80e31df428686d3284a23b4463942f153d01365de8c0d078205c438d91fd285d00c61cb806f005a0ddc200822f047250a4536839700de00b41bb8401045e08f403893a1009a100c1128239041e00c43d18a72806329bc53a8735031a00c2038d3a1009a01bc016820f072e0ddc2008239044a100c117823d285229dc3cd8a6f01aa05a2026c5e1009a460c1cb806f005a0ddc200822f04720c02016c02d0bc20134016806f00e217841cb82b0804325b401040f192ca0082038c02d02ce01c40b080f100de460c17b816f060201d408041d183a22abc5d241d183a22cfc2f18b4083a317ac2f88ba0837311949ef410184720372016c397282a00b206aca6d0dae29d205bc055016d00c6143803114d100b6a14820f156653e41e780f102ce01c40b08397252e03549d0802d16ea2cb45d38b89174a2e5429e818d04a100b69d080d502ce01c40b080f129f20f3c559820f285206e40168aad02020b141518b9a83731b543708b8c82d329a41438a750063094453c402da74250a41078ab301e2059c0388161072e06e494b80d50a5601bc0b4802d02b60d7c17084070da21eec32c86a122c2366c75e8e991e7e3c6c2b88031050104060808bb6805b059c03881612852035429581b9059e03c4a7c8397028a0d5c0b283f7005904061fd8b9d04a22eca016ce9f1b4239747a280e1005a04048b1416982ce01c40b094290a5603c4a7c839702d23df41fb92d51e8903560b3807102c203c4a7c83cf01aa2acc037820f047a0a24203877d0f6e2d841cb929717460ed45d786db175a2de45978bb103a22d0c157807314e506e60b3807102c203c406a8ab300de083c0dc42518f0a09420dcd429274209ac5a98b4916aa2d1c5a8871b0efe3c3491588fd1f1606e2135c2671af106e687c8b4a831b1b5c36e8bb282c308bc0dc407184fe0b04038823d04723f7c1a54071858201bca14840702c22e4c03841618f5e0a242954071872e0b04078847b00de101c2ec92cd252e0b3c7ef83f5285206341ab8b990f6205a432884b10a5e01cc03693390c4611ac0388161049a3c6c7a784370b5209aa1fac2c128520e5c2b18b4c860b0e3c9b642c1872e50540788ab300de0b04203822f047250a45368407045e08e411e8a77242229bc2848f45058b1e2c3c08bb48583059c07894f9079e0ed4559806f28521df41fe82c1058a03cc18283f5164e2ccc36e841d0dfe4e84598441d8dba2cd447588ed2096407ca058b2f0a660a245948b2b1ee6142424984b287eb059c1fe82c1083a03541cb9429031a03c41fa8b5b14ce01d45ac929716be105477a43f5956603c40b394f907fa0b04182841d041e0ed41e7877d084e0e5ca14818d07ea4a5c22b807914d63bd222bc2c10efa0e5c1af93a10da229dc5328a7914ea074638d8271071e5094475885520963ff41d681d128150fd655980f102ce53e41fe82c1060a107410783b5079e1df421383972852063403a9297058250a41cb835f0d8e0fd422b85330a8214f42c18f7317210fd61fa8ef488af1c7ca04890b08a7215c1d44427964a2df4a148b6f0dba2dfc1cb835f27421b1c5bd84272816243447786fe884f14cc2a08f7316e110761fe922487f72e74599853d176d0fd65c78b87082a2e9a182c39707fa05a42f0839702ce0ff416080f100de013494b82b105ee05bc03a830194e229d42f88a6485ef0bdc2f991f485ef2e942fa8b3e858b0ff42ec42c1821a06f215ac01b0599059e13f8166851308f4a6f428794de298c29e8a7885032e6c5b98b9f04a31bfc0bfc907281105be15a8b8082cf083ca7c83cf169d03c6a7c83cf041e06245a780f100de08f420387b10f72062406a820f28520e5c0b3816f08da118c0bf80a7001a0044038417fa85203c4037823d080e1ec40c4816f0962) (ReplayFast.packedGroup 6 0x3c24a5e8092834b023c68d80851b0a49b478480cf086a52dc049d1791de902160478d1b012a379c04682551e0e069477a9129081a00f49078f09010a3c2c0498f0308e623e421185b7005e12dc97386390fbe3e641578ea91f3648ec73e8fb71e090abe34e82ab01a6451402c4085811e346c04a808d04aa3c1c0d28ef5241e3c24894862725ce0b5c3f387e1119e221c324848f0b3223e47818571010906960478d1b012a023412a81a48127023c68d808501260abc765808d04aa3c1c2b883b31dea483c78482f9a6564b9a157c571091e221c3f082d127e5024e049808f1a36025476580850ae20ecc77a920f1e120b5499593f2810b0abc04285e1011e069468d4085855e023c68d8ef5241e021478442af811a3c1c1578093811e346c7838095054502160478d1b0bc20694754808f1a3644a40428de7219a482471f8f050aca4ee2042c08f22523aa40428e3f264e1f7c3f088871f32023c68d8ef5007a44a494381c306a639f417c848c810b3aa404780f3010a42e40498e7c834b10dc0728d951d95039621b9500810b023c68d8fed22be3c14252808520ee3bd2042cfed1e0a023c68d920f0896021407281a50e3d0abe12a82a39d96347c89342559b0a379c027843d11563c2c1518ea923d23c1415782551e110abe21e8846854710f415188471e110a8e02788ab1e1652fc77a8475005e023c68d80d3087a013c3188699251e449c44388850fc23e6443b80911f3a10c416782e30b8e4bc416483510d161ca41ff822484ab18c434c928e848b0b6c29a8fc083a70b4c76540cb8fb6489a047d44b1d96023c6c2805f22ba187a047c1d31dea017c012808f048a3c1c224861f08aa44bc25d92e120f23b2c7858e3f090a4aac0c88ea91cfa032c884424583a63bd4012843f048a542c8ed42459d9607b621f91de811f10fc04740e5808645c423091ff0849023e78192c71d52039478281ed0ac615bc786802529fe3b2c2468025110e22243f087db011e307c0c48e7d03c20ffc1238245019605149118de683db039478292c71d520094903848b1c7e221c7f687e1183e39f2072d2c7004a021c2b292e3240e4184443888511121f8443b87db183e012486e9325223e0e3426984d502a21ffc07282550015074e0e98d850f9e156a0e9c1d3093e379a0e9c1ed1d96074c023802b088a0c1c9e4848d071a221c442886f1f324eac20c80ab015a1b8409383c504e2214c3e388f7108240bc2d4844704be3c24783870505be1a8c62693a1187d07b60158445287d074e0158d85055e074c2be93ab01f60a8a0e9cd8503a63c0c0238445055e478475484c91cfa104c02f88e703da12942b192d308f24ae2264c44526b646da157c44500560abc97a84452235074e015844503a64b0c8ee8e7d1d5238fc7f68f0525c622144448f990fb63be20e9c02b088a13246f392b703a6361472d91dd2725074e22284c91bce4adc754857d238238fc01f81b1242e074c784457d888a4d02264c413298e132477a8d851cb61f84443855b888a1232153c2a70cc9132677a85f31a36127e015915d28923b2a24dc1ab1d610d4e9078f0909d614140e181d51e0a0d4c76580931b0a3e049cf8d931ba61bd4252818909921a1c24d85630ade03342ad8f0d0eda0162049c195012645321a9d20f1e12017c0ff831301a642e48bc8d8501264ee217cc4371dea10f4783803d086a127c06982ab22b23eb47e583af05f20d4a24fc4371dea23346c2843d1e0e483c0278ecb034a3c147f684ff1c7e4c9c9dc87df0ade3e647868fb90afa3c2a0d2c4371dea00f421e8f07086a013c76587571f7202ac0568f0b0386075417193611cfa23346c290c10762127c7818565277238fc0d2815b01d2457c9069166893f00f423988f92256108c24f91508eaf1fb47cc87e1110a4edc78191332426361238fc1c30e3d1cce94387f3224d1c7e9f192868e1718dc23e84708d6b1e7c3ba46a98e360582343d0f1091d194621b886d10e24cd44448563262918ce1598c228c470b74a20461d8d4247ea2f9c47d05ba47422edc28f00060e0419045d9819e15522ead3c925e61234183828d052a22147cc80ab078a049c89c405b890a016a2aac1bd1fcd0826240869721ad059e28482090f02059a29fc0f902a240449d1452b841a4be2290c6d711f6225c381451d87161b5c1038c95200640ba259c79109650dae10680fb0f1a4be41b5930489e30e7c38544df873e1edc56a406d80da0372259c38b04224bdc9b644938dae125446943d987b252ea23fc6eb28cd11be35a86bd096511a611a8457812e0702213c6ed2801107636a870487fb049c1048c9082a704a40a943fb8dba0d6c42287d3112a241425986bd0e8101661fd805900ae53c21fdc07d00fe0a940af43f78a3e13121fac51d09890ed691885190fed0e5e0628fd8815f013ca1a404b905a23dca1240059192228c468883d1f320ba447f8fb9015e0c7c9f783bd000a14fc025871d26ad0d9e2cc905886bf0ea49a4874086af0ba441a434b8a1a1d02182c93f06031e1c49d42f78bd2292a162c8cb091d0b062aa83dd02821ddc36584da85630f140938ffc855f011c0488fd31126425a151c445060d0a1e63b817117d50a0639990d284f70f34199840884ef0e3c2fa870484d70efc1d442518b821a1c211422587a21dda107c72d1f79))) (q (q (ReplayFast.packedGroup 6 0x1e2c574412f82e20ecc7438dc50e5604bc661472b9e1a15bc73f454f95ae2b741308ad886db0db42a788fb0782049c3958ffd11d61c1498886d516d11cae1398275166d1c9e09393b28a9f2d745958b6704ea0ac4475931086db0db4471854f179e1c9c5f2454f91a223221b6c36d04e609d42a78bfa8d7f1cb433ec67f0cfa20e485b420f86920f443d19023108e100c1b9818d0d921cb439586bb20824ddc11c822911160dfc82d820f0eea19fc33e883908e2294c4ce8a470be21afa3bac34907a21e8c423905b204641049bb81ff047e08e4114840306fe222c1b9818d0d921cb439586bb11261c8ca6e85330d5e196435885e10d7e11c42a9848306221ddc3ba8ba9163e329c393c0f90e4d1dde5e988a3180d1dd6786877516321e2c59047758eea1e2c4688baa8eeb2fa46158c57112e2e5a35fc96f14a6254446889da8d7719e42ef45e78cb21aba107c34907a21e8c423902320824ddc11c82291116100c1bf8373047e07fc82d820f112619e42fd8fcc841f19540c687230e5a0d241e887a320824ddc114888b047e416c35781830cf219fc41c906b0a5a294c35d8a54831b0d241e887a3108e408c8209377047208a4445840306fe08fc0ff905b07be1ddc7f287750a66436433c8839031a224c46285990caa4034832820f0bce32a46358ba9163e2fcc41e8cb68bcf179c35dcf0d1e121ce43c58e7f17d205c45cb45e797562fd462d88971641083e61588cb186d06361a483d10f46211c811904126ee08e4114888b1fca1dd441c877708060dfc11f81ff20b606341078655201a236c35d8c0b17762bb460a8c0517fa17a413a85e68d7709cc12d86bb18da2c2c6298063024e0f140aa46bb84e617ac35d8c5d15ee319c03181270da6404c38246bb8bce2c1433bc2851619179e0939311083a23ac07c82b116ad153e07c841da62240440a8425b979a2f745928ae10bd62342107c25b041e2f341308bd8841f083c1398669083a31ec5858c5320e2049c2f3441d8cd2107463090710daa534220ec669083a153a2f3c3c52371153e1398669160e2bd44a29071078a41ac460854f10a604c4581441d84e64c4447588b7056241c4628425b97762bb460a8c11180a2ff436c85e304ea0ac4a67420f8bd6179c63d41d1806e51aa0c6c34907a21e8c423902320824ddc11c822911163f943ba88390cf219a43bb90d90a66100c1bf823f03fe416c3af83df083a1e4c0c6865503a2434c835825b041d07463bb888b1fca1dd441c865720ca07fc334841d0cee436416680110caa09cc33c86690a66006c00f811920d60b74489854f03a222d435d86be831b0f7c1a4875f0f460f44423905b204641049bb81ff047e08e4201837f1fca1dd43bb85330452222c86c86790cd210743c9883903191afe35f8afc831b09cc1e086770cd24364240853307a21e8c201837f03fe211c1669093218242dc00d80112156153c10781190d66178445a86bb0d7e2be457d8ad902e2063235fc3c1024e214c1b788c1114220742e881d90d7e05c426b8b648d770f0446181270d75230e1e088c302621aee42987f5118221642e886bb0751230e58a8b1715b61bd470f8b12916b09cc83888c12766049c098826115f120e604d865921811e4e1e082cf10721e4c45a8b4518062bcc13a81271f4249aa45ac5990782178c4618ad7166e049c13a88b4918705c47658e830642188441d8435254520e659c8aeb1812234c5fd4793859e3c347658321107223fc4618b45185a2bcc3c9883d82e2143441e48ff91962cf45778c0111a709d447148cb859e3c34765878b064220dc82b864f1e12195c32a8c32883b10745918bc517722efc56f8f0d11a21e2c2f18bc7201a2f0220ec41d1196234c5738bcb17e22cc407c83bf201a2fdc47f941891a71b642f588d316562f9c5718bc9201a03e41df8bed06b623fea0f883e91a7234c596900d11f70a1459948d39e1a1e2c4688ae5201a2ba2468c6d901f240ac98848cb97aa2f3c5e8900d11930a145eb441d8bce41c445b88eb04c210745ea48c58eea19e43bb85331fca224c4628bc317a609845f748c5918a2d046038af1185e03e49358127200923164518261195a2c7462c8897174122d694493109147313c6358b6b15fe225e13888e29127224c6318b0918fa2ddc6098c75024e14fc3c58c7f0e4640341308c7891171cbc7ff8f830eea428427f801d111641aa449c98317b61cbc7ff8f830eea487c445c09b0cb20b82423c393080520f607c86df1ae920d6306844c90334134a5447f78332357a3f9c4fd21e91fae23a84228f9f0ee41388387246d1ede2b785788d1318c434a86888f3f12e426090ac858b15bc16291968ef7055c7df43d984f20f623b6c4f70e4a14ba2bcd32b0af106460c88e7c8eaf347c24747458386491238fc73520c91a1e34c92f08c3f446425b86392625163672c843729850dc61ba837103f5156e07f835a82af13d423381568a6b4a2c91f44d5870a47ca186c7450e96434a0bec2dd0c6e121418694410592005c00f80bf02fa1c2a264c47d007e06ac9f2825501b5127e21f906e889311ec053444784ea19bc7b643b387820eac0ec838d903a21721a9c3b925f10d4636d87170b1a1b02183c0ab0fe641ba157c8a5109e4b6c28a425585be41ea049c56509ca222a042c08f1a3602146c2926d019e) (ReplayFast.packedGroup 6 0x2934551c6f70b852a86236801f1fca1cbc1654a9f8032119405c80bb0cfe4daa54ac6eb09892a46208840d0dd2170a545cf0d08d6117c2068013081e00744ba852f0f1a25cc23f92110dd62a2608c84ca950f295c52d877f14b12a163c28a5695073c34009801d0232048411e847f11452a0600f912094ff117c00980a1067a029a53ec54d1ffd29ee19f846d003e0ccc163495d8822257253cc847126929de6c18ec894eb268c52689b384c22782323c9b31492191c52c42a185422922539c40d002600640b7d49d02dd29c65388a73148a1dfc5214a738f0a1e2c5304a7194ba297c3c08a40850f26044b589ed050e2532537c91312e119ee208867b1ef5269e4d3825d04be2762536c273105529a64fb8a690c2222d2535ca69116a184450a4a698c1a182c4654a6794ce29843c48a4294cf1e3c3c18a4494cb098490889e092df25bc52e87911485298e1308a4c94a7103477a4a1b9ff60b2a1fac6f107e927a652f878314b92726786896f0f1a1e0c9b58a5e937b3c345038a050efe1e2c504936b13f926764cf839b1405260e11a893a92df1e343c78a4092db25543c6894692bb19e42eb4951882228048168992928b152426c48e38e46434a2f2ca050bc627fa0dccc47204606e217bc5e505ee28422f2c5e511c5250e50585e51445241e2f585ed142d240e284896a91ff103403b845091f7285c50c877f143919ae33589bc91a7234c4d14847908e247241bc411081a20da471c5e3142d23464688a548e571234395888491b709744e848d393261e344d048d194a61e3450048cb93ee285c3c68a189193296c52b8787140523164cf88c384c2277245aca5914ae1e3450148a3947e29643c58a56912f11b400f82db0595225652d878314b1224e26c892c9117007c0098019003a4fea423c5eb127520f6235846527fa158241cd1b90ba120de37485c0903b147c08784c6900f097c4ca427f84fe248a3ffc2c705c64bca3fbc9231266098448e47f39f761fa67cc87d3910a524a3d5c6f909951e4e145814500f51dde25693228eeb10342264759881a05be0b794a48e731034009840f003a056c9e6403b8076033c0d5809e829f049c103814e8e5b0dd4822472b9f3241a2386c481217516f623185bc8ddb13cc20684bd096e1fca220c4411b7d06760ce851689e31eac27846e39932324c61885ed19550ad615a81848a23415c452856f0e72144486d46cd8cae1e9c3ac43d987420f621a5c6d30e2a0d2a365c39b068a414a363c77f0e2a4c3235fc7af07260ccca71423984724342002c0050c951aee394875a8cd7272c3c689c881db03b48dd87f71b0d03b681a8d7080af015c07645539c0a025469c45458cd6381a20fc41f1069107609a83dd0a9a07dc7ff92470b0904e609c81350ac10fee36b8704879b049c1dd8ffc86a31b4c3c5870286570f341958408831b0e0c07c86df205101ce20e8073031905463da905480e71bb43748c69192e15140a88073083a32120a8c4cf193d01ce0a880731fa20d446148617193d0d463768c690dd2098464b407382a20e943768c690dd632241fd80f301fe2e1c0398be1043651ea039c3fb01e61df437386ed18d20e041ef81510dd632241dd8351191e082c1f588671136154ca15807318510fee3738ca50dda31a41c0877d0dd632241fd86eb19121b9c6528509191e0d463d98c9e82a31bb463486e9192e1bac64486e7194a1b443638a1b162203f435d877d0d9632149848151107e21143e98213040e3fd444a8c8f17c21afc64584950252135c1a8938a8d97107435d4151870603f4984884510821f444328f8d02a11b260948c908d7f050481f46bb8dda31a43748c97193e133c2a2c26118510d461a884e523e2151235cc6cd231919f6a0f88ea8cef210447693a28cb3148c3d6901680e7322c7f880731571188632b82e08bcf14947f74553874a098464b86e91f9e1c3430587be8a9f05e4905453f807641720ddc1bb235207ca20ec7b5193d102e119822916510ece11f87b926ed068609494210ffe201c7fa88f709ae1ae4381419fa822067c40a885c8323067c0c881a086db05c41d9431f8d961b0c20587e909950ac61c19418850f05c41b6428581fe03ec4a142839f42506212dc95d12c209844b6420f8036428a0d1c0fb1ca506361cf870c825f08e47d3406186920f443d18847059e0f7c9bb840320b6408c82081ff047e08e4114837f111606343898723041e04bc030825b0346317c5b98c0f160a03e42f581270839068e0d1828516f9068e0d1867684b7096c5dd41a3824e068c1428c66834703e429f841d0f1617ac60b406198ca2c2c60a8c7717ba2dec64080f904e6049c36f850d28323b2c41f88450fa60ac43e88815120a0c7c0a781a30e8620dc0309018825f0634396834907a21e8c423902320824ddc11c82291116100c1bf823f20b604bc141867d29b90a0e39687230e2607fc299876f03061abc32186550cb214b41418b45174a09845b6428385062fac1438b1b06db049c1d942839e1a1cac2b7817117e22f545738bf70dc649ac9a58742825f083c1a483d10f46408c423840306e60634364872d0d761c8c38986cb20824ddc11c822911160dfc1ba823f20b61afca6e85e70a66222c0c181ff0a5a0a0c2a984830d5e1ac418886550bc2188421a836d0a9e3c34765812f15c6)) (q (ReplayFast.packedGroup 6 0x1b40cf84cf01fe01b418b819f0042081c5548a5305e6266c12e921113b10bce403841505e50c5e206840f0dd609ac54584c485e7097c4cb42078c1620da0cfc06d12e2271c4c2826b0772289c0cf8a4907461ba44cf9467070e09c418c8953040e0f34402419f94a610540c6ca152072267c90888c2804303fc0368a53081a007c009840f00320074554818d1516257c4b282f30042105454a8966831b03fc0368aa90032119405f818d03b626b40cf892885e71954560426b881a103c28f8a9483b710dc529418d846a248411a891b01fe01b45548231046a07fc5298929122e049c267891d00c609c418c8439100504362088a130c0e2652036cf0d0f1a0f7c00c846512e622d44b789e9031a01b44f8872f1fca02fc08689b5130624ec0cfc341012e0362086c46d003e50f2036c18d1e1a0f7c3c6871b033e25b403683870702234c4ef810d277d01b678682f312de0e9c1ef89e9130e0eec45a806d281e152451a813104d626d419483a910b21fd40ed83e51d9509ae236801f059e0b2a036c2f312de08c44c383bb07be22d420884650cd624ec03689b5062e09ac42c885b10ae20cc43283e7071a09bc13a85df11a10e363fa81c905dd0bce4b78231130e0eec4f483df116a119433486790cfe23443358275127601b44da831704d620bc178406d8682025c036419f8e360f7c786878d13d206344c383bb116a0e241038127033e1fd4101c1db0cf219fc46882750cd5076e1378f0d116a10442ef88d104ea09cc33588d307b6503c1978533062202a40ed838d0751067e786878d031a261c1dd88591fed063678689e912de0f7c45a878d07ba08844e48a7d0a9a0b0497e86690cfe27c451a88d10cd63dc438d8275033e063478683df116a25bc4f4854d07ba4bf44688275047604d40b681fb075602a454f885b273220cc469831905e5067e786878d14fa27c44e4867f1ee20b0451a8221083a3c343c68275031b25541c48129087503fe786878d07be004c00e818901fe03cc25088b512de27a4565820312aa483408d8f83041a27c41db819f130e0f742a692fd0319067e206840f02e2067c28284c48407062478684a112de27a456583df116a03cc3c6823b130e080c30d83bb022a40dc4ef83a1146a0e04a0c89f1026220fc420872f1ffe3ff440b88651fca14cc0ed83e705ca19aa30dc20301e628a47c1850f13e20edc0b8819e89430624009801d094211fc908812089430624009801d20790636468818d03123c344b789e915960f7c45a80f30f1a1044207850509823fec4f883b7074204544aa8389041a067c0b889871392128433f8a350cd604a413a843b8fea21647fc43a181e60624009801d13be04641c09419107e2154354898704770f741139256831b3c344f4896f07be22d43c6840d081e13147eb86f909c23f944ef8a350cd60e04a0c83b904ea20fc7fe8131130e05961ee944281ff03fc11d843b1e1a1e3456e81650f56277a0b2cf0d12de27a41ef88b50f1a1044206840f0702506441f818d12da40dc51a84cb0d861bd47f28a4b0cd60ee413088d30c0e0e84468816504ea3ff20c6cf0d0f1a25bc4f4840d081e083426584e1146a04a40c6443b83123c343c6846b08be14bc514850f1c8108ee07f921108761b2411d86110c2a186c1b0c8c5149108ee908818915ae2b74529823b06c2185c30589d51c810d865138a150a1e0d8211dc18915ae2b74786878f08be08ec5058a0f0a1e359490d858884773c343c7801300322b9c0408ae900fe08ec2c44ae994a63c345698a210c16105451d4ae794a60e8c30b8ae39492105451346c981fe48440c48ad715ba294c3ba86c90872390a21dc0ff2422062456b8add14a6103421d8ae31cbe10e422686c99e1a1e3c50789d1141628747e883812832276c4a48845141a08343e886c895c7062452983f90a1e06545138a2d15522b2c50584391c4110ee07f818915ae2b7421d83f90a1e289c51686030c2a276c5128a0b15bf10ac50f443b83122b5c72043618876339207fc0ff24220624786878d07be294c22f840d12de27a456587ab15be28a407d896d06c21bdc52584151196113c2c4921b12252b7e206840f11fb1be426647ab831211ac22f840d081e1eaa07fc1891e1a1e341ef8a5308d6117c208840d081e03fc282852d0a5e2b5c45a89e913be0e0436f80f912da40dc51a84cb0d861bd47f28a4b0cd60ee413088d30c0e0e84468827502ca3ff442988fd118216a42d187431eda1c6c334927713e10596092813102ca089c4c340ff9e1a1e3c5718add01fe2b7a4eac50f15cd03fe1428aa928ce3f4437484cf0c062b9c07f89d495cf288c4e98ae584c2265a571c78d081a277c07f8ae1898e28a2142c28513a603e44a54adf944e03fc4ee4add881a131a56dca671412281c3c089fc95732ae45014ad98dce238a56bc46b08be1034207852f0dd6132a569ca590f1e28fa567c6f111c52aee55d910a959711ac00e818514fa06024f4c9e90f1a1e1c53047ab8f5614ba564c23b124d2b16378840d081e1312560c411081a1ba430585ba957f28fc3c88a5695772aec522878714812aee3c8878914bd2ae652d8789147d2abe13089d6955b10ac5184aa9881a18542264aa787b619fc87749db881e25124eac40f13ae278c4ed89d1085625144ea4aa58822103412e825f13c2) (ReplayFast.packedGroup 6 0x9be1378237047e2462137c01f0026006400e896b04664fea031c02d0042281452f83d100c60e4c2018021140a3c3413783b31145018e0108a0513be1b7c03183db14fe09bc4b989df005a297c0108a0503fe3c344518a83045a08f4565898712aa3e0c489838301f227c428281711ae9018e0108a0513be018c1bb8955056203e44b983db846624ea1bbc021140a00b452f83d121fd018e0108a05005a297c1e8806321fe2552031c145108a1f440108a0513be0ecc520846b08be1034009801d127608a411989870a5a04641fe8ae0805b0084786875f00c629c4543802d0efe28141bb83b3847e24ea1bbcf0d0efe101c137c349127504e61c983cb080900b678680630ebe29c4010846b08be004c00e8a0704de0ddc0168139047e08b411b80a1030214bc4ba83ab8236244a09ccf0d00c61d7c5438a710042281c09c83ab208504e678680630ebe29c41bb846b08be2ada016c46b08ca08f401681390b0d0dde0318021140e3c343af8a8706ee0eae1a4893c86ef1d7c78680630042281c13786f9074229c41c9837708110e86236846b07960a021c6c40d081e235a1bbc23f127909be0318a5d0042281c786875f150e10444f0838504de181c52a83770bc2183c30c8a4d11f64e3447588b7088e311c4e543779e1a018c3af837714a509be0318f0d0ebe294c13783778eea0e82137c9a313c2298c1378a2b00c63c343af8a8714e21034009840f003a17ec30686f514aa23ec26584c50a3e046481b838c86e70ddc1b98349047e1022137c0631e1a1d7c5438a53081a09bc1d584110c0e29d2137cf0d00c61d7c5438a53081a09bc1d98a4d082a286430c844c8767018c786875f150e294c20683ab906a0e8621b88fa84df29544f08f0d00c61d7c543840d134629d441a88fb087e018c52e86d904e617ac0108a071e1a1d7c5438a7108be004c415825d062626dc32a82e120860ecc0504063a4223c3403183a1033e09bc5298d7315c6285481c8360874329643c08a3e80c709bc804820700c62934137839f14a6286420a8ad51455018e103826f1e1a1e041d58a3b1552484450880631fa24ff430183a080c7081c4ec8aa91422067c5118013003200744a7811f01fa3f7430b80811336018c67143ab84de4024786878104de0e7c1d583db15aa28821edd211033e274c1e6c4cf15c90eae1378a53082a3f7430b899524220e8e13089d084df1d7c0108a531e1a2b6c0cf8a0313f209ae1038aa913fe063620a89f68043294c78683df00421d7c3c18adb13d22254554819f040e28645158415149900861ef8f0d004229840c688b514ba09ac526826f0bc2178c4ae88d084df00845308f0d031a0f7c52e838b04d6293436a826f29a20bca137c02114c23c340c6896f07be29741c5826b149a0e8c46589db146e1b549b58989077604c44248f0d116a104413783170bbe234c468861904ea1ac4197866a87472974786840f0bde4e3447588f7116e0bcc9b5898924f227cc1d18945146d0e8e09893b307333c34208826f0bbe10ac46842f3916a19a433f86790cd6234413a8f6c84d700840c68a5d07163c344b783df116a2984529826b11960bcc46985f5062e0e6446883cd0cd60c641ed866907560e8a1edc40f085628dc2a484db06f21de21e6cf0d07be06340108a61116a0e64468896f04d6232c1ed867f0ef215241c643ab905a23dc41488b70ba21adc38243a3888a0a7a1ccc5fb12b90c5e45a827304e2234433d866a85e73c3445a84110c1e181c46882f304ea19ac33f8aa1065e195435542f39e1a232c45a84110c0e234417993fd07190bce52e8f0d119622d4208860711a217a44ab82f314560fec47b8317071b10ac51b43178a920b047ff89890e4e27ca179c60f0822103437a85c084d7063478683df116a103441a418d804206341038a58831b00840c68a58833f1034009840f003a11fc3758ad504d60e64544418d804229340c6861714ca268a0c6c021200e063450c903914e906368038a4d14a6105451586eb20aa29d207fc6150e1101b637582f280433c343c780ff00da00840c6896b14ce2b4c7f282070d8628ec82a8999033e18545078ae904c2275c179c399022e0d8a0c6c02101fe01b4529831705e60634554867b0652276c7f286c30e261cbca339055071a0e8c56f8a24874710541d0caad148d0e364ca8a0b1422252450689e714260e1c13986dd025212541db8fa2831b0bcc5298a4915c60632179cf0d07be104420783a30dd217f4a338207112a289c4cf895314a2276c7fd86dd070e09cc51989ef02520edc7fe883f205e27742158a6b200d008607f806d1e1a294c01082f3062e0e341d088951552081c19443a194a611b423289db26d60594361871328ce0eac1d085fd040e1a321d5c4650eea2aa43049444874319a41d08a15132a282c5088a0d0cf21b7424a8d6d14250e865718679075610544e2899b148e253c51883190bda0e821d5c9c1132e28944a58943143e0c641d0c06302521f3a1c6ca53074640e419481650d8641548248ae714290ca650e8a4f082a28b2179cf0d0f1e299c56982c1145e133c7868ad3033e180c30a8a3d0856283a010c0ff00da3c343c7802115a6270c4c084cf13320bcc0cfc19f040e28ea179c3191e1a2b4c2f08615141e2ba423f894d024e018c3e7419f9332401c557402181fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4c13089e2809b01b40318a53024e018402694c6824f049c1c987f6824f294c8298349086e24a2092c9a713362644132898c822724cc4948415125501ce036839f00c600b4039812514b501ce0368063005a044c093900900e5049e1cf905306924024494411380da0e7c21a8113024e081c0368063005a294c236846b0652278c37581390501049e0368063024b0f442024113886a01b41cf8063040e00b45298113094a105419490530d960cfc4cd825d1361044e08982070dd60f34511411380da0e7c0318207005a05440898261149e414c12e833f1361044e4d2905301ff0d2448e406d8042294c03689cf0226280c10389ff01fe10540aa89f881ff0084089812513fa280c0d1806d08d6117c4fb80ff0a4e0642092c1130042280c0cf89f904d6294a089c02102263c34502878b13fa018c2c3411380423c34502878b13fa01b44e783850dbe00b450480630a6615242a689fb12f204c409389e50e36044c0928947025e232c0b28f8713f2147c2c441659e1a22d40108a05070a294c44c889f108223d481793110b4627e420f89fe825f00845028385024e27940108a051e1a22d40168a0914a610ac21c8a011b2219e41cc4127826200845028f0d116a00b45048411081e1cbc7fd92791fca19a433c866b11a20f1413a884b06de22f444f93171f0e27fc37a89f8824b00840168a091e1a28143c589fd0a9227ec2a68979026214cc03689cf070a22d42068113103a27e47c39021113222842f08493276625742e588d0822700844bc8f0d140a1e2c03689cf070a1b7c529896302c22164421855b006e10dca45406d805a00845048f0d0822103c9088a050da61e2c4fe806d12c6049c8698ffb0e26279409789fb024a14cc2a6897902260584098820110b2251c44d838d1f0e27e2092c021081e10440168a09024e3fec4f28063242228143698f0d0f1627f403690d30e262b2c45a8a5302ca25e44de83dd047619fc33c81f7128e19ac468812507220efc13a88530b0a241428294bd0e8505962078411005a008450481271ff6018c9088a050da63c343c589fd00da258c235845f0386044c1008947071a14bc2c2412f881e104401680211412049c7fd9211140a1b4c786878b13fa01b44b1854905823dcc4bc81130402251a093c02100c6484450286d31e1a1e2c4fe806d08d6117c37c8ab680db0084786802d1412103409389f900da232c4ed89fb025e1b0c37b816513fe25e4098844d0042281478688b5005a28242f0861911a60e3c382902111d614cc45b82f30ee504be50288cb13b627ec45a90d30e261dd42f08a690c3218144ff88d311a2162c1c7849327cd01b6010812713f2294c2088013086a105403689ff0dee0942093c40d081e045c28f88fc80db00840168a0914a61044207841513fe1bdc8698ffb13ca01b4833894680db3c3445a860f11a60c5c0108a05071e17842068d9112f226f434a925880c70084235845f00c6049c09789fd1406068c036852d24220642036c021024e018c501820713fe294c0b8900700da18540c689f882e300840318127025e27f450181a3139e05c40c841a3840e27fc52983a508fe27e420a871113ed06464e78a03002600744a3819113f2047c28480fd1ca50646103815513fd05c6010812700c604bc501820713fe11ac22f852702ab1bac82a8261132504be010812702e2049c0108063033e27e4235845f12c614bc2878ac912c627e4009801d128e046c0d1412780c611ac22f8127033e08dc2978237003a004c11e811b08be08fc050846b045a06042b1891304dd049e016846b081e1194093837907a20f3c522898b0aba136c3478a38824f049c031839f0805049e0168a7b14b60fcc031839f024e4c7435a412788da2a04192881f005a29ec52d806314a611ac206801f00260064232801d1f063ffc93c81e11f9244840c0833d066e08bc03d8437142a182422840639e1a04bc093815500c61e2c01682b1111505561a4823f1145049e0978f0d00c61e2c01680210822103400c88b5141227f410189470722049c4f28155137a08841ee854d02ca08ac334867f0cf21a7434c9099159607f4361866b11a216ec09283bf04ea27fc42588bd262d055601080631e1a1e2c4fe8203128e0644093c02d0042282478688b503fe1cbc93c8a7d1fca19e44bc866b050e234409383c504ea0552101cf0d00c61e2c01089fd005a28240ff822704622b2c7c18112825f3c34031878b03fe00b4010812f116a28244fe82030e5e3ffc93c8a7d1fca152433c89790cd627ec46883c5026209d414381551592251a0aac39102a90a1e206805f087e113c46542039e1a018c3c58021025e27f4101822b124d080e010812f1e1a018c3c589fd032307fc0898171846a249a089c01d08d6061c010897913ca1c6c206896302c205c442c885d108620540c885050a1e27e40898947071a273c263838501e65062089c3c1005a00845048f0d116a049c1018112825f3c34031878b03fe00b4235801f0026006400e826f03120ac453888a327f60f44114812f130206044a68f8313da1c6c1e086a9050e2164299811329ba4bf433f8a3d04ea270a158cf0d0f1609bc0c481ff08d60074116823f047a060448d893f122e0ac47c189248563049c1e889390e360f040b0836d10b214cc08994dd25fa19fc49a82751241) (ReplayFast.packedGroup 6 0x8ee373893a845f19a402587230516104420786790d9e24d437786e70de6211c499893b124641c4479931081ff24fc07f893883733ec449d40ff8096104420680ff03231bbc0a8c6530b8503fe25280ff02a224c40b7893b14a601cc2068933022617c40dc89210322111c1288934832312940b7893b00e624cc2f888b711d6097c0c8891f122e0cfc14441b980e60a2c02586bf0fed05be52982071552044a0a8ca531e1a012c3c2893b1272081c0a88615022503fe025807b8f5e24e203cc279047501ce252891d00f224e402583450f5e01cc52981130c321ac203cc91d0096104449c86070f5e06e2039c60f0ca61aaa025c04b127201e40098019045e01fc13586151275012e49c807900260064117807f00e6097407f893d0efa017c0b7840d0da601ec138804b1d9e3b843ba860d0b52291a12ec40d04a31814226404b871e09cc2f5804b053d01ee49c807900260064117807f00e603fc03d891c81ff1034350844c80f7097412886fd00e60f7c3de822700f224e418c89210cf608bc00f801d002600649fd893d00f64ff4496893500fe10d4235845f081a103c9ea89330fee235c495852701fd097637e892704d6178449e80731272097413f892081ff142424a8f411e2e03fc7f0425180f2004c00c822f00e601fc49c840d0f7220d422685e104e2249c039893d071e01e40098019045e01ec49c89330502098412842818efa1b4c38088f710d223b4463840d081e1e8449f8715077a1b1c97f87410a5624ac0cc891709aa235c491425d8efa24ec49e86d300f224741c7870111d6412c49c801f0026006400e87a30f7224fc9fd80d5123609e4a0489250576247c38a86d3071e1c0447688c704ba3e2c1a5892312564ffc48c427f8efa007c0098019003a0c6449387a30f721ed449f93fb12760f1c1c786d30e0623ac82580d5281609e448d427b8a0e213a13cc5330a7207cc4964277881a103c37c84c484e301e448e426b80f229ca11dc53d12350886208840d15450326208840f019101e649c807912790506235840f08ca136426e81410ab907ce207814109b504be1c8870280f30884206844d00f2088420886070ebe11b420680130032119449a89290eb201f409783d90d2624843378437087a3cd2097c9350ebe103c41e8f73085624b205dc66f263101e6026823b0176013411084110c0e09ac49f879d0f4204bc11b8079124e07fc026877d003e004c00c801d126a24a449d93fb12420e2c36985e9041608441dc87011236246447583dd026a21540f9816d02f250444924237803e004c00c801d046d09ae05d893f025e01343ce893b124e0d4c490425184fe246205dc2210026006423280bb017209441ec807d0eb109461108774846f249c9fd8213122d0886110893d046e013411dc7a3127d08de110893d009a1a6c3be82370796183c2f084110c0e05bc38a823b21de24d44998921088e19bc85a93188477088411b83cb073605bc00c8465017609e48398400846f08841cd860f0c2e1784208860700e61df43dc87a3127e08dc52a8a5d149a27cc521866711d622dc825844728121c3c4e585391312312451b42378bc2185c3078221073601cc3dc87a3127e1df438a84110c0e007c0098019003a24d449d8933124a4fec1e1866711d622dc82584470ece0354490853912363124496422182de117c00980210d420884051891f081a531c53b422180421a843be861700321194493823701760aec49e85e1044208ea11ec71b1f1108ee49d892507161c041db867c846f249c010869b0d421df430786170c321784208860702de007c0098019003a24f449a8929127624cc110838b0e0223ac45b8855047624841dc8447127e10ac3d0892d27f608dc48d820b25f108ee13c812f06220f4c49f8cbd124908de20790ec804300840268a06805b01340168a6080f301e4928416f82de24e4118c46d003e37ba0b7c40d0026006449e804d12721a9c0b7422f881a113c494843f025908b637e891d0626104434f85d70eb224d453c805f14d9089e208827104e6248434289348443104420686d10db61b4c2e18a4a840714ec51c41fd876e0fa20edca1104be26b20d2c3d10741068e1c1902e80bb0c2402e419f8f720dca06ac78101a906461c883fa831b00fca554171865a3e5a0b2c475257505560428eca82a31b9c278413987a23fca026c735009904be1978aa6824f00448ea40ff8c4e167a039c93d009b01340d280fe80c711b400f806c809b01cc026806314ad01b619e82c680c701b4016804d14b60f4403180210da6285407f8313080a10441ce899d12a620041388273138e1a1452840ff80da018c203404d80da018c016846b081e0064232801d009a0e6c1a286cb06561cb420483cf0796262c05f818729ee1cfa026c06d00c6013409380ff080d049e0ed89290692018482989ad0726236a026c06d00c600b402689cd0666101a026c02d009a3c3403988fb134a049c4f18a5f0da601b40318a5304e204bc1ce813908120cfc12e89b882730e3c20783cf0796262c41e89f51ee628e413b8131276623da097c9a504e22564400831513721954a63412780da018c236846b02721bdc140404d80e601b4031802d14a63c340268a5f0652293c47d89a50da6049c13d89cd04e209844f186f9071a0e844ac840906262002093ca4f134a)) (q (ReplayFast.packedGroup 6 0x3c44bd8949074a04d4828410d870e0e244ca89490c2e4fda06ad40d01aa14cc29c897b03e62832040c081021a2854025806111c626b437786f3142209944e8410d810201cc5078a1d142a1ebc78687851f62285a031c063009501b6198806c80c70cc403140819432013404087a31429018e031804a817715ac75e4081943201343be8073009611ac009801908ca287438a810d132a05042ab8a0d022a284c09d8a170f76241c36983490dfe23ac82580bb022626fc4bd822920be02cc04080da822b050450c804d022a04ee3da8a14822b28745078a0d0a72286438a804d0efa285c3dd838f0cf60d444df88eb078e544a086ca19143a01340398a0f051628543da810d0282285c369804d0efa283429c813b121a23bc44d83510dfe4e8c097836905ee27444a4935310c60454505413b8e2a01343be804b0176044c3b189bf12f619a40b8407380e62852089c3c90a82502a03cc1db132901ce0398995021a05bc50b80790efa1ee43d687a113ee286450e838b0e2a04ec05d8113137d01e6039899502de285c0868f0d009a28640df807914220bdc4fb86d507161e1c50e8f85260e238c4bd89bf09c20eec13a8a0d026221220b7c7b3099d04ee026877d0da604ec4864113877a1c54026877d0096103ca0687650a6619a426c8171141a15044bd40798f5a012c1a3807880e7012c0398a1702260c4c0b7822d14321eb4786822f00f227da117c7870632287498389be845b01cc50b8a110daa103c026877d0f721e84a1389f7143a23ac18c8715209626fca06867b0a66284c26c858b141a134c3ea416f837e286402686d30efa1ee43d089f7143a0c6418d8715077a26fc4d6867b0caa284c11085eb13a2509413688eb1fc2412c3138764822701cc50b838f022606fc50c804d0da61df43dc87a113ee28741de870302de23da113c40d081e1bd41fb41bf8dde0542089c073142e284408981bf04a228620dfc38f009a1df43dc87a1284e27dc50e88f7077a05be43483e8822701cc50b8a110be21b541c7870511ee21a40898a19009a1df43dc87a113ee0ca41de83e8822701cc50b8a110f5a3c3408989f70f0e0ca447186f30745044e3d6804b069201e611f840680e71ecc103921107462842025c93900e605bc039804b0226294a039c25d00e5012e49c840d089a113c02f86190bc20a2449d892b00f2247436b804b044e0c64415404b809624e447186f3260e10342268619106a26ec4e28261131d01e61448079060a3c32089c113051201e4786830100961bbc13f41918ca618342dd41178bc228142f289ff0be2254203cc04b00e61eb449c407380e6249c00f8013003200749fd807900960a043c8823a80f301e478640ff9e1a1d1c8694079809601e43a380a38e9a434a03cc04b0026117c08b80a3014211ac00f840f0032119400e93fb1272195c366901712761df43cb80ff124601e49d187290a9e23ac2f3891b0aba3fd4495942b112503fe08b89390096117c00980a10146405c3cb893f00e6249c366893b0efa195c00f801d00324fec379947701fe1d6c48b892b0e2609e4a1141178096045c0c886e7045e3c343d389388323007c00e801300324fec03989270626012c208840d12761e44786819112461bcc47187c10d4a1a9c2dd893304621b54116419180e6249c49d838b0f22012c9d188f710d23dfc43e891b124a153c48c821107d905fe35d82ca822f24e411b8f0d037e09c402587a70f2e0a2408b819102fd04e609c93a30e061b5c4e9417f80e6012c235840f08ca01e42a782490aba04e47b9893b127e246c49582b1125901e600f8013003200749fd893b127e249403c892302fe4e8a0c8c3950095045e08b804b037e09c4039846d003e0644a3b82490a9e0b2a0c8c11700961044206819102490ac61c5852082a310442068150822f188402540ff822e03fa13cc3bd11d6412c03c8766846f01cc11b892704f224c2143cabf140508de02586e7045d06fe15881bf045f0a0449841bf9e1a06fc02589390f4e24ea0dfc2b100e6012c37e82871e1a08dc47187c1058206fc31089ae837f0ac41438f0d046e0b0448f8271037e05b415882871e1a08dc03986fd0096238c3e0822f08d6195c35d875b290a1c4c1798857124a0edc1d642f38716242c17989f5077a1d9c299853903e627aa179c865076e0faa117c04b11c601cc2358a09037e05b416089a90cae1aec3ad948513ca1c4c1e183ad10ae242ca04853303e608ba160cecb05a235c2143c6fd050d08de025827100e608dc09c9477124e1df41c5892b12464db436b88ed10820d6c07981c08563012c37382b1127624c478680730f22249a158c2710562012c37989228563012c0e086e7127603cc3be86d127460e14815429f90820d6a03dc411081e01ea144c073124d0a1e039804b11c62aea140c073124e012c3c4827f91c624fa13cc791127509ce208840f0de61b3a138c04b003e004c00c801d12324fec56292df125508be4fd8539141106e6009801d0756259a03dc1b90d9d01ce025807b00e506e6235801d0e521d1c0c28e6c80e7012c03986f111c624fc117804b1e1a1e140dc422f845e24c2135ca85147d09760258251881a103c1fa422f8096103420783f500e504e6087813880e701cc49541398de203fe206840f0a4a1332039c073009603fc09c822f1271) (ReplayFast.packedGroup 6 0x1d1c0c28a6e814700740df801304a2046c80e86f30f5a2aa40788f0d01ba028c08b8787136a097c52541179372097c52740dd822e012a03dc075003a02cc03981bf0026094408d901d08be029c379807912c6251c4d489f901f601ec78691e701b9045e30c88fe81e31044206819081bb2324206844d1ac61864a3e825f014501ee00e81bf0026094408d901d0de6103c3d48a0500f627ec26e837506c501ee4a3812912c61df44fc80fb260a07fc03d40b381e201d4379852308da007c186817e814726944d08787132501d6039840d089e01d4291804b046a01cc0df8013003a01dc5628589023e11a418681f280eb01cc0df840d002600740fe811900ea49cc4b3896112c625043728381034603f442287d1170a017c0a7815312b6152c4b4407580ea028c22f8013003a046408b80b31e1a1d1c48980a705b23b2a059c117081a01cc00e8013023249cc14280750e521c4c36180a303fa01e402580dd155202cc09a8121045605447138e17031e38cc3a494c682a3012c1a0815081bb103493980dc822f1034039801d0026046493981fd00f20374189840d00e60074009811924e60a1403a87290e2607f403c804b0f5a2aa478680b3026a0484115811707ca38a208bca05139e251c36b83850346210447687050bc2045c32986b2826b04d450289cf13ca251c36b8161283a068a09acb01026a1e1c4f1851d12b104d64ef89f10dca0d6ca0e81608243261c4bc8787131503761428a5b13ba280c4a98a270dca0834800877d119240e43ba861106c101d6039840d089e07f403c820302e23c344648073009601dc0b7801d002601cc0258075023207f403c820302e23c3409a85630ea60a142c640b3945a28a43c389f881470074025846b030208ac03c81fd030a1ca405980a30406037416e94c681bb01e4039804b0026007406e94c700ea195c08c88c91e1a25c43a780ec8147080c025845f00260d0416d926111923c344b880a3002600747f7812101d902ce235801d030a1ca40258181045611b422f801f0026029c10580b321a61bc4377874d02420b1c076832d04b502ce22f8013014e11ac00e8181009611b400f80b301b105461a381510249082e0fe80791e1a11ac00e81850e52080c09a80130096060411590d30de2048422f8013014e03b43a894c684071b9c86941fd809611b400f823f0f624e220f9c125082210344584079a98e01cc025840d00f201dc22741db970a01ca0dfc04b037710340d0c075089d01e603c846d0822007c20781a10b66196c50d41a18e4609cc092865706c101e6025846d003e01e43cb9307058e05e632b8ec280f301cc025840d08a201d447f94c700f21c8c13990d315b20a84092801d00262b3c08f874b0ea23c340bc825b050a390a0bcc04b012e11a40e08233050d05c618694c682df194c32b812482771b9c208840f0d9e1ca444b8406827325f44ad850f131104d64bb89730f0e258a097c26b14b5045608a8a450406262a08ac115130214e44bf41158a7a150451741138282155a087c40d081e3e92086c7a5009a2962078c04b046a504a06ad1b50d424962039c43700e5020635094c680f31bbc471407380e6283c04089f7142a043406a8a170f220e2c78680790f2e286407883ed10ce23bc1a840f1943227dc50b838b0f22007c0098019003a084410580f112f60d4447b886903fa279c3978c24816702cc163407993ee283c06a8a170f223c341c5801f0026006400e87bd00f20844105821301e225ec4a494770a9e274409c89e7202a21f203cca1d077a283c50b87911e1a0e2c0258411081a0fbc43388ef26da282c378830d1d960d041a386a70b7601e206ac9f70226035450e410d942a0204039810d021e044e3ce8ad90041043e0398081142a04344fb8a0f142e1e441c58f0d0f2e2864089811506a223ac47b885510d204ec0878c9b12f5043e0398a0f010227dc50a810d142e1e4478687971432044c08a838b06a223ac42a88ed118e1b4c48a801f0026006400e810f01e214343a087170e324ad4a49410f826a012c111810f025d04ee025801f0026006400e81ff0422082c078897b021e04d4097d399132a0c6c18c89ad137e0aec11e89e6822b285c50c86d313ee0e2c507879108d6117c00f80130032119400e8a0b0a4e14249b688eb11da23d47fa901f118e22cc08a81ff0422082c078897b1f1650bc1ee813508de279c07981790376058a08aca0b141e012c20785770a661364506942b1d72088c4bd4113942e27dc50787911e1a1e5c50c86d3009611ac22f801f0026103c00c801d1292084c09788f51166044c50585270a120dac2bb8eb901e214cc10e84d912f614ec5064113941e285c4fb87911e1a1e5c50c86d3129204bc47b886904260e2c0258411081e4bec1a983eb12f626fc1db908313ce05c47fd82bb0dea01e2086c9f7141e28743c48f0d01aa285c3de838b022a25240868213022504565078a1d08d6119408a8a0b206e155c50685391e0904561c583bd0f12007c0098019003a4db425988eb11ee03c443492ff041625ec2a7922b13cd044e3788a1d141e10342078141099628340798539034104364a48a17143a283c5059423028223ac5068ff50a7253b206ac7891e1a1e9c50c80d5121e21a448588c70e2a007c0098019003a3e2c505810d260207fc108820b0426))) (q (q (ReplayFast.packedGroup 6 0x3e749439469264a019c13a83c502620a543fa8853103623042e8858f109e4cbc27581d881f3004c024843f110a22248fc80f90fb6119c24086830e46019c14580fe821b0b7c0b240ff869a1e6c11240fd8fea13ac8a140fb88fa3dba07cc0491f3221dc05694db28d103b607681d881e300ac21f805f110e2214437887708324454a3440ed903603a644d84d681bb13cc8ce40d985ba32e206ac0290975034e16e9391094a11f42af866503120962064c0130c62121423c877b23c5011e02380290ba902fe009847726c242c427b84f52232454425e939080b7031402d40b3818e02da053c27d0c02164204bc0130489020669380951be501ee0478d1a80f31bd487e4077836e4b3427c807280eb12949da4073802603a401f818122da07ec15f813e80db42bc06c4063887e3eca030c47309061bb2026c5a12292449a00fc01f224d012e1498d50805b4f3c9438f9d039644e2009c01314a500762b292448027004c22f846d003a01d432e94c680434c5400fd2a70861004e2068073089a01d400980810041007605f801d0c1a01ca00ec07500e6004c01080bf0c221f0c2b1843500f50066443886f1f85004e039840d089a004c03080810099004e03a802d00e60064235845f081a004c00e8077003e14b426381bf0231007e22f846d00ea006403c86f50cba00b403b8061009a01b43dd83d10096007c031938700c6012c119840107360492031c063009501e603a8019005a01cc21a84a508d6117c206840f098a132c29681b70312239c6c2406d805a006403a804b08da11ac22f840d003e103c375839f034a1314296823300da1002030c01900e6018406e8079021e09dc03a8a7480f301d400c846b005a117c29693ff13c201cc03080dd13461034226860d14c501de235845f27fe14b413b402d80ea012c2068073089e113403b8079009608fc1a487b9033e1834396804d005a293455989b3134501e600c84df14ae01d400c8073009606fc206844f00ee10d42b18079014e025c4b8895301f22772053c075003201cc206844d0bc20434030802d0efa1b4c37f88ed118e1be413b8505014e02cc39e8713019102ce3218220814f06941c9802d0efa012c86987130e7a191c19e91f6812f01d4236845f081a004c207801d0232132c37a93150cba221ca5c8e5880f311b422f93ff044e1974025812500c70cf47ba406180ea296200cc04b0032018c030823f0165018603a806101a601d4235845f0a4e3c0a030c0ed00c601d4030804b0466117c235852700320f44078807908ae10041c9839b00ea11b422f866308d6149c04b8f0300ea228c06a8a2680f3012c009801d00f2029a078c06300320f4411c804a81db0064025846d003e01b482d4061817e006402587a300c2013403a846d08be01cc30c860d0cca025a06ac509095a29044eb93a3070a07e4a0c40d381a628ac4ba850b1485034e1fc890312cd02fe3ba807281671e9420340a78026007446e811e8147342472c409793462a944db4019a98e006403a802d00e610d43dc856308da117c32e807b8b3200dc102401980e6012c0dd846b0096006403a845f0a4e103400e80130466046c03d844e803301d4016846b08be149c05387bb081a00640408450803301d4235845f0a4e029c0518019034a012c01687bb0692037421a8465003a403c20090d306ea025c05980c1017e06040898370817f012c01687bb069211ac22f8527081e119440c855d09b603c2059c0ed01a6096a04bc04b081a070404b80d50249028e025802d0f760d242358013081e119400e811f02360e4c10f84010aba0de4051401980ea11ac22f8527014e02cc1c9804b005a1eec1a4846b08be149c207801908ca00742008379079e0f2ca58855d030e02fc26d81bd01e3045439f81391e79034e2cc80ed038225044b389610f9603f46af40b380ea11ac22f8527014e103401687bb106a1bea053c075005a1034009801d170a029c08f807b01661c1c22640b380ea00b45c287b5009601dc05380b3073e069420040b380ea012c236845f067a198c548812480f70f7c025846b003a033411982290302244c0dc826f21aa01ec4a040a7884e004c00e8f9e80f725dc0b3897480f308cc08d4075809601cc03c807500f605c47868abb1572409c30a8207200e05e4092407b80f6012c119806302e2101a051c4db022a3c1203dd4c7061a028c039807b01ba195c329807500f23c3455d94170249028e039807b01ba195c32986150f4e401c092407b80f601d403c80a3061a3c3409d8ab8814701d403c812f061a3c3203dc07300961034916807500e61034009840f003a01ec1be86f1037e028c265811904e61d1c90840a3809601ec03a837d03b6034c03986f100f203fc55d837d037e1bc4236840d0026103c232801d0efa04bc05186b30d5e181434984cb0d7e0462051c46d08be1044232911080f701cc025840d034201d403c817100e6012c235840d08ca00742278739158a0504063855705fe28844b5894d00f603ec0c087451b6d01ee39c891280eb05c403a80732a2201ec12881bf00f2012c009801d1e1a028c80d811b046a19649bb88c881473c3403a80732a2201ec12886f3037e01e4009801d0726232432c811b06c901ee039807900ea02cc03d80a3003a06fc00982510236407422f80a708d6232478682730e52) (ReplayFast.packedGroup 6 0x531c77b4225a1c601f4053860f206e2b4455a842b1585088e2d48018843f47247824201893e22147cc8f9d10ee51a413a843f264a22243ed8887114a4ac40e481cb009e47a42b88029268a488c14a8201247908668ae8db4840f45449c884c322cd05368ae8cd8828f33640008d54821b00ac90193ab24664e9207cc62d0ba103c69d5841900c6464c3eb403181e2086401880f924da366a07ccea901f2483c9368d8e81f31a8c04a926d086e4ca444280f90c62356402791e923f212046cc40f9a652221443b8f99110e21bc21b809524da006401b859d082e356407c8d9e8063086407880311b3603c410c8031021a46846c7410d81e21a8c10c80311d52104c21b9329089e081c65f40f98112013c8f48f9d279e14c48e384a70cda13a442740319d520b7c23e803100b646c42cc810d267e03e400c8cd71e3614d402791e91a8d043623e82df23621664754810d0032053469340319d5200c410f81471a71087e99f906f2666089c7028f51021e34e2018c2df1d521a8c1118225008216d42af80311f02197c0c484a5086a087a112c6a322ba0b7c1128d2684471a8c23e8ea9092e0062103c8890fb6012401591eb044503e623e82df2362166400c869925e21bbc39a805b0c62127c0a6802901f2221c2af85b1114a06240c885671c1d006621b80192651053623e869905be4bc439a805b0c6215c421f8049093e221c44488a50fb6488401480f91b6a1324103414785be08a42b8843f0092127c0149203110e22144448149029a051c4528f9910ee1f6c9928067051a08b42af81891bda4ebc8f4923c845b37e472692b709923a3a114c001072e3cd2113c001018a094c734422588fa15c421f8049093e221c44288891f3221dc3ed93250052480c033814d028e0a346f28089060e47a49d7820110a60abc45084e709ad0866078821924da365a111c887110a21bc43b84191a0a10c210cc0f11b2e3cfc10c91a11e2d0866754915d1c0234d421b804f23d208161019492832312040c8822080b711f416f80c500b647b2101c02b009210dc4438885111221bc43b87db275610649929363244216aca8a41fb8832166409b40f181e207ea037c4750372138c9078535034a4dd4037914a83ef07dc6c741fb80f63c1c9078ef483ef483c6cd418d8be637ca069c63701a504de23e863710e503c60788f031b0a3aa4994888710de19a421b8413031a113401b8419082e3b7c09b8203040a38120c6cea90d2a01ec98f847d2652221c43788a5110a15c499986310cd210dc01b8419082e16642528219031a013c8f491f9026e120476e41db8ba60dea078cf0701e23aa40ed8d852652221c437843703ee00dc20c8ee30b3a17cc0fd8dd883ef17cc994888710de10dc01b8419082e07dc3f98de683ef04dc70441db9b2e3b6c7a187f30be63802078cecb1d52104c22781db2652221c4378571266610dc11186a101e200dc20c81f719c503c644487db086e104c024802b23d603c2111c589080e443c64141dba92622243ed81da844312047de8170843f1cd4738421d8292480a109c4a9095e084692183f08417127c9568062831b1cd4103818d1b65081e1a1851509c613ac0b884810ace372a102c03901821912101c203265222243ed8fb51a41080e6a0925d278d07f606d91d4831b0634a2790fa83f710dc994888710de105c44288771f32022402791e9279e3e7429891c70cda411c25341f9914a063c27581f3239e145209bd329110a21dc7cc8437009e47a41838f9d0a6204dc8e341f799764ca444388a505ba00fc23e85990ae241ec0c481ab19e618dc27582a683e7022c94f41db9d963ed468e40b989ca21aa036c48300aa0a2c15682a5063a4924171806d017103b6313804f0112123400392f30ec2221c44282ed10fe3e6443b84e7250e10bc09880ec83830b8c2e3929a80af070c17185a48027004c02b41bf80261db20ddc0130e1506e60098fbe834b004c91441a380260f52085c0130215068600990b0833f004c90f419180261c920c2c01325d105fe00984fc82f3004c91a4171802611c20b7c627010e00bc16b92e7211e1f7c3f0912d266d059e1a985f882af19d41718e4a8193004c34a863108f23efc06481570d8a174c9a1859682c3004c4d540838556112c7f1808282a718dc8d5415191be4762003c0070919053e256946a828312f42db9390827f449c2d094e4827718dc21b949328da221c2cc800b2192199209cc2e925e504de9d282e520163db209ac6310d2e048a099c437006e51b200ec1d5003904be2528092824b004c9e084852502015401c91d3061e26ac0fb8375026e046446a40b78026015403e907521e604cc15c80b68243004c23d91d1090613cc15e90e8823f1ab42ee946082371a848e24119802618c423e8fbf0d2a12144d580c902ae174c10c91c5204a1a22089c113259903f607e848c822f149408ac455273d044e34e92bd08f606dc7ef903b20f212fc19385b70b5e17fc3458113223214bc39187990ea9044e2948dd522aa3b3488c40f78052221c442888910de1f6c20c841700ce095c07b40fd811200a421f8887110a3e6443b8f9d250e51a499293c705d619b41768131052a213ca1b80fc821f02244438885111221bc7cc88770fb63e74a3492850cda213207fc0890052012421f8887110a22247cc88770fb6)) (q (ReplayFast.packedGroup 6 0x189c6f3804108f63b0406091d1016e04842258f4708b63a620b1ce57047236da04dcf91097e43dc872809b01163732099cea90266189c09d8d271be6391c7608e8908b6048478c413b827643946f9413b9a4e04cea2581eb026601946db80011c6104ce6f980011d9d0196966903b059e019204ec627009e022416982e91f760d5c82c93cb0fda1fc4131859b0b4e095c82b887f1076002c325871d28e2126204dd2cd059e06dc313847b25b2158c247888720ae21fc271908481333c24033c01300ce026404d8133013a49b469392bd1a71027677a809d241e3c1a099cea900be10fc09982df259a058c09d92bd1d7e395c1da8e988277017c2278e471e3605243518b0e826710fc02f80a91536472c767409b813604cc9368d31257a3542099cf1f013a483c7a8409d8152472a04dc09b1ea24af478f409b80be02a48e58f1e8133004c03380990136021401b87f31a1a00e43f9804f011211ec16e92cd0ada38c409d80e11ce9026e7548013006e10dc02791e901361d3c23d8f4b096a4a7425281af082e3a748cc886c81373aa403885751eb1026603384371d52013c8f48ea90a0a0812038c437009e47a401b9245262a00840e48887110a21bc7cc8877082e10647ce91c70b3a09d47c3900b0ba1019e784847b1d5218dc16e92cd00ce1d3c30e86630cca1a942cc813300e2026421f92c1013501c62b58e0503463d1a033c06700e2026616e863708f6080c04e80991a71080e6f985f31a4d01c621f804905ba18dc7548071013a3c1a038cf211be615d4041915d1d9d019e754806700e2068c6f3409d88f602720e3c049087e018c9108e30830f443c76541759be6483c70240fb800234c207cc8711112524a053c47b09e6120c0b8409d808216d48cf855e8137012421f8063244238da038c0710aea15ac70885f31a9901c601b843705ba18dc23d9315110e223443788af0832166409b86650e6a01c4692809b1d9645743518cd681373c143ca8f0c80e30b7423d91d100e2121c28d81ba80cf0b749668505013a019c8ae809b22ba00dc21b93152406080c0a4947501f636ea04ec5050a66081204dc5750ad63842041d2c10b59019e28280670ad60812033d31511121f6c0318eca806300a4024843f2406008498a8149110e2214444820310de21dc3ed947527564c9403385ab2999004e01880131b0900669438f9d03860b8c107818680273aa403d8227002611dc00c8083013602740278477234e47240398f1481373aa407c8e8281073aa403d82271e12004c00c8477089645cc9cf8083013a12942cc804f08ee15c48d3848f05a647244438885288e3e640cc928703863c1427f819f25923912041c44b273e11dc8b985b70b5e03e40418e7501f2013c23b91a723923c141198e8680e7067c7824019802611dc7848ea9044e01ec00c80730136027692f8eca813711dc2b88313091e221c6f680c124de02f478286ad1e2a139449b887e80e711dc0394099a3a23812039cded1d06030405e91231e29006623b8ea90ae2112c8b980a7273e0064039847724be3762039c4a50b3211dc2b8848f05a6221c8d69447031206642af8df11b6647fc0cf80728033112c9cf84a508ee45cc2cc80190106376200cc571091e0b4c4438343288d004e78482271d52004c1118efa80273c24754822700f605d400981750ae23b2c067804f24be0b6422e846108c6123c8e488851e0a3e641188f9d086a0b8c9264013809e3aa42b891a7091e47244428f99250e3e740e182e300320b4c0e38f0509fe00e477f863d033e08bc04c809b013a0afc15a90a100260ebc88b8fca81372a5ca6c8a988133026c04c82c7003642820e3cea9009e0bec73d417580be05d411181c70102375a0e3c0951d9505d6a5e8175038e37942b8848f110a030410984e50a6615c499b8583125d084e02a80c121023bfa0e3cf0524de37920bad4bd038e05d473d41c7a97a0b4c2b8848f111e208c446883b110e202c45281c70332085c275919b03e64fb487385150c5218ac10942179d1a371c2418214838f52f41698571091e223c411888d1076221c40588a5110a071c0c794c509d607cc2b98625042e11746f282158072030402a90e921520b8c0e1831d0f26085210bcde51e0a030402a8483277605c40e185470aa21a448b441c780723a346e38e1b018249fc6c4805d222e24020bac571091e221c272888f10462214440880b031e53140e38175042e516211ec0cf1dc108ee92f8e388107033c04185d881f315c40b985191c3a22a49f64019a7c222147cc93cf1f3a21dc02791c9011215c421b8019006e0084a4591c70b3a09d47c384a7113a13a445e80f927a107a602785711e7210dc999924523d205cc73581c31ed64b2c75240a788964e7c23b91730072030402a90e300fa07a4053903724e2160c6c490748473112c8b98225273d08de6fd80951dad08a6a638f1c844f01ec75482291e7e013c7a0822708ee112c8b9939f0b3216bc2db925f046e08e411991c91dcd08e60e98eed292246b211bc47722e616dc2d78599009e0b4c8e490591e863c14110c63d090205fc1104233890206840bf849c84630aac02792f3091a22141719335069e1a9c2c4422f890210d4246888523f2536499a422d8d362b1a114c07b1e1e089c23b917308964e7c70082258072030402a8224844f) (ReplayFast.packedGroup 6 0x310c754906f23d205cc44388a50ae2013c4558f0503fa126c74341fd88fa069473d853501a5071e02788ab08fa00fc0e38255256606ac75491e902e6080467a8cfb1a0214d48a741c7815200fc90b81b103f906fe01f808d037d0686226853e825304a4a63410fa926043c07f40f1805615f407841299d560234076d4bf013101ee04685e1013203b4621847d1ba601ec78e808d0bc2026411480ed811a178404c812901da06c48ca4129825201ec21f81c6825302342f08099036200fc90b8129048a01ec076808d0bc202641248d3b0bc207fc33480ff292504a604685e1013206c401f9217041e091403d8d3b00f603b404685e1013207fc094807b1e3904a633485e1025206847a4420f841e092603d8f40848b01ec04685e10132091421b843f049245bc55e8d2e849310fc6694245811a178404c81b1048a092499694c6849301ec04685e1013206c401f80c3242e381a122c07b011a178404c824522de2af478e4245891a01ec44487db011a178404c81b1007e485c11fcde100c6336203dc23f011a178404c81b100f60334076824526be03340d8815b007e14fc621846308ba3e648fc82511f3a4fac3028fed05c60922122c15b048909467cc91f9250e1a6c0e185808493005c8868692847f52f411f4245886a14fa11fc08d0bc2026403d8c4308ba374c07690c51be508c6a5e8d0a844f52f4668421fa97a512c69441a181fe4b8a094d36108ee04a20bfd057232e46242884129890205fc09481a0840f512c6ec412989f6081a076c08d0bc202640948c43043e03b41134229988611f4a63422788fa08a2094c21f01da04a410794c71a5d087e0768129011a178404c81b11b26071e1078d3a81db071c0768203a97a3bfa0e3c08d0bc2026409480ed0362364c69e40ed811a178404c81b1007e084c094821f011a178404c81c701da10d421b8227040643340964227836208c41138d0a846302243138fbb0fda3e6482b8885091e09ec3258d19059e03340b44203886a06c4101822782b6033429f40ed843e190c04685e1013206c401f848d000e223441d80ed044e4fe406194c719ea027c739910522fe08be167917481db07fc0764227843e0856a5e8de4838f04a410f808d0bc202640f486270c8612344428227042a4fe4a6381c71a5252649048f22844f12344428f991f7652dc768421f811a178404c81b1159a364c8b7855f01a20b3c10f84351f02334c1b38d0c843f02342f080990362364c8b78acd01a212344428f99199e3eec7654129811a178404c81b1007e084c09442198ac6451a10ad4b71be904a62f0820f042a086410b843f011a026409493f9298e087c003944b1ce5087ea258ed0825310fc079808d013207fc0948007091a22147cc8887043e37640449287297a21fc0e18e7309c645c210fc43f091a22147cc8fbb1bcd04a621f848d110a21dc99288890fb6221c437821f1bb637d4015841708324d8c9e386e1271604a414d8660843f10fc24688851f3245dca5e8ed0843302342f08099159a0344a258eca842f512c7714215841e02342f08099036200fca258ee1042703448bd420f807e02342f081bf8c7e02620a4c049004e05240df84a2840710dc21f8cd083ef34bc7278e9110123cb20fac88f1046223441d8485042907a621b8f16838f531c74541bf8ff248ba086ccf503d6386a010c04f004234c4749843f093e4ac48f4888903863cbc3ed84ff09464b2472840218ae2013c21b93332652008492291e9110e22140e181c9039621bc7cc88771f3a471c13a810d1a0233b49658d4a82c707a470a4157805651d20a0ce7b22463bfa089c47d08ee3c9a075c485034103662418156813b3eec3f787db00c607dc65f40999b0a004e0098ea901320274018804f043d00c67548031013a036407581251bcd03ae0758d3903ea334a075cea9289600a40a080eb1c0637642b58113240605246db4141809210fc7a38203037d03ae242944b087e0504a1d88890fb603ac8ae81c68283457476e412588f6050206cc47b1be603640a08d2681b30364092816283eb121405f41bf80be128c22a90791cad050606080bc81d70504020847b036e12fc81d8613037e16bc8a8911901d5046678e8df302323c6a06cd44b1d9d01c631281b7259a12fc81d84b1059e1932018cea900620274a5e8437009e47a43348f4900e215d406c8f4c806352f40184125818a3f7a05bc48109e611ec0c2863b036e1e7c6ea40318cd21414754809d024a00c42a985050cd204940188437298e492c05b4031806215ac7a34125806e10dc23d820f024a084c0fa81af09f2380ca1d888710de105c25287310a5e161c3a78e06824b00dc21b81250a8907d601b8437042607d4701856b28ea166470386310d2a47142c38187080e1cfc5ef42138232531a107c6690a0a00c42b58e0302323d22102c0cf2261080e3ed94ca82c7512c0148205040602c40b142039bee080c6da40b181625132102ce2f1da6080e0a4856b2405058e01481631e0a15ac90181490431058e7178e7310123b4a099cdf71012371a092c47b02c20b7c02d926d235e0d5466a40b788f6058405b8ded0182049205bcce919ae351c0dc943b09f2221c67e880b2481027623d809b8c7a061204cc0130a0a3aa404c8f0b013602740aa409b9e1652f4099807b013611ec75481630136)))) (q (q (q (ReplayFast.packedGroup 6 0xdc034807100ee019405f804680cb00fc01d909d259a0b3c0db847b0af641940d980b70e6a02d476c404780ee00dc01f803b213a01c40348ed300ca011a05fc077006e00fc01d909d00e201a402481b703aa4dcc4418ecf0e663e6431384bf1dbe2214771848b291e02fa03bd4bd00e300ec0db847b007e49840348071007601dc12080371dae41e402f817880ef0234221809880e300fc01d8037048242747704069806e00ec7ef812921ca033c6ec813b00763f7c09480cf00ee01a47548037011a013c8f48013009e00ec23d91270e6622ac44381c51cf2415c7398e7700e2061209dd4bd00ed04a60348037007604a409d907902f3023404c85e108a904ee754803b1fbe023467a8d0b018a3344079c20f013101de01b824100763f7c11e825080d300dc01d803f22664274686403780764b3416781b7011a00dc07981ad038612344468885111220ec7cc87db250e01dc0348f91007e427c6f94077807603cc0d681c3041a12344428f99250e514425c84c11f2200dc23d803f04aa3aa412d90e500ee05e409d8dfc84b700fc01d803701e63e440d681c3091a22147cc928704b60956899909f19a1083601d80f31f2200dc1208f1c80d33aa402f83130132178414e82b300d20c841068455167503cea2580f2821318940c240f3891a22343e6883b110e209401d80370212095475492cd059e03cc046809904b643946f2903b0b3206c212dc08d0132178424688890fb600dc01d92830451095601f9133213e333a084c255021212344428f9910ee471c9438131009e4bcc17282e700764b3416780f3011a02640adc48d111a1f3441d8887104a056a084c03b006e095402792f305d212344428f99250e070c43b91c709a244cc12d8131111a1f3441d8887104a415c17282e7259a0b3c079825702b6042212dc1b304b344dc6984109a59a0b3c0db8d471a56352c05f84bf207644ec084425783aa33da12ac2411e1100de01b944900760234a5f8013226652f4128cd3b0483492c01d4213811a026401d810f042634640248ecb091a22243ed85ac842702340d08098835705f471d41a1a7f2030c23e803728da166416e8637024e440a087c10f1be6334ca758dd8821f07fc0878d1902822a6c767414181fe1232087c10f01f21fcc3bb8cdc81f30b7423e803701f210648e08599235e33b203dc0f1262900ee046807b007610dc21e8099267e374c78d403b810a00ea080d2af19a100ee0d0803b22de11dc0a0810100f600fc0d580c10426017405e85dd0d5a51847884213807617cc0d5c141038e040201dc141007638020d0c1a102833b2c109807b025200ec12081410356374c754906f111a1f3441d8887104a03cc1178f09046f16840d841ab88ee453c2cc81ab1d9507d69578ccc835706ac8b78ea903ea08be1698f0883eb449c44687cd1076221c41280f303630a4c00185f906421b641c2835b07ca19da0d5d12711121f6c11f81ab03623aa41058cce8357449c4439057111a1f3441d855f1fce0b3c06d864f03fe333c14e85f906420d4c18e414182d607f40a082371bae1684a604141a24e223441d8de5045e3aa41288189035615c48938f0905a607d40a0425180aa030401f917f089a3ea2117c0c1007e06c4882917f045e027a0fec0d503fa1144159825101863aa4149820b038109461498a8c848301ec094803b0426090412882538be6379a128c47d229e3aac7548eb1031206ac122906f11121f6c44388a50ae2489c6788249a7da129408a4245a0de2214440888d0f9a221c45285710b32190c149820b1ace17dc6928cf30b9214d427593ed1e0a145436e854309a607e2120c24103623aa483788890fb60634114424188fa09048de8de484834cb406a80c31d5241bc44487db0453489c68c40d59bae03546684213807604a403d808d013206c401f8eab042608a48b78dd31bbe512c66b42299bf23b549fc80c328963a3c0508d2d000e11748628f3484273ccc8b78e12841f071439941c7a55e34720dfc2fd22023e0c345403b80763c0a0d0c1291ded0406094807b011a026479284771ba64acc6a0944b1dd100ee0e381a1037e04a403d8101019e45e4080918f1d5205cc73d82d9007504060808f0903a6374c7548f091d9641bc44288770a62173c44687cd1076221c412804f060e072c0e480f302b716840ad813e839b073494d8ea48203013c45580f31e3a449c399911d25ca007c443888d038604c41e282e30b8e173c82b882510761f340808ea923d2074c2d0864f0c9218940ad8ed91d663b4a0adc2930642000c2fc838b050504060b581b102b60334121824102020c8a0e3c1c7009e04a48c78ea923d20c1c0b982010386083c10981ab19e5084e23b803f24c1083e69592cb19e9071e0e381b103563aa40b9820119e5071e03d82b3038e3b2a0fed2af1a15071e0d081bf025201ec07991270526447497292d1110e223444282e705ca20943e68f99250e04c40e08477229e157c2cc82cf000617e436c8385053e1f1a0e0c4511a5e05ac9a841a180f6023404c81c1036203346e9815b034107060468099036200fc109808d013206fc03d8edf0382123444288891f321f6c7dd91351aa107060ff8669038e1234334888501fe3e6443b8d471f3a070429841c783fe4b8c07f8d38837f04a403d81bf038e013c0df847d0252) (ReplayFast.packedGroup 6 0xf040f98721032603844428877111a20ec45282930752216442b889b10ca050c754857127da490425484af274a10b42e48860828701ac4128477007207fc1178f090642462c0bf941a8017449c443880b2336439c1e081f30e420e9c0e1862501c2022c4428877111a20ec45280330016050c754857127da490425484af0752216442f889b274a10b42e486c082870a4c117831d05c602cc6f241238b7e33cc893888701c200cc40590e7074e466c0e181f30c4a022c2df800b199e23a40d6400ba24e221c02792e500160b8ca2a40ed8076005c00e80ed006e475c01c81bd242d03b62df814319e6449c44380410c8616fc44687cd114a00cc149812301da3aa42b893ed094a12a425793910b32359c2fb85c903f103b60768cce8247013c0914143a24e22243ed80631a3100ee01d8eca824718dc16e880c817b084c76a403b811a026400e81230076024c7448dc502b23a0a049d44b19ed00ee091808d0132005c00e803b028602f4049931f02b23d3c0038f5082b3015406680410896438c03e82ad02b2441c8d940939c0a11dc0c99173089616bc2db939f094a024c7828f090466001c6f840bd88ee00cc09a80c3017a06ac0d8d4491a7506b678481ab800e512c6924135826a44946694143828637cc78e931f031f001c78f4143891a04bc443888910161f6c8cd90e700c6070c1d38d2f11d2001c698412fa896334201dc123011a026400e812f008200ec02080ed091a04d644487db00c6334a097c08d0132475c0468099042634b46fc82b308a20a4490c4123811a026400e81350286048c73d8e83091a221443b8f991b260624027813903fe112c9cf812f01f1048e0a884770082512c09141798c5220e2091c04f027233f46808cff05a618f42468887110a05fc7cc8d03250e1a6c091815b84ae33ea0a8d44b19e9050e046809923ae04d400b801d008e013c09c82dd0286059474e414399fa00cca1f4135802e4d6409a804f0272202c0f990e70e4204ec9af4135809e04e409a413b9f3221dc7ce853105ca163c2e888bb0c5d04d624692f3110e221417282e7101607cc43b90e70c5618a429885d108a622e2023c04f0272023404c81ff042605046964017803a00dc0468017008e3aa404c813b026a38bc0a18db0826b007401b81351c3636bc0a1c1bd238504d6754906f110e22942b893ed094a00dc00e808d013204d49c8859908ee41bc443888d0f9a20ec412803703620b3c8e88db6826b36d42f98134827741bc44487db006e04ec9138cdc827741bc44487db006e054409d820b19b504ee8378887114a15c401b93ed094a4e442cc813b20de22343e6883b110e209410581b105a633aa09dd06f110e22942b893ed094a4e440c78244808f005c00e8037028638c402380cd0bc200dc8eb813508ee05e433485cd0d5a2b4414982b7152504d6727903302b5011e09a8037008e17840fe8477006e449c44487db0342030c05e813b1cd64b846754135806e04d466e8db125c206aa09ac037026a449a0d0c063199105460318ce08287005c00e801b23ae00dc0a881a11c3638840a18dae83430334003815b08ee05e66d980bd1c89056e728931f1b69054601b8e4f1b7a399c0a1c4770471006e01b801b1c6104ee01b944b19c2336c6648477000e030c05e8cec826b22243ed806319c2332402080ed8186475200dc48d11121f6c01b801b0092338a00dc0370b5a338a00bc037002e3aa40b98e18802f005c765801b009e22ac2f09127223a4b9400f888505c609d417385c71f324a1c09880ed024f0b4c0ad40eda50e033401c803701da475c94d8e6a81db47543208e22803700dc076801b008f4abc66e401ba24e22243ed804f003e171c97982e3110e1ccc32188ab0bc2006c0ea81f3008e1894759944b19d903b601b80ed25a23372076c04f1156178401b9127223a4b9400f8887110a222426882e30b8e3e643ed92870386006c0f991d90c4a011c0768eb31cd503b616e8623059200440939217046a4fa2023d2d119cd006e89a8cda802f013c01b80ed008e04d4246888510ee471c26885310b8e3e647ce82e3250e070c44380470c86033401c80370276006c712863d002d006e01c80cd0c8607cc3128e45002f3acc24086931f061dc416688130036005c0af814329e904ee9438f05006e075470c40ed83fe03b209ac00725e60ba470b4129806e38c2076c0ed01fa0502076c03719c5007604680ed297a007207cd2871f3a14c48e383c504ea04c40ec92d71035033e044804901ee524a05fc02b03f5023e8ae8dbc803b023c00e40b7806e084c71b401d806e007405b8d3524da3d0205bc413098e034405b926d1e1102de209844f155612b467140b5809e0542034ce6124da339201fccfb24da3a8a00ececb003a033401c803f0eee011e01b91d71cb100fe8ea8f40803b007401f806919a50076023806919a63c1400e8d3480ef04d47724071a97e3882034c1a1298d011e2098cff19f252fc1098cfc807f1fcc01f8d451a8652fc31884811a821a548fc87d2807f1ddc01b87f319d652fc07c8ce8807703348ea4037811a00ec01b8435086e10fc21e801320f244cc6934037807606dc23d803f24c200ec0238f91006e3b3ca5e803704823b82023c069008e019604692af0131011e01b803b007e427484f8dd9006e00fc01d909d1cea)) (q (ReplayFast.packedGroup 6 0x2214057945d01f601c469840fb82c232e46a640f781820b7c936801d001a001c01b80f7072e03ec66492e1244e36fc3ed8cb9111251746e040fb85be49b42f0847b006e38743f78f990fb62214a2e80fb0d4a1d3c22a86630c6a4e7a07dd22719dd03de060926d003a0034003803701ee03ec8ae810d99924b846df40fb85be49b423d805b02c246c46da8cc91b7216640ab40f7803a030493682df001a00dc70e87ef1f3221ec44280af0a62171c07b912519d903de34c81be8183002c76540a7801604a2038c7e91c39007600681ff01810036754800b000e3b2c95f8f088017001c006801d01ee3aa40f58071018233cc0058dc520660494743400b801a3aa4038800700160304027903123d23c141818e8680e3007400680f70016001c246888720ae202c7549241110a3e6470e80c1014e01c478282d31f1e40cc3128cc71be1029e75481eb199e3c141698f8f0c4a029a07bc01d001a3aa406080f5891a22343e6883b110e209416982368183023404c407182423c12005d44b001a0234009801d0c863aa4003808100164a3473d848d111a1f3441d8887104a202c82b850501c2062c16985a105263e3c09f80030bf20c8422c862b0dbe1e341f0835f02ed002e006808d0026178400e848d110a3e6444687cd1076221c4128ea9000e11ec01b80711c3a03b400591d08103178418982b3298e0a4c0e0401d9e12020400e805f001a023400985e1252a0c4c159829d006e030406d817d0b7e4b8472240c1915a3f62040c01d001a0234009804d00be0c4c0468013053a1784159845108863aa401b80811dfe499c71e408198463aa41898697030e101c60c401d803a3a6c006808d002633cc04085f31b9102060068ea9000e013c81891e91d2e058474e407180e2386a02ec4551041007600e8041001a3aa41898007011a004c2f0820f010203d44078e0701ee0304092805d0d5a04842ee94611ed503de6a49295014e164c8c6811481eb023400985e1008200dc6758dbd0182049402e811f1cd502060068ea9000e00dc040880f1bce068c78240819b6e17cc66f401d801a001c040801d1d52023400980f5101e01342f981a3297e34aa07ac08d0076004a079d4bf1bf500eea5f8de4803b02040068037011a004c01d803901da03048ea801c81db52fc6da4081801a3aa400bc08d01e50036a258007001a3b1400b848d110a21dc7cc91330102332c0278139250e471c68081c309a244dc0ad408188f644cc0da8ec50abe0b3c0208037199e022c246888510ee3e64446883b110e2094035804f25e604e49438531238e476417282e70386073c268808101c2030c09f871f1e09030e01987c5049e1744460885306b20a3c00183210b320e2421484a502090206676913719cd003600b80072266003432194c702a10036a25808b002e12344428643000e44cc0408227213e42cc06194c7001a34ac84084ed266e34c2040c48d110a21dc7cc804f02724a1c8e391d903861344a5e82591a5501ee07b807a809b52fc78e403fa97e334201dd4bf19c1005e00380171e123b1489983132395005e784800728b6001c0da9133242e008c01d80172892334200bc0072926418c00b403b800e0b740da9217002218dc3954017a42e004401182dd0c6e005a00ed4c71c9d005e85380f480170b3c11b40079e0600dc046800b0076001c00e8ea90132176401f808101da41bc44288771f32221c4128313006e013400b8ccb015e14c468085cf232200b4126829706b200cc2d0826881db388c00b8cfe810300dc0058007003a3aa48378887114a023404c85e10ae21764124403f818a155200ec00722fa002a003c03b0016007401b80071d5205ec01f810d037a517a01fd06f110e202c4528571006e13ac0b981f327da145438b86dd22ba36d46fd919b21ce12a43148210800f007473d800b00760074003805f010200fc01982d9009e03ea003c03f0326038427580d1000e1784228816b1562048c02492e1004e0b640768efe824716846974007807e001c024802705b203ee275803f01c2064c076818f1e39001e01f819301c213ac6978d2d0066001c6988f7719a2013c16c80ed85fa18f43e4403f806e391a01dc00b003a00dc046926d05be00ec73d91bf072e3aa404c906f110a21dc01f8017009900fe8df8ea905be0e5c321926d08fa332c02791e9015e00fc68085352361013666d82011b5d00ee00582df24da11f401b808d011613ac01d91bf072e3f642af8ea9013206242b8906f02e6221c442880b055e21dc34c8335009a439c1d38266809b1104664403b89d6022c00582df24da11f400e8037009a00ec754817b0ae241bc0b9888711120abc3ed8699244e03ec668403b8bc20b7c23e80d103c6004431b90a700764692026c00b05be11f4046809901a2078c0088152807746d4332400b80163b2a00bc0270ae20872005c03b002e007407681230016449c446883b110e415c14981431d5215c40cc81671e1240cc16985a1027e1cec7c7804d288e0c8418e87370c52173c25483b905ea20cc4284167833215c4893888510ee221c2f080a9009e40c4183911d25ca14c48f482e30b8e17240e682d30b4204fc39d94470e6e12a42554143a24e0a4c44687cd107607fc1178f0906420c742d08167027d002e0a1800a835715c47544143a24e221c405919b21ce) (ReplayFast.packedGroup 6 0x221c412806b0e6607240e5911d25e6221445591e9006e004c1898223001238f2009c04f003e171c97982e3115647a41118f051dfe003632185e12535002e0468003013211dc02788ab1d5247a400380731e15000e0018007009e069c06882d925da027c23180110ffd000e765800b001a013c45580170406005c006804f0016007c2e392f305c61ccc0e19127110a17843218007034e000c10f8eb7019a117423191f90d261acc3d187a1048d000e027801f0b9e4474893888d1076221c41292f30e660f1409881ff05a60a4c2d0832100060b1400940178016003400381a703fe157c1678017000e23340e34017808211dc027801f0b9e4474893888d1076221c41292f30e660f14098817f05261684190800300270e042e283ea801b004c00680171db607fc07e8216802f004c0068edb0cd2001c0ff80ff25ba4b8c772915b1db900561d880188027512c006cecb000e013c09c800d002623346924013801a002c0278139040500360068007119a346a006c00b297a003401c8d18801b002ca5e863d000e12344428f99250e070c43b85310b8e013c97982e3034e346477d8eb7019a11742308169219e1a3434981dd00320afc00a93eb07ae057c88b89088017004c96880130016013c0038037002e00ac75b88cd001900ae4558d16802f001c81880171aaa2334a5f8f38802f069c7c994bf243a34c2009c00b000e069c009802b002e4874770401783fe001c0b68017009e04e47b1806301fe1f5c971802d9f3221dc07c402b802600dc01680351dae38e40158eea806b00d47688037019e38ca01ac05f017a02dc015c02b029d00b6a2580138016001c0d3801300822334016804f243a04e46aa4013800e00dc01a80131d6e00367c9845d08c2003201ac00b009e001c01b8035027235547358f631e723adc8e0845d08c24a4c3288f6a806b013c0548007006e3e4c09c8d45021e3542005c00b1e12005e00381a72439002e005804d000e069c90b80110c460b8c972400b800e069c0058041002d002e0058007034e00d402394eb1e39011e90b80110c460b8c7ce87ef0fb644d201ac00b0cd207fc01a81411dd500d60058669000e11f40d280351dce3b447748695252602fa01ac05f03fe02a401b810f01fe4b8c7774033809e022403d402da42e3452005c007001601040d38017a42e3c22005c00b08fa3c7401b80a303a1003671c8eeb1dae470494986511de1002e00381a701523adc0058013001a00d478480170d2a51ac2568d40802f485c09b80110b32047431140139a26343c1098d14801b34bc0238d28801700dc6728ceb021e33a2003c02d00a60034005800708f6004c00b805b00c9005e003800b001a014c016801308f6497c8ae8cca8027190c23d808d1b86531c7398ec51d52004c00b91270b4233c444391d1024a415c167924f1cf100b602880c1009e014c006800b000e00dc046802d00663aa400991e9224e22ac3998887110a4bcc88e801f1c4a0f140e4806b104a173c0044033a2663fa4a5b8cf4805b03040278053001a002c003847b006e023433492eb1d52004c8f491270e66221c44292f3223a007c1e281c900d620942e7805d00133e6401985a105e200b4418814b06b20a5c44d826900123e1c082405da4be336a029c05d0182014c0068007006e023c04a92bf05be01c4754808b25c20e5c6e84095a2ba373a038c5e100e1023e060800708f6023402d809881170124045844324ce3a4a045c8ab1c4901760458ea900a6003401b808d0026017404792671d0d023e9708e2480bb022c04680130bc23aa4029805f001a001c01b808f1c4600cc14c844327623a4402e8ea2811f022c04680130bc201c4060408b81824504003405b836a2fe2029c00d0016001c02980c10116016c93680951b9d016e67f8ccb00b60004680408b8182022c19d80068117001c005800d00a6023400985e1009e03047548cff00e23404a5f90c719ea21ec94a85b90b62222488c945d012e340a038c2df0d3246442ca81be80a744cc0da8cf1242a33fa006c00d00a301c400bc1ff00c90036042800b00e20034053880f002e07fc0458007011a004c8938887111a221482b88d910ee023c05780cb0c4e22ac43f86730b9a4804029805109de19c41e382ef01d220c2065cde302423bca057cd170c4e074c7c7408f88f618f40c28d11263e377200bc07103fe005a038c00708f63aa40da8bf901810076a5e8ece801b001c23d80c124be023c03880c1003a00340ff8007015e032c0a3926722ba3852065c007001a0074038808f015e03042f08037029a0124251814908861f5c3ed84a510ee2224992945d09a2045479d80dd03ed02be0c580e11c3a48c405a87ef1f32352443d8885015e471ca2e8d5509a203746ab408f80e2030400e800d0016001c23d8037011e08ec675408f806e023c70e80cb0fdd01c6060801d001a001c93682df01ee01c41cb80fb022e333c9338df0822f001c00e80c100e20b7c2af926d0bc211ec08b868681f7062c07082df24da387491880b50fde3e6443d8885015e517407d8d3c80e303dc06082df24da0074006800700e2047c8ae926d05be01c409484430267499c6fe4129a4da0b7c0388cd2823f0b7c936800708f6016c0b091b10b32047c2218132823f3344a598cd480e3062c0708e1d246202d43f78f9910f6))) (q (q (ReplayFast.packedGroup 6 0x4c07580da8027001c9fc813500133b2c0018007035e002485e801b0026000c00381af001202a427c801f0bc240c4159845100462a3461180db1d761ac2011c5e1053a012a00fc003000e190c054808d00ce00760d784f905ba06ec83e8e85090d004e0018007035e002485e801b0012001c001804f015206bc23d82dd0026036c052401b8012001c00181af2439005e2f0929508aa19541498632802706bc27c8ebb226611ec3188171034a0b7490b936f20fa008c008875d2882070c1158681015614a492d87ed0fde3e64252859910de1f6c442841b002654242d68d2a802716b4699400980123b840018013001244cc0468099000e3aa4027903123d23d5423d819f1e91002600180132266023404c8007035e00e422482cf1d52013c23d80370e66449c45592e523d20f140e48887110a447400f905700d620942e780090036000c00380132266023404c8ea9009e47a4455847b002e4a340398f1e8037000c0099133011a0264027801f0b9e449c443882500d6415c88e88851d521ccc0e492e5078a47a44558007035e00e422482cf08f600dc00d8009801238ec71a81091f1d006e0018013000e06bc27c9133011a026439981c3224e223441d81831d52013c8f4803908920b3c054847b058601cc9898487052604fc1908735253a443a00bc0032266023404c804f003e173c754873303924b941e2812680273c2400985e10566013c0548003000e06bc27c8733224e070c443801f0302415c2e3800f089249f416780db255e52fc00b845102d6048c4888230802f17840d784f908f64a542cc84550c9e4e7c39a852d0afe1c243598a8e8027004c01b801d004e3b840468099000e000c23d802b1a5e1fcc6aa801700363522015c02b006a1fcc019403595363ce2015c66900663c72013ce4f19d638e40318a9b01e23f5200ec013003a004c246944b110e21bc7e28d26803734ec031802705221f5c3ed936910ee2224948401380363b2c0018007035e157c1678041009e022427c847b0272004a00bce85030a15ec0f0813d20d9004e979848d05ce0b94443888d110a01ac412883b1f3221dc0558531238e070c098818101be030a001c017002607a40014013811a000c21e8099087e005c0098d35019a010401591d51ebd00ae001843f002e004c69a920f1e81004e0468003087a02648be8003002e10f479f8037000610d421e808d0132005c7c08013019a394c7ec82cf1b260624466939f0dea166423b85af02b2380474a8edb20b203847a180b504663cf200bc085000610dc00b8ef48033013c21b843f0fda21e444380ab015a123c0e182e30ade16943b58d32802f006400b808d000610f404c8013019a3f64015808d000610f404c84351f0216d40ac8e068033005c0098643000610d49cf8f81006e1ae47c0939f044a379a00bc017011a000c21e8099002603347ec801900570b747a74019800610d400b8f810b6a3c2200bcecb0006023421e80990026190c00b8435273e3e0401b86b9019a3f641678f810b32416423b939f0dea00647b38f050b5e08847854019919a39f200bc0371c7d004e001800b887e346a001cf030006002c0098019002e3aa4837888710de47348ae8de4802f004c0058003002e001a00cc0130016000c003808d0132005e0d3945f000e069c90a80d127f200dc00b8dfb19b236f48e0887510e21f744449363262a4b8c0a285630ade006200bd4bd002d0066121824b03c20ffc7084017800e4fe46f240138016000c0038017003200ac754906f0026221c43791cd031a3c72009c0131d9500ae9fc803a8033001c00c93f91d5241bc010c887111221bc3ed91cd04510066a5f80d4802f002c0018007011a02649fc80171f26381c003808d01324fe410a4017800e023404c93f90016000c01b80170032084c6ef8dbb1bf2335c8e0915700c500666fd823f24ea36f200bc00d297a375a006d4bd025d002e042800d0006002c1298f08801700340058003000e00dc00c8ea920de221c4468889114a1f343ed9227199e3c2476580410ae211dc1498cdf0332005c6928d670b32034a00bc1a5037204ac2808503002e144a00cc00d0016000c003803727f2069c2af82dd1bc233642df8dbc802f49a48c3400d8016000c003800d1d520554009c5a10ae2449c44687cd1076221c82b80f505a60a4c8cb8199027e3e3c19085f9288e1cec39b862907c612a4a648702801b449c44487db006e4fe40d388cd1fce03440fa81a10b7e333a005c003011a026400388cd27f2333c00381a71fce03449fc8206800700dc04680031d520264006800b0026008400c802b24da005c01a9267297e34a201acf2908863512015d4bf1da240c47944019811a000c04c800d00163aa40098018804352fc7934019809e001ca5f81131e4e06948f48f228027013c054800702da22ac0098019004249b40b14019802641bc443886f009e47a40038201239a3c7423e81a524da34aa009d06f110e21bc02788ab0026473477f4013a0de221443b85310b8e3e647ce82e3110e21bc02791e9000e473400c847d002500662f0929b1e59005e73192e100d1004e0d28f04801b023400180991d52013c01b91270e6647a44558887110a4bcc88e801f03960724035882505c6171c2e7800b002652f47948f231c92003418980088027013c00f85cf224e) (ReplayFast.packedGroup 6 0x34d43fe8d3f0d361ff469f93b7295e34da00bc1e7255100460018df3002a000c0008011002e484c3f088870fce233c168802f007a11cc0ba8e051c0e112c8b98579084616642db85af0ac612dc327911922a218e439a852d0312331c7019439291a15a47548e0b0d361da43df82e108162a6200bc1ed19a5004601781ed24260b443f387e50fc2233c41d88a7110e005c6698e050896483c7008e031c0e1ff424085791c1651942b1869b0ed63aa48ad863d1b92432c0ca84eb0e6a004428b4017a76e380200ac003000235ec04c8015240a001a00ac0011ab1003603191a32649002e0f68d2e80073c1c001800d00123bd4239920f007a112c87b91730846002c25b801508e6026c7a440159dc2396490982d122a223943ef801b1d35002e2258473007a108c25b917321ee002c00a809b1db9005616a847322e616bc2cc844b007a108c87b920f009e0004909802f0fce1f7c2bc88cf1f323e542b186490c9e02b494384590c4a1cd417181c3002a13cc24080170ab21dbc03c4015896e16bc2db8e5522a2446418f801503123a5c86190de8017002c718915125ce0b5c47287df003639d2005c599009e19a416a9213005e1f9c3ef85791076209c7cc80ad250e0b9417385db0015006e7cc8014801b000c00d800d003e3b3c0178021003a3432010c2cf02ca3b8200ec01d2135007e001802f25ce0b5c686801d8fbe3e6494381c310ee10fc244932520c23aa4268853b226e3b72006c01b000202a406b8003001a00740f68d26803b11cc0f692130fbe3e6469d86310d2a22443a4875126c2088469b92870386013c91d91d91d5233dc36780ef225500360068d27001a0b540278669242600bc75a87df0af210d47cc9079015a4a1c31e8ce305ca0b9c6638d370ad2002c69f837f06b21a6c1ae8a9c803700046bd80078002512c65f40039e06006c76f801b0012000c00e8ecf241e3b8402792e70fbe1f847cc8877110e02b494382e303863b7400f84810d361dac470868b000e171c8b58560803f1ff4772401d803600240018ecf0aca483c17c8ee080370024001801b003a3c6c02792130fbe3e6405682e3003e00847a78f471ea618c41044021a4261f7c00f802f0c8615e4a7e8563086a16f47a38f530ed6005a00ec01b0012000c027801d0042484c00f87df1f3202b41718f1d1e323c8431e8695158d0086909802f003e1f7c2bc8f210ac63c643b5863d002d0076907801d00420b8c7d54021803e3d243868f56803f0b44017856f1e25007600e82e31f3a20443f6401d85aa112c0098f0d0d3618f45638f04802b140c00a401b801215943ab40199b3600046c7920f1b39005e0278f9910ee02b402b92868023004432740138ade123c44382c50a2200462cc8074801300046c2400788c213ec8a891728007001c68680071a6a000c00380090026347c02793b7091e15bc0088d531a8e353c90986970ed612043ef8d23253100462b184351a7618c40088d2b1a0e0062008c6950c6211d42da889108421094378801103b6064469b40139a3e1232004c009000f001c765800d804a10fc9e291252542221418a933c800f10fc0018669000202640ff80071b0235f407f848b25c615bc03b8d7e800f000c0008d970cd202640ff843f009e44d4014829101fe1f643eb936925c63e6443b802d015a4aa499281cf03e60b942c7813b0ba21af4a7088be8007000c0068189225e001a001c0010152035c001800d800232fc686804f25ce00bc3ef85791f3202b41718d391a6a18f43db85651a7e08b469b400b90ee013c29b853b03ae46140bc84328013000465f4003887e000c0ff809905ae3f4a001c43f1d52001c01282d700064b9a003c001289635ea001d0610fc20862000c08d002e003404c94bf002e004c006800b0012000c23d801d000e031400080a505be3ce2003c01d006e000c004800b002e0034754808d013210f423d8205000e006c66881330219007601b80030012002c00b800d1d52023404c843d08f60814003801b0162040200dc4f908f6081400d801d0fde4a1c0e18181001e498200ec7db10f64f647288e2d1a61006e23d926524c1005e001808d036a06bc04c843d000d004ea5e808d001a0264321800b0bc205ac009843d000e0024001847b040a04040588001255e34c2009d127110a21dc001843d000e13e4004847b040a002c2f084510e6614c40e185c70302003c22480a106820ce4371400d801244fc001400b800600240208fe9011a11ec04c843d24c6001a004c009087a000c046800b22660262005c00b00133b2c0018007035e003401c92170006001c00691331d82005c004808d003e0262006c0170026000c00381af09f211ec046800d003a02642f082b300361ac43a7852d0ac60084248401b8bc2114400d401d80064fe400e400d802e004c003808d001a4fe404c85e101020acc228908c802f000c0138ec5000e3b040d7855f011a026400b8013011a000c0138ec5013217840038ec10045009e0048de680471ab4159845500370a4c61140138012000c003801b0025007e079803701da4a346f2401380260024001800709f211ec00f93f9037200c49578080803f004c004800d003e00fc2218df2803f190c001811929d6334a006c009001a381a009c0090026000c003801b9d82379a009c003000e06bc7f384f908f6)) (q (ReplayFast.packedGroup 5 0x2c66981b10c6e068c2da8d37023615a469f400b88e6189c99b924f0c96138c2cc873526e214b466980611a6e5234a4c8ea9035233da003d2130fc2221c16887df1f323eec003920f00163d049079465276e3aa470392091e91002e01e82d1005e4a8421a92130fc2221c24787df1f323eec3f387e30ff620ec4678087000205bc99b924f0c96138c38c85990b36169c8b993b508ba12947008055001a3aa4088948d00da0364005909103e207bc729815d0215003602a80c70025002e168802f010e065c071810702060114843400785a200bc950843524261f7c7cc8fbb0fc2221c3f288a703da001c69a8cd303621ff49db863708ea16d469f8d37084a108435084830086129444891ef19c61cd4271819c800f07b40b78d348007000c78540058002363c00280990006000400880070032001c000800f000232fc21f80490106003454d84d11ab241fc6ce8d990b6a18dc2b4811b1b41001e239800105a6001c01e8d9b089645cc2cc905900163562002c001000a363a009ccc100b1001600080051b35003ea258cc4800b003c00240118002367a007d44b0132000465f803d0896002e06380590616079405940058002366c0018005000600046cf8d59013a3672002c001000e365c22582d30002004c6cf8d590c4e3eec04480050fda3e6413d935c8007005400580031d9e3b7c00780c91dc20aa400e8d0c801f00bc76d800f1a1a4814754949103364e12007c02f087e4b1c75482a91dc20594167809120c21f7c2b2856f10ee3b7400b8ee48007002c0018dd880170054008800f005e07b490982d10fc2221c00f800b090a3c6c0648f1d29fa15e421a801b1e324824754857527e23c8200dd48d00363aa2005cd2d025a0324a7e800a803f004400a800f03da349c90987e1110e3c6c78b87fd1e421a6c00f94af1e31007e00a8011001e484c3f088871e361ff4790869b00aa1f7c44085650171006e0ef90a5219a3a240e18fdb1c8d003e00d800f08e60b44017801d003e06e427b84f524d223e421a92a0803f00f47a794fd0af210d42de9089198e02ec7a3401d807a112c00e400f88e60b440f6802f090a34e40648d3b29fa15e421a856320f2338c00e800f003e34dc279818521c21894073401fa4261f8444382d1291a3aa4a74809309da36344788fda803b11cc2428423084a12f42d7861e8037484c3f0888703da000400d803d24261f8444387e5114e007479f801f1e9e00847a39209035601ba010c03d25c610d484487eb1d023aa200fc2d1005e53f4a32843521123aa200ec2d1240a483c754801d28ca3d0200ec2d1005e15e4a32908b0aea4fc47a2401b9a72) (q (ReplayFast.packedGroup 3 0x221c3ef8f990fce233c16881ed005e000c9508fbb091e10d42b18001000e11cc83c8d39007a23e42118e050b321bd425b806100aa493c7a38f4f017616c493480c722321d2418f8fa900fa086c059400785a200bc950843524261f7c7cc8fbb0fc2221c0f68d39000e002c7548f3f1c0a4edc9048f4680175234a328f5b1c1a3d7c24184750c6e3992003c16f1e7d0006168802f254210d490987e1110e1f7c7cc8fbb0fce233c000800708e6002c01e920f11f2108c2cc924f1c0e018402a8f49291a3aa4063807f05c2183c54c400b800e484c3f08887091e158c168802f254210d43ef8f991f761f9c46781ed010e) (ReplayFast.packedGroup 0 0x2404282a3010a3b2c00480e51d963bd400292130fc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30630 : (runProg 6 (evenMask 217) (s30630,get4 s30630 0) p30630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h30 h38 h44 h56 h82 h85 h94 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6505 u30 30) u44 44) u94 94) u108 108)
  have u89 := (R (R (R (R Z6506 u30 30) u44 44) u94 94) u108 108)
  have u59 := (R (R (R (R Z6507 u30 30) u44 44) u94 94) u108 108)
  have u123 := (R (R (R (R Z6508 u30 30) u44 44) u94 94) u108 108)
  have u35 := (R (R (R (R (R Z7698 u30 30) u44 44) u94 94) u99 99) u108 108)
  have u40 := (R (R (R (R (R Z7705 u30 30) u44 44) u94 94) u104 104) u108 108)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u39 := (R u40 (R u37 (R u35 Z1959 35) 37) 40)
  have good : Claims4 f s30630 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3433,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z778,Z4536,Z778,Z778⟩,⟨(R Z1653 u94 94),Z5333,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2677,(R (R Z7152 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨Z191,Z3666,Z191,Z191⟩,⟨(R u91 Z977 91),(R Z4776 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1998 101),Z5705,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2842,(R (R Z7348 u30 30) u94 94),Z2842,Z2842⟩⟩,⟨⟨Z480,Z3875,Z480,Z480⟩,⟨Z1181,Z4988,Z1181,Z1181⟩,⟨(R u101 Z2320 101),Z6777,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3074 u59 59),(R (R Z7696 u30 30) u94 94),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨(R Z666 u69 69),Z4228,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1395 27),Z5151,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6979,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3267⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3472,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z807,Z4596,Z807,Z807⟩,⟨Z1759,Z5377,Z1759,Z1759⟩,⟨Z2697,Z7184,Z2697,Z2697⟩⟩,⟨⟨(R Z295 u69 69),Z3724,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1021,(R Z4842 u8 8),Z1021,Z1021⟩,⟨(R u121 Z2106 121),Z5786,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2896,Z7384,Z2896,Z2896⟩⟩,⟨⟨Z510,(R Z3996 u8 8),Z510,Z510⟩,⟨(R (R Z1227 u8 8) u56 56),Z5049,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2369,(R (R Z6835 u30 30) u94 94),Z2369,Z2369⟩,⟨(R u57 Z3123 57),(R (R Z7753 u44 44) u108 108),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z695 u30 30),Z4304,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u91 Z1428 91),Z5178,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u18 Z2554 18),(R (R Z7021 u44 44) u108 108),(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z824,Z4664,Z824,Z824⟩,⟨(R u35 Z1828 35),Z5467,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7242 u30 30) u94 94),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z380,Z3792,Z380,Z380⟩,⟨(R u85 Z1075 85),(R Z4876 u8 8),(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨Z2162,Z6725,Z2162,Z2162⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7472 u44 44) u108 108),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u91 Z557 91),Z4052,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1243,Z5083,Z1243,Z1243⟩,⟨Z2401,Z6870,Z2401,Z2401⟩,⟨(R Z3181 u30 30),(R (R Z7820 u44 44) u108 108),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R Z723 u94 94),Z4388,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u27 Z1565 27),Z5202,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2591 u82 82),Z7052,(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3315⟩⟩,⟨⟨⟨Z155,Z3613,Z155,Z155⟩,⟨(R u18 Z898 18),Z4732,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u101 Z1891 101),Z5592,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2802,Z7280,Z2802,Z2802⟩⟩,⟨⟨(R u1 Z411 1),Z3837,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1147 u82 82) u94 94),Z4925,(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨(R (R Z2222 u99 99) u123 123),Z6754,(R (R Z2222 u99 99) u123 123),(R (R Z2222 u99 99) u123 123)⟩,⟨(R u57 Z2954 57),(R (R Z7670 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z612,Z4140,Z612,Z612⟩,⟨(R (R Z1356 u89 89) u94 94),(R Z5111 u56 56),(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨Z2434,Z6907,Z2434,Z2434⟩,⟨Z3219,Z7839,Z3219,Z3219⟩⟩,⟨⟨Z754,Z4464,Z754,Z754⟩,⟨Z1614,Z5276,Z1614,Z1614⟩,⟨Z2647,Z7115,Z2647,Z2647⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3441,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z784,Z4552,Z784,Z784⟩,⟨Z1657,Z5349,Z1657,Z1657⟩,⟨Z2681,(R (R Z7156 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3691,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z985,(R Z4783 u8 8),Z985,Z985⟩,⟨(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u56 56),Z5760,(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u56 56),(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u56 56)⟩,⟨Z2853,(R (R Z7355 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨Z488,Z3881,Z488,Z488⟩,⟨(R u85 Z1186 85),Z4997,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2341,Z6790,Z2341,Z2341⟩,⟨(R (R Z3099 u108 108) u123 123),(R (R (R (R Z7715 u30 30) u44 44) u94 94) u108 108),(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z671,Z4248,Z671,Z671⟩,⟨(R u27 Z1400 27),Z5159,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6987 u30 30) u94 94),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3274⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3508,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z811,Z4612,Z811,Z811⟩,⟨Z1763,Z5381,Z1763,Z1763⟩,⟨(R u37 Z2706 37),(R (R Z7191 u30 30) u94 94),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z300,Z3749,Z300,Z300⟩,⟨Z1033,(R Z4848 u8 8),Z1033,Z1033⟩,⟨Z2124,Z5844,Z2124,Z2124⟩,⟨(R Z2906 u104 104),(R (R (R (R Z7437 u30 30) u44 44) u94 94) u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4012 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1231,Z5065,Z1231,Z1231⟩,⟨Z2377,Z6842,Z2377,Z2377⟩,⟨(R u121 Z3138 121),Z7757,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z701,Z4328,Z701,Z701⟩,⟨(R (R (R Z1469 u21 21) u25 25) u30 30),Z5184,(R (R (R Z1469 u21 21) u25 25) u30 30),(R (R (R Z1469 u21 21) u25 25) u30 30)⟩,⟨(R u18 Z2560 18),Z7027,(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3302⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3572,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z828,(R Z4680 u56 56),Z828,Z828⟩,⟨(R u40 Z1837 40),Z5496,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7251,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z385,Z3810,Z385,Z385⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4887 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z2166 u108 108),Z6731,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2939 121),(R (R Z7633 u30 30) u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z576,Z4084,Z576,Z576⟩,⟨Z1247,Z5093,Z1247,Z1247⟩,⟨Z2414,Z6875,Z2414,Z2414⟩,⟨Z3192,(R (R Z7824 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z729,Z4412,Z729,Z729⟩,⟨(R u27 Z1572 27),Z5228,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u35 Z2597 35),(R (R Z7061 u44 44) u108 108),(R u35 Z2597 35),(R u35 Z2597 35)⟩,Z3321⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3619,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u18 Z907 18),(R Z4756 u8 8),(R u18 Z907 18),(R u18 Z907 18)⟩,⟨(R u101 Z1896 101),Z5616,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2806,Z7288,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),Z3854,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1158,Z4935,Z1158,Z1158⟩,⟨(R u37 Z2284 37),Z6760,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2974 121),Z7674,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4160,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1365 27),Z5121,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u40 Z2443 40),(R (R Z6921 u30 30) u94 94),(R u40 Z2443 40),(R u40 Z2443 40)⟩,⟨Z3239,Z7845,Z3239,Z3239⟩⟩,⟨⟨Z761,Z4480,Z761,Z761⟩,⟨(R Z1628 u30 30),Z5293,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2655,(R (R Z7122 u30 30) u94 94),Z2655,Z2655⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3447,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z793,Z4568,Z793,Z793⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5357,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2687,Z7166,Z2687,Z2687⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3707,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u18 Z1001 18),(R Z4794 u8 8),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),Z5774,(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56)⟩,⟨Z2857,Z7359,Z2857,Z2857⟩⟩,⟨⟨Z499,Z3890,Z499,Z499⟩,⟨Z1199,Z5020,Z1199,Z1199⟩,⟨(R Z2350 u38 38),Z6824,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R (R Z3103 u108 108) u123 123),(R (R Z7721 u30 30) u94 94),(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z676,Z4264,Z676,Z676⟩,⟨(R u27 Z1404 27),Z5165,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2516 121),Z6996,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3283⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3539,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z816,Z4628,Z816,Z816⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u39 39),(R Z5404 u56 56),(R (R u35 (R Z1788 u33 33) 35) u39 39),(R (R u35 (R Z1788 u33 33) 35) u39 39)⟩,⟨(R u101 Z2729 101),(R (R Z7231 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z331,Z3758,Z331,Z331⟩,⟨(R Z1037 u82 82),(R Z4862 u8 8),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R Z2139 u44 44),Z5856,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R Z2910 u104 104),(R (R Z7442 u30 30) u94 94),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4024 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1235,Z5070,Z1235,Z1235⟩,⟨Z2381,Z6846,Z2381,Z2381⟩,⟨(R u121 Z3150 121),Z7762,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z708,Z4348,Z708,Z708⟩,⟨(R u85 Z1493 85),(R Z5189 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2573,Z7041,Z2573,Z2573⟩,Z3306⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3578,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4696 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1867 u99 99) u104 104),Z5526,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2781,Z7255,Z2781,Z2781⟩⟩,⟨⟨Z393,Z3817,Z393,Z393⟩,⟨(R u18 Z1107 18),(R (R Z4894 u8 8) u56 56),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z2170,Z6738,Z2170,Z2170⟩,⟨Z2946,Z7646,Z2946,Z2946⟩⟩,⟨⟨(R Z588 u44 44),Z4104,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1251,Z5099,Z1251,Z1251⟩,⟨Z2424,Z6879,Z2424,Z2424⟩,⟨Z3201,(R (R Z7828 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z737,Z4432,Z737,Z737⟩,⟨(R u91 Z1586 91),Z5241,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2616 u59 59),Z7066,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3337⟩⟩,⟨⟨⟨Z182,Z3635,Z182,Z182⟩,⟨(R u27 Z941 27),(R Z4762 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5675,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R (R Z2827 u39 39) u56 56),(R (R Z7300 u44 44) u108 108),(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩⟩,⟨⟨(R Z455 u89 89),Z3861,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1170 u21 21),Z4947,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2299,Z6767,Z2299,Z2299⟩,⟨(R u121 Z2978 121),Z7679,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z621,(R Z4176 u56 56),Z621,Z621⟩,⟨(R u91 Z1379 91),Z5130,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u40 Z2450 40),(R (R Z6935 u30 30) u94 94),(R u40 Z2450 40),(R u40 Z2450 40)⟩,Z3257⟩,⟨⟨Z770,Z4504,Z770,Z770⟩,⟨(R Z1632 u30 30),Z5300,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2662,(R (R Z7126 u30 30) u94 94),Z2662,Z2662⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z803 u8 8),Z4584,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1735 u33 33) u38 38),Z5363,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨Z2692,(R (R Z7177 u30 30) u94 94),Z2692,Z2692⟩⟩,⟨⟨Z288,Z3718,Z288,Z288⟩,⟨(R u18 Z1005 18),(R (R Z4809 u8 8) u56 56),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u57 Z2083 57),(R Z5779 u56 56),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2889,(R (R Z7379 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨Z506,(R Z3980 u8 8),Z506,Z506⟩,⟨Z1206,Z5037,Z1206,Z1206⟩,⟨(R Z2355 u38 38),(R (R Z6829 u30 30) u94 94),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3111 57),(R (R Z7749 u44 44) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z684,Z4288,Z684,Z684⟩,⟨(R u91 Z1424 91),(R Z5174 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2541,(R (R Z7017 u44 44) u108 108),Z2541,Z2541⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3548,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z820,Z4648,Z820,Z820⟩,⟨(R u35 Z1821 35),Z5410,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u101 Z2738 101),Z7235,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z348 u69 69),Z3786,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1069 85),(R Z4867 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z2150,Z6715,Z2150,Z2150⟩,⟨(R u57 Z2917 57),(R (R Z7468 u44 44) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4036 u8 8) u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1239,Z5075,Z1239,Z1239⟩,⟨Z2388,(R (R Z6865 u44 44) u108 108),Z2388,Z2388⟩,⟨Z3172,Z7766,Z3172,Z3172⟩⟩,⟨⟨(R Z718 u94 94),Z4368,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u27 Z1558 27),Z5195,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2584,Z7048,Z2584,Z2584⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3593,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z890 18),(R Z4716 u56 56),(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R u37 Z1885 37),Z5572,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2795,(R (R Z7275 u44 44) u108 108),Z2795,Z2795⟩⟩,⟨⟨(R Z403 u104 104),Z3824,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 Z1124 85),Z4908,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R (R Z2217 u99 99) u108 108) u123 123),Z6745,(R (R (R Z2217 u99 99) u108 108) u123 123),(R (R (R Z2217 u99 99) u108 108) u123 123)⟩,⟨(R u57 Z2950 57),Z7650,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z596,Z4120,Z596,Z596⟩,⟨(R u18 Z1321 18),Z5105,(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2430,(R (R Z6894 u44 44) u108 108),Z2430,Z2430⟩,⟨(R Z3208 u94 94),(R (R Z7832 u44 44) u108 108),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z747,Z4448,Z747,Z747⟩,⟨(R u91 Z1596 91),Z5252,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2642 u123 123),(R (R Z7111 u44 44) u108 108),(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3352⟩⟩,⟨⟨⟨Z187,Z3644,Z187,Z187⟩,⟨(R u91 Z967 91),(R Z4767 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1939 101),Z5693,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2837,Z7341,Z2837,Z2837⟩⟩,⟨⟨Z471,Z3866,Z471,Z471⟩,⟨(R u85 Z1176 85),Z4983,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z2311 101),Z6773,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2982 121),(R (R Z7692 u30 30) u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z647,Z4212,Z647,Z647⟩,⟨(R u91 Z1388 91),(R Z5134 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2464,(R (R Z6971 u30 30) u94 94),Z2464,Z2464⟩,(R Z3262 u123 123)⟩,⟨⟨Z774,Z4520,Z774,Z774⟩,⟨Z1649,Z5321,Z1649,Z1649⟩,⟨(R Z2673 u56 56),Z7133,(R Z2673 u56 56),(R Z2673 u56 56)⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3436,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z780,(R Z4540 u56 56),Z780,Z780⟩,⟨(R Z1654 u94 94),Z5337,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2678,(R (R Z7153 u44 44) u108 108),Z2678,Z2678⟩⟩,⟨⟨Z192,Z3670,Z192,Z192⟩,⟨(R u91 Z979 91),(R Z4777 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1999 101),Z5710,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2847,(R (R Z7349 u30 30) u94 94),Z2847,Z2847⟩⟩,⟨⟨Z481,Z3876,Z481,Z481⟩,⟨Z1182,Z4994,Z1182,Z1182⟩,⟨(R u101 Z2322 101),Z6778,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R (R (R Z7712 u30 30) u44 44) u94 94) u108 108),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨(R Z668 u69 69),Z4236,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1397 27),(R Z5153 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6982 u30 30) u94 94),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3268⟩⟩,⟨⟨⟨Z35,Z3475,Z35,Z35⟩,⟨Z808,Z4600,Z808,Z808⟩,⟨Z1760,(R Z5378 u56 56),Z1760,Z1760⟩,⟨Z2699,Z7185,Z2699,Z2699⟩⟩,⟨⟨(R Z296 u69 69),Z3739,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1022,(R (R Z4845 u8 8) u56 56),Z1022,Z1022⟩,⟨Z2112,Z5787,Z2112,Z2112⟩,⟨Z2898,Z7389,Z2898,Z2898⟩⟩,⟨⟨Z511,(R Z4000 u8 8),Z511,Z511⟩,⟨Z1228,Z5057,Z1228,Z1228⟩,⟨Z2371,(R (R Z6836 u30 30) u94 94),Z2371,Z2371⟩,⟨(R u121 Z3132 121),Z7754,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z697 u30 30),Z4308,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u91 Z1429 91),(R Z5179 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u18 Z2557 18),Z7023,(R u18 Z2557 18),(R u18 Z2557 18)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z825,Z4668,Z825,Z825⟩,⟨(R u40 Z1830 40),Z5468,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2753,(R (R Z7244 u30 30) u94 94),Z2753,Z2753⟩⟩,⟨⟨Z381,Z3795,Z381,Z381⟩,⟨(R u85 Z1077 85),(R (R Z4879 u8 8) u56 56),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z2163,Z6726,Z2163,Z2163⟩,⟨(R u121 Z2931 121),Z7475,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z560,Z4072,Z560,Z560⟩,⟨Z1244,(R Z5084 u56 56),Z1244,Z1244⟩,⟨(R Z2404 u39 39),Z6871,(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨(R Z3183 u30 30),(R (R Z7821 u44 44) u108 108),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z724,Z4396,Z724,Z724⟩,⟨(R u27 Z1566 27),Z5203,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2592 u82 82),Z7056,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3316⟩⟩,⟨⟨⟨Z161,Z3614,Z161,Z161⟩,⟨(R u18 Z899 18),(R Z4751 u8 8),(R u18 Z899 18),(R u18 Z899 18)⟩,⟨(R u101 Z1892 101),Z5593,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2803,Z7281,Z2803,Z2803⟩⟩,⟨⟨(R u1 Z415 1),Z3839,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1148,Z4930,Z1148,Z1148⟩,⟨Z2276,(R (R Z6757 u44 44) u108 108),Z2276,Z2276⟩,⟨(R u57 Z2955 57),(R (R Z7671 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z613 u108 108),Z4148,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5117,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2435,(R (R Z6910 u44 44) u108 108),Z2435,Z2435⟩,⟨(R Z3232 u59 59),Z7840,(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩,⟨⟨Z755,Z4468,Z755,Z755⟩,⟨Z1623,Z5282,Z1623,Z1623⟩,⟨Z2649,Z7116,Z2649,Z2649⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3443,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z787,Z4556,Z787,Z787⟩,⟨(R Z1658 u94 94),Z5353,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2684,(R (R Z7157 u44 44) u108 108),Z2684,Z2684⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3692,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z989,(R Z4787 u8 8),Z989,Z989⟩,⟨(R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40),Z5767,(R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40),(R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40)⟩,⟨Z2854,Z7356,Z2854,Z2854⟩⟩,⟨⟨Z489,Z3882,Z489,Z489⟩,⟨(R u85 Z1188 85),Z4999,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2342,Z6819,Z2342,Z2342⟩,⟨(R Z3100 u123 123),(R (R (R (R Z7716 u30 30) u44 44) u94 94) u108 108),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z672,Z4252,Z672,Z672⟩,⟨(R u27 Z1401 27),(R Z5161 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u57 Z2490 57),(R (R Z6988 u30 30) u94 94),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3276⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3512,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z812,Z4616,Z812,Z812⟩,⟨(R u35 Z1773 35),Z5398,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u37 Z2708 37),Z7192,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3750,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1034,(R Z4859 u8 8),Z1034,Z1034⟩,⟨Z2134,(R Z5853 u56 56),Z2134,Z2134⟩,⟨Z2907,(R (R Z7438 u30 30) u94 94),Z2907,Z2907⟩⟩,⟨⟨(R u27 Z524 27),(R Z4016 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1232,Z5066,Z1232,Z1232⟩,⟨Z2378,Z6843,Z2378,Z2378⟩,⟨(R u121 Z3142 121),Z7759,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z702,Z4329,Z702,Z702⟩,⟨(R (R Z1470 u25 25) u30 30),Z5185,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨(R u18 Z2561 18),Z7030,(R u18 Z2561 18),(R u18 Z2561 18)⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3574,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z829,Z4684,Z829,Z829⟩,⟨Z1860,Z5500,Z1860,Z1860⟩,⟨(R (R Z2777 u38 38) u56 56),Z7252,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z387,Z3811,Z387,Z387⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4888 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z2167 u108 108),Z6732,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2940 121),(R (R (R (R Z7636 u30 30) u44 44) u94 94) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z577,Z4088,Z577,Z577⟩,⟨Z1248,Z5095,Z1248,Z1248⟩,⟨Z2415,Z6876,Z2415,Z2415⟩,⟨Z3195,(R (R Z7825 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z732,Z4416,Z732,Z732⟩,⟨(R u91 Z1580 91),Z5232,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2598,Z7063,Z2598,Z2598⟩,Z3322⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3620,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u18 Z908 18),(R Z4758 u8 8),(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R u101 Z1898 101),Z5644,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2817,Z7290,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z441 65),Z3858,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1167,Z4939,Z1167,Z1167⟩,⟨(R u37 Z2285 37),Z6761,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2975 121),Z7675,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z617 u108 108),Z4164,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1372 27),Z5122,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u40 Z2444 40),Z6922,(R u40 Z2444 40),(R u40 Z2444 40)⟩,⟨Z3245,Z7846,Z3245,Z3245⟩⟩,⟨⟨Z764,Z4484,Z764,Z764⟩,⟨(R Z1629 u30 30),Z5295,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2656,(R (R Z7123 u30 30) u94 94),Z2656,Z2656⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z796,Z4572,Z796,Z796⟩,⟨Z1712,Z5358,Z1712,Z1712⟩,⟨Z2688,Z7167,Z2688,Z2688⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3708,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u18 Z1002 18),(R (R Z4795 u8 8) u56 56),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨Z2064,(R Z5775 u56 56),Z2064,Z2064⟩,⟨Z2858,Z7360,Z2858,Z2858⟩⟩,⟨⟨Z500,Z3891,Z500,Z500⟩,⟨Z1201,Z5021,Z1201,Z1201⟩,⟨(R Z2351 u38 38),Z6825,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3105,(R (R Z7724 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z678,Z4272,Z678,Z678⟩,⟨(R u91 Z1421 91),Z5171,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2519 121),Z6997,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R Z3286 u56 56)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3540,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z817,(R Z4636 u56 56),Z817,Z817⟩,⟨(R (R u35 (R Z1791 u33 33) 35) u39 39),Z5406,(R (R u35 (R Z1791 u33 33) 35) u39 39),(R (R u35 (R Z1791 u33 33) 35) u39 39)⟩,⟨(R u101 Z2732 101),Z7232,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z334,Z3762,Z334,Z334⟩,⟨(R Z1038 u82 82),(R Z4863 u8 8),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R Z2140 u44 44),(R Z5857 u56 56),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z2911 u104 104),(R (R Z7446 u44 44) u108 108),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4028 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1236,Z5071,Z1236,Z1236⟩,⟨Z2382,Z6847,Z2382,Z2382⟩,⟨Z3155,Z7763,Z3155,Z3155⟩⟩,⟨⟨Z710,(R Z4356 u56 56),Z710,Z710⟩,⟨(R (R Z1496 u89 89) u94 94),Z5190,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2578,(R (R Z7042 u30 30) u94 94),Z2578,Z2578⟩,Z3307⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3579,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4700,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5529,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2790,(R (R Z7272 u44 44) u108 108),Z2790,Z2790⟩⟩,⟨⟨Z396,Z3818,Z396,Z396⟩,⟨(R u18 Z1108 18),(R Z4895 u8 8),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u35 Z2181 35),(R (R Z6741 u44 44) u108 108),(R u35 Z2181 35),(R u35 Z2181 35)⟩,⟨(R u57 Z2947 57),Z7647,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4108 u56 56),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1252,Z5100,Z1252,Z1252⟩,⟨Z2425,Z6880,Z2425,Z2425⟩,⟨Z3205,(R (R Z7829 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨Z738,Z4436,Z738,Z738⟩,⟨(R u91 Z1590 91),Z5242,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2621,(R (R Z7071 u30 30) u94 94),Z2621,Z2621⟩,Z3339⟩⟩,⟨⟨⟨Z184,Z3639,Z184,Z184⟩,⟨(R u27 Z945 27),(R (R Z4764 u8 8) u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1936 101),Z5677,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R (R Z2829 u39 39) u56 56),Z7333,(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨Z459,Z3862,Z459,Z459⟩,⟨Z1173,Z4949,Z1173,Z1173⟩,⟨(R u101 Z2304 101),(R (R Z6768 u30 30) u94 94),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2979 121),Z7680,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z640,Z4180,Z640,Z640⟩,⟨(R u91 Z1380 91),Z5131,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2451,Z6936,Z2451,Z2451⟩,(R Z3258 u123 123)⟩,⟨⟨Z771,Z4508,Z771,Z771⟩,⟨Z1640,Z5304,Z1640,Z1640⟩,⟨Z2663,(R (R Z7130 u44 44) u108 108),Z2663,Z2663⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3463,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z804,Z4585,Z804,Z804⟩,⟨(R Z1736 u33 33),Z5373,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2693,Z7178,Z2693,Z2693⟩⟩,⟨⟨Z289,Z3719,Z289,Z289⟩,⟨Z1006,(R Z4819 u8 8),Z1006,Z1006⟩,⟨(R u121 Z2093 121),Z5780,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2890,(R (R Z7380 u44 44) u108 108),Z2890,Z2890⟩⟩,⟨⟨Z507,(R Z3984 u8 8),Z507,Z507⟩,⟨Z1212,Z5039,Z1212,Z1212⟩,⟨Z2365,(R (R (R (R Z6832 u30 30) u44 44) u94 94) u108 108),Z2365,Z2365⟩,⟨(R u57 Z3112 57),(R (R Z7750 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z686,Z4292,Z686,Z686⟩,⟨(R u91 Z1425 91),Z5175,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u18 Z2548 18),(R (R Z7018 u44 44) u108 108),(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3550,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z821,Z4652,Z821,Z821⟩,⟨(R u35 Z1822 35),Z5411,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u101 Z2740 101),Z7236,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z349 u69 69),Z3787,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1070 85),(R Z4869 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2152,(R (R Z6720 u30 30) u94 94),Z2152,Z2152⟩,⟨(R u57 Z2923 57),(R (R Z7469 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4040 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1240,Z5078,Z1240,Z1240⟩,⟨Z2389,(R (R Z6866 u44 44) u108 108),Z2389,Z2389⟩,⟨Z3175,Z7767,Z3175,Z3175⟩⟩,⟨⟨Z719,Z4372,Z719,Z719⟩,⟨(R u27 Z1559 27),Z5196,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2588,Z7049,Z2588,Z2588⟩,Z3311⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3594,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u18 Z892 18),(R Z4720 u56 56),(R u18 Z892 18),(R u18 Z892 18)⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39),Z5579,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39)⟩,⟨Z2797,(R (R Z7276 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R Z404 u104 104),Z3830,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u85 Z1125 85),Z4913,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R Z2219 u108 108) u123 123),Z6748,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u57 Z2951 57),(R (R Z7667 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z602,Z4124,Z602,Z602⟩,⟨(R (R Z1330 u25 25) u30 30),Z5106,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨Z2431,Z6897,Z2431,Z2431⟩,⟨(R Z3209 u94 94),Z7833,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z749,Z4452,Z749,Z749⟩,⟨(R u91 Z1597 91),Z5253,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2644 u99 99) u123 123),Z7112,(R (R Z2644 u99 99) u123 123),(R (R Z2644 u99 99) u123 123)⟩,Z3353⟩⟩,⟨⟨⟨Z188,Z3645,Z188,Z188⟩,⟨(R u91 Z970 91),(R Z4768 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1940 101),Z5695,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2839,(R (R Z7343 u30 30) u94 94),Z2839,Z2839⟩⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,⟨(R u85 Z1177 85),Z4984,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z2313 101),Z6774,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2998,(R (R Z7693 u30 30) u94 94),Z2998,Z2998⟩⟩,⟨⟨Z656,Z4216,Z656,Z656⟩,⟨(R u91 Z1390 91),Z5135,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2465,(R (R Z6975 u44 44) u108 108),Z2465,Z2465⟩,(R Z3263 u123 123)⟩,⟨⟨Z775,Z4524,Z775,Z775⟩,⟨Z1650,Z5327,Z1650,Z1650⟩,⟨Z2674,Z7134,Z2674,Z2674⟩,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3437,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z781,Z4544,Z781,Z781⟩,⟨(R Z1655 u94 94),Z5340,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2679,(R (R Z7154 u44 44) u108 108),Z2679,Z2679⟩⟩,⟨⟨Z193,Z3689,Z193,Z193⟩,⟨(R u91 Z980 91),(R Z4781 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z2000 101),Z5716,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2850,(R (R Z7350 u30 30) u94 94),Z2850,Z2850⟩⟩,⟨⟨Z483,Z3879,Z483,Z483⟩,⟨Z1183,Z4995,Z1183,Z1183⟩,⟨Z2329,(R (R Z6782 u30 30) u94 94),Z2329,Z2329⟩,⟨(R (R Z3076 u44 44) u59 59),(R (R (R (R Z7713 u30 30) u44 44) u94 94) u108 108),(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4240 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1398 27),Z5154,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2485 u104 104),(R (R (R (R Z6985 u30 30) u44 44) u94 94) u108 108),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3270⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z809,Z4604,Z809,Z809⟩,⟨Z1761,Z5379,Z1761,Z1761⟩,⟨Z2700,Z7186,Z2700,Z2700⟩⟩,⟨⟨(R Z297 u69 69),Z3743,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1025,(R Z4846 u8 8),Z1025,Z1025⟩,⟨Z2117,Z5788,Z2117,Z2117⟩,⟨Z2900,Z7395,Z2900,Z2900⟩⟩,⟨⟨Z512,(R Z4004 u8 8),Z512,Z512⟩,⟨Z1229,Z5061,Z1229,Z1229⟩,⟨Z2374,(R (R Z6837 u30 30) u94 94),Z2374,Z2374⟩,⟨(R u121 Z3136 121),Z7755,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z698,Z4312,Z698,Z698⟩,⟨(R u91 Z1430 91),Z5180,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2558,Z7024,Z2558,Z2558⟩,Z3300⟩⟩,⟨⟨⟨Z88,Z3569,Z88,Z88⟩,⟨Z826,Z4672,Z826,Z826⟩,⟨(R u40 Z1831 40),(R Z5469 u56 56),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2762,(R (R Z7246 u30 30) u94 94),Z2762,Z2762⟩⟩,⟨⟨Z382,Z3799,Z382,Z382⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4882 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z2164 u108 108),Z6727,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2932 121),Z7481,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z565,Z4076,Z565,Z565⟩,⟨Z1245,Z5085,Z1245,Z1245⟩,⟨(R Z2406 u39 39),Z6872,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3186,(R (R Z7822 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨Z726,Z4400,Z726,Z726⟩,⟨(R u27 Z1570 27),Z5205,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2593 u82 82),(R (R Z7057 u30 30) u94 94),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3317⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3615,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u18 Z901 18),(R Z4752 u8 8),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u101 Z1894 101),Z5595,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2804,Z7284,Z2804,Z2804⟩⟩,⟨⟨(R Z429 u25 25),Z3840,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1154,Z4931,Z1154,Z1154⟩,⟨(R u37 Z2278 37),Z6758,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2956 57),(R (R Z7672 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z614 u108 108),Z4152,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R (R Z1358 u82 82) u89 89) u94 94),Z5119,(R (R (R Z1358 u82 82) u89 89) u94 94),(R (R (R Z1358 u82 82) u89 89) u94 94)⟩,⟨(R u40 Z2437 40),Z6911,(R u40 Z2437 40),(R u40 Z2437 40)⟩,⟨(R Z3233 u59 59),Z7843,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z758,Z4472,Z758,Z758⟩,⟨Z1626,Z5285,Z1626,Z1626⟩,⟨Z2650,(R (R Z7118 u30 30) u94 94),Z2650,Z2650⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z789,Z4560,Z789,Z789⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5354,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2685,Z7159,Z2685,Z2685⟩⟩,⟨⟨Z247,Z3694,Z247,Z247⟩,⟨(R u18 Z992 18),(R Z4789 u8 8),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R (R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40) u56 56),Z5771,(R (R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40) u56 56),(R (R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40) u56 56)⟩,⟨Z2855,Z7357,Z2855,Z2855⟩⟩,⟨⟨Z497,Z3883,Z497,Z497⟩,⟨(R u85 Z1190 85),Z5000,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2345,(R (R Z6822 u44 44) u108 108),Z2345,Z2345⟩,⟨(R (R Z3101 u108 108) u123 123),(R (R (R (R Z7717 u30 30) u44 44) u94 94) u108 108),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z673,Z4256,Z673,Z673⟩,⟨(R u27 Z1402 27),Z5162,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u57 Z2493 57),(R (R Z6989 u30 30) u94 94),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3515,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z813,Z4620,Z813,Z813⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u39 39),Z5400,(R (R u35 (R Z1786 u33 33) 35) u39 39),(R (R u35 (R Z1786 u33 33) 35) u39 39)⟩,⟨(R u37 Z2714 37),(R (R Z7195 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3752,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1035,(R Z4860 u8 8),Z1035,Z1035⟩,⟨Z2135,Z5854,Z2135,Z2135⟩,⟨(R Z2908 u104 104),(R (R Z7440 u30 30) u94 94),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4020 u8 8),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1233,Z5067,Z1233,Z1233⟩,⟨Z2379,Z6844,Z2379,Z2379⟩,⟨(R u121 Z3143 121),Z7760,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z704,Z4332,Z704,Z704⟩,⟨(R (R Z1473 u21 21) u25 25),(R Z5187 u56 56),(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨Z2568,Z7033,Z2568,Z2568⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z830,Z4688,Z830,Z830⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R Z5503 u56 56),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨(R Z2778 u38 38),Z7253,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z390,Z3813,Z390,Z390⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4890 u8 8) u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2168,Z6736,Z2168,Z2168⟩,⟨(R u121 Z2942 121),(R (R Z7640 u30 30) u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z582,Z4096,Z582,Z582⟩,⟨Z1249,Z5097,Z1249,Z1249⟩,⟨Z2418,Z6877,Z2418,Z2418⟩,⟨Z3196,(R (R Z7826 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z733,Z4420,Z733,Z733⟩,⟨(R u91 Z1584 91),Z5235,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u35 Z2600 35),Z7064,(R u35 Z2600 35),(R u35 Z2600 35)⟩,Z3326⟩⟩,⟨⟨⟨Z172,Z3632,Z172,Z172⟩,⟨(R u18 Z909 18),(R Z4759 u8 8),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u101 Z1899 101),Z5669,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2819,(R (R Z7296 u30 30) u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z443 65),Z3859,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1168,Z4940,Z1168,Z1168⟩,⟨(R u37 Z2291 37),Z6762,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2976 121),Z7676,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z618,Z4168,Z618,Z618⟩,⟨(R u27 Z1374 27),Z5124,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2445,(R (R Z6925 u44 44) u108 108),Z2445,Z2445⟩,Z3247⟩,⟨⟨Z765,Z4488,Z765,Z765⟩,⟨(R Z1630 u30 30),Z5296,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2657,(R (R Z7124 u30 30) u94 94),Z2657,Z2657⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z799 u8 8),(R Z4576 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1726,Z5360,Z1726,Z1726⟩,⟨Z2690,Z7170,Z2690,Z2690⟩⟩,⟨⟨(R Z272 u38 38),Z3713,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u18 Z1003 18),(R Z4796 u8 8),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u57 Z2067 57),Z5776,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2886,(R (R Z7377 u44 44) u108 108),Z2886,Z2886⟩⟩,⟨⟨Z501,Z3934,Z501,Z501⟩,⟨Z1202,Z5029,Z1202,Z1202⟩,⟨(R Z2353 u38 38),Z6826,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3106 57),(R (R Z7728 u30 30) u94 94),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z680,Z4276,Z680,Z680⟩,⟨(R u91 Z1422 91),Z5172,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2529 121),Z6998,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3545,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z818,Z4640,Z818,Z818⟩,⟨Z1818,(R Z5408 u56 56),Z1818,Z1818⟩,⟨(R u101 Z2734 101),Z7233,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z335,Z3763,Z335,Z335⟩,⟨(R Z1039 u82 82),(R (R Z4864 u8 8) u56 56),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R Z2143 u44 44),(R Z5863 u56 56),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2915 57),Z7448,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4032 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1237,Z5072,Z1237,Z1237⟩,⟨Z2383,(R (R Z6863 u44 44) u108 108),Z2383,Z2383⟩,⟨Z3158,Z7764,Z3158,Z3158⟩⟩,⟨⟨Z712,Z4360,Z712,Z712⟩,⟨Z1553,Z5191,Z1553,Z1553⟩,⟨Z2579,Z7043,Z2579,Z2579⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 Z884 18),Z4704,(R u18 Z884 18),(R u18 Z884 18)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z5548,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨Z2792,(R (R Z7273 u44 44) u108 108),Z2792,Z2792⟩⟩,⟨⟨(R Z401 u104 104),Z3820,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1111,(R Z4896 u8 8),Z1111,Z1111⟩,⟨(R u35 Z2188 35),Z6743,(R u35 Z2188 35),(R u35 Z2188 35)⟩,⟨(R u57 Z2948 57),Z7648,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4112,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1253,Z5101,Z1253,Z1253⟩,⟨Z2427,Z6881,Z2427,Z2427⟩,⟨(R Z3206 u94 94),(R (R Z7830 u44 44) u108 108),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z739,Z4440,Z739,Z739⟩,⟨(R u91 Z1591 91),Z5244,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2627,(R (R Z7075 u44 44) u108 108),Z2627,Z2627⟩,Z3341⟩⟩,⟨⟨⟨Z185,Z3641,Z185,Z185⟩,⟨(R u27 Z954 27),(R Z4765 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1937 101),Z5688,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R Z2830 u39 39) u56 56),(R (R Z7336 u44 44) u108 108),(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨Z460,Z3863,Z460,Z460⟩,⟨(R Z1174 u21 21),Z4967,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z2307 101),Z6769,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2980 121),(R (R (R (R Z7690 u30 30) u44 44) u94 94) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z642,Z4184,Z642,Z642⟩,⟨(R u91 Z1381 91),Z5132,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u40 Z2455 40),(R (R Z6939 u44 44) u108 108),(R u40 Z2455 40),(R u40 Z2455 40)⟩,(R Z3259 u123 123)⟩,⟨⟨Z772,Z4512,Z772,Z772⟩,⟨Z1641,Z5305,Z1641,Z1641⟩,⟨Z2667,Z7131,Z2667,Z2667⟩,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3465,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z805,Z4588,Z805,Z805⟩,⟨Z1751,Z5375,Z1751,Z1751⟩,⟨Z2695,(R (R Z7181 u44 44) u108 108),Z2695,Z2695⟩⟩,⟨⟨Z293,Z3721,Z293,Z293⟩,⟨Z1008,(R (R Z4834 u8 8) u56 56),Z1008,Z1008⟩,⟨(R u121 Z2096 121),(R Z5783 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2892,(R (R Z7381 u44 44) u108 108),Z2892,Z2892⟩⟩,⟨⟨Z508,(R Z3988 u8 8),Z508,Z508⟩,⟨(R (R Z1224 u8 8) u56 56),Z5042,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2367,(R (R Z6833 u30 30) u94 94),Z2367,Z2367⟩,⟨(R u57 Z3117 57),(R (R Z7751 u44 44) u108 108),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z689,Z4296,Z689,Z689⟩,⟨(R u91 Z1426 91),Z5176,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u18 Z2551 18),(R (R Z7019 u44 44) u108 108),(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3551,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z822,Z4656,Z822,Z822⟩,⟨(R u40 (R u35 Z1824 35) 40),(R Z5412 u56 56),(R u40 (R u35 Z1824 35) 40),(R u40 (R u35 Z1824 35) 40)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7238 u30 30) u94 94),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z350 u69 69),Z3789,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1072 85),(R Z4871 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z2160,Z6721,Z2160,Z2160⟩,⟨(R u57 Z2924 57),(R (R Z7470 u44 44) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4044 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1241,Z5081,Z1241,Z1241⟩,⟨Z2392,(R (R Z6867 u44 44) u108 108),Z2392,Z2392⟩,⟨Z3179,(R (R Z7818 u44 44) u108 108),Z3179,Z3179⟩⟩,⟨⟨(R Z720 u94 94),Z4380,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u27 Z1560 27),Z5199,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2589 u82 82),Z7050,(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u18 Z894 18),Z4724,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u101 Z1889 101),Z5588,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2800,(R (R Z7277 u44 44) u108 108),Z2800,Z2800⟩⟩,⟨⟨(R Z405 u104 104),Z3833,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u85 Z1131 85),Z4915,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R (R Z2220 u99 99) u108 108) u123 123),Z6752,(R (R (R Z2220 u99 99) u108 108) u123 123),(R (R (R Z2220 u99 99) u108 108) u123 123)⟩,⟨(R u57 Z2952 57),(R (R Z7668 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z605,Z4128,Z605,Z605⟩,⟨(R (R (R Z1354 u82 82) u89 89) u94 94),Z5108,(R (R (R Z1354 u82 82) u89 89) u94 94),(R (R (R Z1354 u82 82) u89 89) u94 94)⟩,⟨Z2432,Z6900,Z2432,Z2432⟩,⟨(R Z3210 u94 94),Z7834,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z751,(R Z4456 u56 56),Z751,Z751⟩,⟨(R u91 Z1598 91),Z5255,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2645 u99 99) u123 123),Z7113,(R (R Z2645 u99 99) u123 123),(R (R Z2645 u99 99) u123 123)⟩,Z3359⟩⟩,⟨⟨⟨Z189,Z3661,Z189,Z189⟩,⟨(R u91 Z971 91),(R Z4772 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1941 101),Z5699,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2840,(R (R (R (R Z7346 u30 30) u44 44) u94 94) u108 108),Z2840,Z2840⟩⟩,⟨⟨Z475,Z3873,Z475,Z475⟩,⟨(R u85 Z1178 85),Z4985,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z2316 101),Z6775,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3052,(R (R Z7694 u30 30) u94 94),Z3052,Z3052⟩⟩,⟨⟨Z660,Z4220,Z660,Z660⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5136,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2471,Z6976,Z2471,Z2471⟩,Z3264⟩,⟨⟨Z776,Z4528,Z776,Z776⟩,⟨Z1651,Z5328,Z1651,Z1651⟩,⟨Z2675,Z7135,Z2675,Z2675⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3439,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z783,Z4548,Z783,Z783⟩,⟨(R Z1656 u94 94),Z5347,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2680,(R (R Z7155 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3690,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z982 91),(R Z4782 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z2009 u99 99) u104 104),Z5758,(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨Z2852,(R (R Z7351 u30 30) u94 94),Z2852,Z2852⟩⟩,⟨⟨Z484,Z3880,Z484,Z484⟩,⟨Z1184,Z4996,Z1184,Z1184⟩,⟨Z2332,(R (R Z6786 u44 44) u108 108),Z2332,Z2332⟩,⟨Z3089,(R (R (R (R Z7714 u30 30) u44 44) u94 94) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R Z670 u69 69),Z4244,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1399 27),Z5156,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6986 u30 30) u94 94),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3271⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z810,(R Z4608 u56 56),Z810,Z810⟩,⟨Z1762,Z5380,Z1762,Z1762⟩,⟨(R u37 Z2703 37),Z7190,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z298 u69 69),Z3746,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1032,(R Z4847 u8 8),Z1032,Z1032⟩,⟨Z2122,Z5829,Z2122,Z2122⟩,⟨Z2903,(R (R Z7434 u30 30) u94 94),Z2903,Z2903⟩⟩,⟨⟨(R u27 Z518 27),(R Z4008 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1230,Z5064,Z1230,Z1230⟩,⟨Z2376,(R (R Z6841 u44 44) u108 108),Z2376,Z2376⟩,⟨(R u121 Z3137 121),Z7756,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z699,Z4320,Z699,Z699⟩,⟨Z1447,Z5182,Z1447,Z1447⟩,⟨(R u18 Z2559 18),Z7025,(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3301⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3570,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z827,Z4676,Z827,Z827⟩,⟨Z1834,Z5494,Z1834,Z1834⟩,⟨Z2771,(R (R Z7250 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨Z384,Z3805,Z384,Z384⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4884 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z2165 u108 108),Z6728,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2933 121),Z7485,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z570,Z4080,Z570,Z570⟩,⟨Z1246,Z5090,Z1246,Z1246⟩,⟨Z2412,Z6874,Z2412,Z2412⟩,⟨Z3187,(R (R Z7823 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z728,(R Z4408 u56 56),Z728,Z728⟩,⟨(R u27 Z1571 27),Z5206,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,Z7058,Z2594,Z2594⟩,Z3319⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3616,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u18 Z905 18),(R Z4754 u8 8),(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R u101 Z1895 101),Z5596,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2805,Z7287,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z434 65),Z3841,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1156,Z4934,Z1156,Z1156⟩,⟨(R u37 Z2281 37),Z6759,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2973 121),Z7673,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4156,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1363 27),Z5120,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2439,Z6913,Z2439,Z2439⟩,⟨(R Z3234 u59 59),Z7844,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z759,Z4476,Z759,Z759⟩,⟨(R Z1627 u30 30),Z5292,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2651,(R (R (R (R Z7121 u30 30) u44 44) u94 94) u108 108),Z2651,Z2651⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z790,Z4564,Z790,Z790⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5356,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2686,Z7163,Z2686,Z2686⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3696,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u18 Z1000 18),(R Z4793 u8 8),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u56 56),Z5773,(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u56 56),(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u56 56)⟩,⟨Z2856,Z7358,Z2856,Z2856⟩⟩,⟨⟨Z498,Z3886,Z498,Z498⟩,⟨Z1193,(R Z5017 u56 56),Z1193,Z1193⟩,⟨Z2348,Z6823,Z2348,Z2348⟩,⟨(R (R Z3102 u108 108) u123 123),(R (R Z7719 u30 30) u94 94),(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z675,Z4260,Z675,Z675⟩,⟨(R u27 Z1403 27),Z5164,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u57 Z2499 57),(R (R Z6994 u44 44) u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3280⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3538,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z815,Z4624,Z815,Z815⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u39 39),Z5403,(R (R u35 (R Z1787 u33 33) 35) u39 39),(R (R u35 (R Z1787 u33 33) 35) u39 39)⟩,⟨(R Z2722 u21 21),Z7228,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3756,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R Z1036 u82 82),(R Z4861 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z2136,Z5855,Z2136,Z2136⟩,⟨(R Z2909 u104 104),(R (R Z7441 u30 30) u94 94),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u27 Z529 27),(R Z4021 u8 8),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1234,(R Z5069 u56 56),Z1234,Z1234⟩,⟨Z2380,Z6845,Z2380,Z2380⟩,⟨(R u121 Z3144 121),Z7761,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z706,Z4344,Z706,Z706⟩,⟨(R u85 Z1487 85),(R Z5188 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2570,Z7037,Z2570,Z2570⟩,Z3305⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3577,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u18 (R u1 Z840 1) 18),Z4692,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),Z5516,(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7254,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z391,Z3816,Z391,Z391⟩,⟨Z1095,(R Z4891 u8 8),Z1095,Z1095⟩,⟨(R Z2169 u108 108),(R (R Z6737 u30 30) u94 94),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7645 u44 44) u108 108),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z586,Z4100,Z586,Z586⟩,⟨Z1250,(R Z5098 u56 56),Z1250,Z1250⟩,⟨Z2420,Z6878,Z2420,Z2420⟩,⟨Z3198,(R (R Z7827 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z735,Z4428,Z735,Z735⟩,⟨(R u91 Z1585 91),Z5240,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u35 Z2604 35),Z7065,(R u35 Z2604 35),(R u35 Z2604 35)⟩,Z3327⟩⟩,⟨⟨⟨Z176,Z3633,Z176,Z176⟩,⟨Z936,(R Z4761 u8 8),Z936,Z936⟩,⟨(R u101 Z1901 101),Z5674,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,Z7297,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z450 65),Z3860,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1169 u21 21),Z4945,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z2294 37),Z6763,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2977 121),Z7678,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z619,Z4172,Z619,Z619⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5129,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u40 Z2449 40),Z6928,(R u40 Z2449 40),(R u40 Z2449 40)⟩,Z3251⟩,⟨⟨Z768,(R Z4500 u56 56),Z768,Z768⟩,⟨Z1631,Z5298,Z1631,Z1631⟩,⟨Z2661,(R (R Z7125 u30 30) u94 94),Z2661,Z2661⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z801 u8 8),Z4580,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R Z1734 u33 33) u38 38),Z5361,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨Z2691,Z7176,Z2691,Z2691⟩⟩,⟨⟨Z287,Z3716,Z287,Z287⟩,⟨(R u18 Z1004 18),(R Z4806 u8 8),(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨(R u57 Z2074 57),Z5778,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2887,(R (R Z7378 u44 44) u108 108),Z2887,Z2887⟩⟩,⟨⟨Z504,(R Z3976 u8 8),Z504,Z504⟩,⟨Z1203,Z5030,Z1203,Z1203⟩,⟨(R Z2354 u38 38),Z6827,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3110 57),(R (R Z7748 u44 44) u108 108),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z682,Z4280,Z682,Z682⟩,⟨(R u91 Z1423 91),Z5173,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2537,(R (R Z7016 u44 44) u108 108),Z2537,Z2537⟩,Z3292⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3546,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z819,Z4644,Z819,Z819⟩,⟨(R u40 (R u35 Z1819 35) 40),Z5409,(R u40 (R u35 Z1819 35) 40),(R u40 (R u35 Z1819 35) 40)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7234,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z347 u69 69),Z3784,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1041 u82 82),(R Z4865 u8 8),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2148,Z5866,Z2148,Z2148⟩,⟨(R u57 Z2916 57),Z7449,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4033 u8 8) u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1238,Z5074,Z1238,Z1238⟩,⟨Z2386,(R (R Z6864 u44 44) u108 108),Z2386,Z2386⟩,⟨Z3166,Z7765,Z3166,Z3166⟩⟩,⟨⟨Z715,Z4364,Z715,Z715⟩,⟨(R u27 Z1554 27),Z5192,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2581,(R (R Z7046 u44 44) u108 108),Z2581,Z2581⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u18 Z887 18),(R Z4712 u56 56),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5567,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2794,(R (R Z7274 u44 44) u108 108),Z2794,Z2794⟩⟩,⟨⟨(R Z402 u104 104),Z3823,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u18 Z1114 18),Z4905,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R (R Z2193 u44 44) u59 59),Z6744,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u57 Z2949 57),Z7649,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z593,Z4116,Z593,Z593⟩,⟨Z1307,Z5103,Z1307,Z1307⟩,⟨Z2429,Z6882,Z2429,Z2429⟩,⟨(R Z3207 u94 94),(R (R Z7831 u44 44) u108 108),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z742,Z4444,Z742,Z742⟩,⟨(R u91 Z1592 91),Z5245,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2641 u99 99) u123 123),Z7108,(R (R Z2641 u99 99) u123 123),(R (R Z2641 u99 99) u123 123)⟩,Z3351⟩⟩,⟨⟨⟨Z186,Z3642,Z186,Z186⟩,⟨(R u91 Z964 91),(R Z4766 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1938 101),Z5690,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2834,Z7338,Z2834,Z2834⟩⟩,⟨⟨Z463,Z3864,Z463,Z463⟩,⟨(R u85 Z1175 85),Z4979,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z2310 101),(R (R Z6772 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2981 121),(R (R Z7691 u30 30) u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z643,Z4188,Z643,Z643⟩,⟨(R u91 Z1387 91),Z5133,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2458 u44 44),Z6942,(R Z2458 u44 44),(R Z2458 u44 44)⟩,(R Z3260 u123 123)⟩,⟨⟨Z773,Z4516,Z773,Z773⟩,⟨Z1642,Z5310,Z1642,Z1642⟩,⟨(R Z2670 u56 56),Z7132,(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3469,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z806,Z4592,Z806,Z806⟩,⟨Z1752,Z5376,Z1752,Z1752⟩,⟨Z2696,Z7182,Z2696,Z2696⟩⟩,⟨⟨(R Z294 u69 69),Z3722,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1014,(R Z4840 u8 8),Z1014,Z1014⟩,⟨(R u121 Z2100 121),(R Z5785 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2894,(R (R Z7382 u44 44) u108 108),Z2894,Z2894⟩⟩,⟨⟨Z509,(R Z3992 u8 8),Z509,Z509⟩,⟨(R (R Z1225 u8 8) u56 56),Z5048,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2368,(R (R Z6834 u30 30) u94 94),Z2368,Z2368⟩,⟨(R u57 Z3118 57),(R (R Z7752 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4300 u56 56),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u91 Z1427 91),Z5177,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2553,(R (R Z7020 u44 44) u108 108),Z2553,Z2553⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3563,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z823,(R Z4660 u56 56),Z823,Z823⟩,⟨(R u40 (R u35 Z1825 35) 40),(R Z5439 u56 56),(R u40 (R u35 Z1825 35) 40),(R u40 (R u35 Z1825 35) 40)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R (R Z7241 u30 30) u44 44) u94 94) u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z352 u69 69),Z3791,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1073 85),(R Z4874 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z2161,(R (R Z6724 u44 44) u108 108),Z2161,Z2161⟩,⟨(R u57 Z2926 57),(R (R Z7471 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4048 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1242,Z5082,Z1242,Z1242⟩,⟨Z2398,(R (R Z6868 u44 44) u108 108),Z2398,Z2398⟩,⟨(R Z3180 u30 30),(R (R Z7819 u44 44) u108 108),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R Z721 u94 94),Z4384,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1564 27),Z5201,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2590 u82 82),Z7051,(R Z2590 u82 82),(R Z2590 u82 82)⟩,Z3314⟩⟩,⟨⟨⟨Z141,Z3596,Z141,Z141⟩,⟨(R u18 Z896 18),Z4728,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u101 Z1890 101),Z5591,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2801,Z7279,Z2801,Z2801⟩⟩,⟨⟨Z406,Z3835,Z406,Z406⟩,⟨Z1137,Z4921,Z1137,Z1137⟩,⟨(R (R (R Z2221 u99 99) u108 108) u123 123),(R (R Z6753 u30 30) u94 94),(R (R (R Z2221 u99 99) u108 108) u123 123),(R (R (R Z2221 u99 99) u108 108) u123 123)⟩,⟨(R u57 Z2953 57),(R (R Z7669 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z608,Z4132,Z608,Z608⟩,⟨(R (R (R Z1355 u82 82) u89 89) u94 94),Z5109,(R (R (R Z1355 u82 82) u89 89) u94 94),(R (R (R Z1355 u82 82) u89 89) u94 94)⟩,⟨Z2433,(R (R Z6906 u30 30) u94 94),Z2433,Z2433⟩,⟨Z3211,Z7837,Z3211,Z3211⟩⟩,⟨⟨Z752,Z4460,Z752,Z752⟩,⟨Z1606,Z5261,Z1606,Z1606⟩,⟨(R (R Z2646 u99 99) u123 123),Z7114,(R (R Z2646 u99 99) u123 123),(R (R Z2646 u99 99) u123 123)⟩,Z3372⟩⟩,⟨⟨⟨Z190,Z3663,Z190,Z190⟩,⟨(R u91 Z973 91),(R Z4775 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1957 u104 104),Z5700,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2841,(R (R Z7347 u30 30) u94 94),Z2841,Z2841⟩⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,⟨Z1180,Z4986,Z1180,Z1180⟩,⟨(R u101 Z2317 101),Z6776,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3073 u44 44) u59 59),(R (R Z7695 u30 30) u94 94),(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩,⟨⟨(R Z665 u69 69),Z4224,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1394,Z5137,Z1394,Z1394⟩,⟨Z2477,Z6977,Z2477,Z2477⟩,Z3265⟩,⟨⟨Z777,Z4532,Z777,Z777⟩,⟨Z1652,Z5330,Z1652,Z1652⟩,⟨Z2676,Z7136,Z2676,Z2676⟩,Z3432⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30630 ok30630)
