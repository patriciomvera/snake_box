import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s27089 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157564759124213952) (lf 57349) (lf 57349)) (node (lf 10920940896786848227366) (lf 1144039662764933220) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1646665) (lf 90169885884436) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 1071946878650351652) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288604687) (lf 3178821) (lf 3288604687) (lf 3288604687)) (node (lf 12886352046) (lf 1144037459110920220) (lf 12886352046) (lf 12886352046)) (node (lf 16040845519) (lf 140750105870396) (lf 16040845519) (lf 16040845519)) (lf 1135037413930598604)) (node (node (lf 85231410240267290920763402) (lf 3473791) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622825) (lf 9371900862525073948744) (lf 16711622825) (lf 16711622825)) (node (lf 103972048137830297584074776) (lf 693631313797922828) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 8121131109)) (node (node (lf 4362346525) (lf 900827139535339566) (lf 4362346525) (lf 4362346525)) (node (lf 17114325179) (lf 1112492472791433248) (lf 17114325179) (lf 17114325179)) (node (lf 53332690018337) (lf 693635711844433940) (lf 53332690018337) (lf 53332690018337)) (lf 139105067180253))) (node (node (node (lf 1597587) (lf 3244303) (lf 1597587) (lf 1597587)) (node (lf 15704899746) (lf 7822320290746845429784) (lf 15704899746) (lf 15704899746)) (node (lf 15570903238) (lf 10335420442) (lf 15570903238) (lf 15570903238)) (node (lf 66527500738601) (lf 891820484265033796) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7748434236364146507923) (lf 3359063) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 954862082686615596) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327672078421) (lf 130855172161606) (lf 64327672078421) (lf 64327672078421)) (lf 1144045712696983726)) (node (node (lf 51129237069845) (lf 4496654364) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026805) (lf 9372063005305799114848) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605853) (lf 792710506137124876) (lf 68725718605853) (lf 68725718605853)) (lf 16443547829)) (node (node (lf 123158188531864) (lf 1144021519816441908) (lf 123158188531864) (lf 123158188531864)) (node (lf 141300197744801) (lf 135802840088644) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345474209) (lf 882786896731209748) (lf 141302345474209) (lf 141302345474209)) (lf 9335178535360133824700))) (node (node (node (lf 882795696851353733) (lf 3277083) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1433647) (lf 98959536521244) (lf 1433647) (lf 1433647)) (node (lf 1925315) (lf 122056528871456) (lf 1925315) (lf 1925315)) (node (lf 1049465172316979368) (lf 129749620555856) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 954846693886673028) (lf 3514795) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564857) (lf 1117002666804314156) (lf 1564857) (lf 1564857)) (node (lf 1761367) (lf 127558113624156) (lf 1761367) (lf 1761367)) (lf 7315726417)) (node (node (lf 1302559) (lf 878307491057238046) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 13154803780) (lf 68723570810925) (lf 68723570810925)) (node (lf 1008927827197329612) (lf 990868890010189836) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 113643749955258445145505848)) (node (node (lf 88255274414894044026257412) (lf 1144021520621748288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 87970325725196) (lf 565315) (lf 565315)) (node (lf 107598678076773038304280612) (lf 891797393983979546) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 9445881518900173848766))) (node (node (node (lf 13691363460) (lf 3473717) (lf 13691363460) (lf 13691363460)) (node (lf 131403384938639) (lf 1135006070465789980) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906611405) (lf 103365904662576) (lf 15906611405) (lf 15906611405)) (lf 2056427)) (node (node (lf 14429642887) (lf 3252619) (lf 14429642887) (lf 14429642887)) (node (lf 3825639465) (lf 9371846808334429126708) (lf 3825639465) (lf 3825639465)) (node (lf 66526963769431) (lf 639588118269378572) (lf 66526963769431) (lf 66526963769431)) (lf 2056437)) (node (node (lf 122608365609119) (lf 1116999921246863400) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564735) (lf 1112492471449255948) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 8560081961807954444302) (lf 140202833862815) (lf 140202833862815)) (lf 17114816747)) (node (node (lf 3154452519) (lf 1135023667417153620) (lf 3154452519) (lf 3154452519)) (node (lf 7822338331541218279556) (lf 87970459942926) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134705543946405) (lf 1071944679627030560) (lf 134705543946405) (lf 134705543946405)) (lf 8658034785)))) (node (node (node (node (lf 286727) (lf 3260675) (lf 286727) (lf 286727)) (node (lf 128104984289447) (lf 1135043458626453624) (lf 128104984289447) (lf 128104984289447)) (node (lf 48933703852103) (lf 9932767252) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 8560172052492199690288) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088333) (lf 3293509) (lf 5436088333) (lf 5436088333)) (node (lf 483379) (lf 9371846796239801221150) (lf 483379) (lf 483379)) (node (lf 663625) (lf 120959433146436) (lf 663625) (lf 663625)) (lf 8523735147)) (node (node (lf 120409073901723) (lf 878300893584719896) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638710399003) (lf 8412724213885960978504) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376087579) (lf 6936696424625011425292) (lf 6376087579) (lf 6376087579)) (lf 8389566517)) (node (node (lf 6509830169) (lf 1135014320159031342) (lf 6509830169) (lf 6509830169)) (node (lf 1581121) (lf 1112510064977739808) (lf 1581121) (lf 1581121)) (node (lf 53332555800657) (lf 7231844334202947633172) (lf 53332555800657) (lf 53332555800657)) (lf 141304224719069))) (node (node (node (lf 1409392645) (lf 3178773) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350181) (lf 9150485864056349065240) (lf 33538393350181) (lf 33538393350181)) (node (lf 876623) (lf 127553684439066) (lf 876623) (lf 876623)) (node (lf 136904835916005) (lf 1044942872669454404) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46732801155093) (lf 3195229) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 1135006070465789996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330785989) (lf 14898937936) (lf 121510330785989) (lf 121510330785989)) (lf 9372022478413690945710)) (node (node (lf 18143888187405) (lf 107214866432028) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504365) (lf 12013633548) (lf 33539064504365) (lf 33539064504365)) (node (lf 105180088500219139439820828) (lf 882782498147827724) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 974951)) (node (node (lf 15235063971) (lf 1008913531397734458) (lf 15235063971) (lf 15235063971)) (node (lf 141300197728433) (lf 1112519962998456388) (lf 141300197728433) (lf 141300197728433)) (node (lf 140752589668512) (lf 1044916484390387732) (lf 140752589668512) (lf 140752589668512)) (lf 115457138711704186634747966))) (node (node (node (lf 11208351879) (lf 3227941) (lf 11208351879) (lf 11208351879)) (node (lf 11879702671) (lf 116553870049308) (lf 11879702671) (lf 11879702671)) (node (lf 6241787981) (lf 140748226822176) (lf 6241787981) (lf 6241787981)) (node (lf 1925227) (lf 1071978764487606352) (lf 1925227) (lf 1925227))) (node (node (lf 954862087250813060) (lf 3457381) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564851) (lf 1135030259721961516) (lf 1564851) (lf 1564851)) (node (lf 122609976631495) (lf 127558247841886) (lf 122609976631495) (lf 122609976631495)) (lf 7315529777)) (node (node (lf 52228882915343) (lf 1116999920575774750) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714830349899919622172) (lf 974928) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1135030266232471756) (lf 8781695091172493295628) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 9445854497302812360888)) (node (node (lf 125906229436579) (lf 1026930679290298440) (lf 125906229436579) (lf 125906229436579)) (node (lf 1728707) (lf 107761535320076) (lf 1728707) (lf 1728707)) (node (lf 130307497681093) (lf 792721500716531744) (lf 130307497681093) (lf 130307497681093)) (lf 8658083965))) (node (node (node (lf 1171471) (lf 3473719) (lf 1171471) (lf 1171471)) (node (lf 26941189365801) (lf 1135012667535654940) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376005711) (lf 11811881008) (lf 6376005711) (lf 6376005711)) (lf 7315742765)) (node (node (lf 10330428900450345598996) (lf 3449251) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362543129) (lf 7822320312737077985344) (lf 4362543129) (lf 4362543129)) (node (lf 66526426882073) (lf 5682263784414951669772) (lf 66526426882073) (lf 66526426882073)) (lf 2056439)) (node (node (lf 122608365592719) (lf 107215269134380) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523358271) (lf 1071955127001006092) (lf 8523358271) (lf 8523358271)) (node (lf 8265145767599913156766) (lf 8707745986390446866446) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9372081034554964132026)) (node (node (lf 11745435815) (lf 1117010368419266646) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 107761669537806) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 792723699739787300) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 141304359002361)))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 1106053) (lf 1106053)) (node (lf 128105521225897) (lf 900803493189877784) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729796874309) (lf 129752305074196) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498665) (lf 1044931877553176624) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1204243) (lf 3227975) (lf 1204243) (lf 1204243)) (node (lf 1466515) (lf 8412616109902717845544) (lf 1466515) (lf 1466515)) (node (lf 14698586323) (lf 130855037943876) (lf 14698586323) (lf 14698586323)) (lf 8523735087)) (node (node (lf 119859250946194) (lf 954870333587488792) (lf 119859250946194) (lf 119859250946194)) (node (lf 105016045559963) (lf 9150611991234194735176) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853147) (lf 8781370831999322030092) (lf 14832853147) (lf 14832853147)) (lf 16980582645)) (node (node (lf 123705863954585) (lf 900827139937992756) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268288241712) (lf 1112516663121346608) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 53332555735073) (lf 738671708118220820) (lf 53332555735073) (lf 53332555735073)) (lf 141304224522429))) (node (node (node (lf 4630683653) (lf 3375385) (lf 4630683653) (lf 4630683653)) (node (lf 59927477755949) (lf 9150548914451132366872) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695949) (lf 90170691190816) (lf 1695949) (lf 1695949)) (node (lf 136904835915945) (lf 1062957271447437380) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 83418980840616371454885892) (lf 3162463) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516153) (lf 1116998268757737516) (lf 516153) (lf 516153)) (node (lf 121510330671253) (lf 17180917840) (lf 121510330671253) (lf 121510330671253)) (lf 7449976881)) (node (node (lf 51129505521677) (lf 123158389325852) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860077) (lf 16577052686) (lf 68723570860077) (lf 68723570860077)) (node (lf 105181121531399715324264476) (lf 891789697402585100) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 2023655)) (node (node (lf 29140078370853) (lf 900827140743299136) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197695649) (lf 140754065293392) (lf 141300197695649) (lf 141300197695649)) (node (lf 15772475619) (lf 8707854076080038838292) (lf 15772475619) (lf 15772475619)) (lf 141304358887647))) (node (node (node (lf 891803995751956615) (lf 3457321) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 105015240155279) (lf 126450682658844) (lf 105015240155279) (lf 105015240155279)) (node (lf 7315497029) (lf 108862657576996) (lf 7315497029) (lf 7315497029)) (node (lf 16040960235) (lf 1071986461069115472) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893331) (lf 3244397) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 1144052852273938476) (lf 1564823) (lf 1564823)) (node (lf 1108003719927611542) (lf 129757942218856) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8657707057)) (node (node (lf 88521357615255) (lf 878300894658461736) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021045) (lf 15839158380) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701855) (lf 6936642382528994508814) (lf 69825498701855) (lf 69825498701855)) (lf 2056315)) (node (node (lf 125906229436549) (lf 1144024264971190283) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943860034904130) (lf 120955675049996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 130307766132933) (lf 8560172043696106668064) (lf 130307766132933) (lf 130307766132933)) (lf 70927023808577))) (node (node (node (lf 95668115988614) (lf 3309885) (lf 95668115988614) (lf 95668115988614)) (node (lf 401453) (lf 1026930672914726940) (lf 401453) (lf 401453)) (node (lf 7449731143) (lf 129754184122416) (lf 7449731143) (lf 7449731143)) (lf 68726792429613)) (node (node (lf 88520954929301) (lf 3187075) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953526453) (lf 9150593972437638709312) (lf 12953526453) (lf 12953526453)) (node (lf 48933972287513) (lf 666609716033650700) (lf 48933972287513) (lf 48933972287513)) (lf 2056403)) (node (node (lf 8191210140627843104910) (lf 117660831105068) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341871) (lf 1112485874513608718) (lf 8523341871) (lf 8523341871)) (node (lf 9371950412022486253726) (lf 1062927584633421838) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926889361469)) (node (node (lf 15503515811) (lf 1035951072684589152) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 120955809267726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616135) (lf 882795692287361060) (lf 61029942616135) (lf 61029942616135)) (lf 141304358772929)))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 1204359) (lf 1204359)) (node (lf 1044936280432255142) (lf 1026904284635299864) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 127556839325892) (lf 96767358402586) (lf 127556839325892) (lf 127556839325892)) (node (lf 66527500754985) (lf 8707908134668730171440) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161191059) (lf 3195211) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 9150611973642008690728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8043744303020015894674) (lf 120959567364166) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140203773452495)) (node (node (lf 33537319477275) (lf 1135014318682636312) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819325083) (lf 9372062992111659581512) (lf 12819325083) (lf 12819325083)) (node (lf 14698569883) (lf 738667310071709708) (lf 14698569883) (lf 14698569883)) (lf 16980549861)) (node (node (lf 123156108132504) (lf 1026927929504596020) (lf 123156108132504) (lf 123156108132504)) (node (lf 96718788228420168508112928) (lf 1112519962461585468) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 106390194929471083827036192) (lf 8117360107336654782484) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 139104127525053))) (node (node (node (lf 13221601413) (lf 3522841) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 92361929850908) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695939) (lf 108862389141536) (lf 1695939) (lf 1695939)) (node (lf 128108474212521) (lf 1071965570347958342) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117108257235077) (lf 3318163) (lf 117108257235077) (lf 117108257235077)) (node (lf 516119) (lf 963880277192015916) (lf 516119) (lf 516119)) (node (lf 990909030104334484) (lf 15838576728) (lf 990909030104334484) (lf 990909030104334484)) (lf 8657952849)) (node (node (lf 51131384569877) (lf 138551552344092) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311925) (lf 16577200160) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890928845) (lf 1044912086343876620) (lf 123709890928845) (lf 123709890928845)) (lf 113643749955258445950943320)) (node (node (lf 55528357404677) (lf 1026927930309902400) (lf 55528357404677) (lf 55528357404677)) (node (lf 9445602264933595545760) (lf 1112519965414375528) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 59930430971973) (lf 792718202718519322) (lf 59930430971973) (lf 59930430971973)) (lf 140203773386943))) (node (node (node (lf 1155085) (lf 3440943) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 837768490630152220) (lf 16040452263) (lf 16040452263)) (node (lf 7315496973) (lf 122056797306916) (lf 7315496973) (lf 7315496973)) (lf 16040943843)) (node (node (lf 10671546515) (lf 3457393) (lf 10671546515) (lf 10671546515)) (node (lf 2023575) (lf 9297996781644673400884) (lf 2023575) (lf 2023575)) (node (lf 48934106603593) (lf 140753327095916) (lf 48934106603593) (lf 48934106603593)) (lf 1007733)) (node (node (lf 88521357582479) (lf 954870334661230632) (lf 88521357582479) (lf 88521357582479)) (node (lf 1135012671898730676) (lf 1112467182681440268) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 123710025195735) (lf 8117261024846317568014) (lf 123710025195735) (lf 123710025195735)) (lf 17114833147)) (node (node (lf 8412526037914533249156) (lf 1008922877850550356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713432342661) (lf 130851279847436) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108474179749) (lf 87966836457504) (lf 128108474179749) (lf 128108474179749)) (lf 8658067577))) (node (node (node (lf 927837191354310790) (lf 3440961) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 106114751783081) (lf 1026937269984591900) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449731087) (lf 120958896275516) (lf 7449731087) (lf 7449731087)) (lf 1135037413930598604)) (node (node (lf 101165338640532) (lf 3359103) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526441) (lf 9372062987713613070400) (lf 12953526441) (lf 12953526441)) (node (lf 66526963769369) (lf 5903651734897633214476) (lf 66526963769369) (lf 66526963769369)) (lf 1728691)) (node (node (lf 2214846493) (lf 138551552344108) (lf 2214846493) (lf 2214846493)) (node (lf 12953575583) (lf 1071955127537877012) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329693) (lf 9445777878926756741134) (lf 70925010329693) (lf 70925010329693)) (lf 114852675792886373586534460)) (node (node (lf 1384489) (lf 1144037463741677664) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093634) (lf 130851414065166) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131407277777095) (lf 990882084149657636) (lf 131407277777095) (lf 131407277777095)) (lf 141303956119745))))) (node (node (node (node (node (lf 155653) (lf 1157564758855778496) (lf 155653) (lf 155653)) (node (lf 10920940896786848227364) (lf 1117019164512288870) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 44535120453701) (lf 96766955749396) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394278) (lf 7231970450385677025328) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436088335) (lf 3195205) (lf 5436088335) (lf 5436088335)) (node (lf 105564995961000) (lf 1117018059967332380) (lf 105564995961000) (lf 105564995961000)) (node (lf 14966972559) (lf 108864805060676) (lf 14966972559) (lf 14966972559)) (lf 138554371768524)) (node (node (lf 85232590831888008332066826) (lf 3539327) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622809) (lf 8265105225299742343240) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 693631314334793740) (lf 1794139) (lf 1794139)) (lf 8121131093)) (node (node (lf 6509830173) (lf 963877534318641198) (lf 6509830173) (lf 6509830173)) (node (lf 12819226783) (lf 98417028759584) (lf 12819226783) (lf 12819226783)) (node (lf 70925010329681) (lf 693635712381304852) (lf 70925010329681) (lf 70925010329681)) (lf 139105067180221))) (node (node (node (lf 1597603) (lf 3260687) (lf 1597603) (lf 1597603)) (node (lf 15704998062) (lf 7896107267041817853976) (lf 15704998062) (lf 15704998062)) (node (lf 15570903236) (lf 10335485978) (lf 15570903236) (lf 15570903236)) (node (lf 8121032777) (lf 9445624786226239815748) (lf 8121032777) (lf 8121032777))) (node (node (lf 1220629) (lf 3211609) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 963869282075574316) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133264076821) (lf 140750776959046) (lf 51133264076821) (lf 51133264076821)) (lf 1076488969238724782)) (node (node (lf 33537051025421) (lf 13086588956) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026797) (lf 9372081019704308629600) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555767837) (lf 8707655913298387664908) (lf 53332555767837) (lf 53332555767837)) (lf 16443416757)) (node (node (lf 1335331) (lf 878307492936286266) (lf 1335331) (lf 1335331)) (node (lf 106115557171377) (lf 1112511166905303108) (lf 106115557171377) (lf 106115557171377)) (node (lf 140752589668572) (lf 8117450179329202356244) (lf 140752589668572) (lf 140752589668572)) (lf 9445872510601273245884))) (node (node (node (lf 1105927) (lf 3326235) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122137102) (lf 102258474057756) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925339) (lf 127554087092256) (lf 1925339) (lf 1925339)) (node (lf 9150634525732254580904) (lf 130849266401360) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 954862087250813074) (lf 3539297) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1515687) (lf 1144024264971190316) (lf 1515687) (lf 1515687)) (node (lf 52232775721031) (lf 129757136912476) (lf 52232775721031) (lf 52232775721031)) (lf 7315726385)) (node (node (lf 18144022454287) (lf 954870333990141982) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810909) (lf 16577495108) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135030266232520916) (lf 8191345237617185357836) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141303956283625)) (node (node (lf 88255274414894044227608580) (lf 954873085252239432) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 581699) (lf 90169349013516) (lf 581699) (lf 581699)) (node (lf 130307766132963) (lf 990876586591518746) (lf 130307766132963) (lf 130307766132963)) (lf 9408965512754617893054))) (node (node (node (lf 13691363460) (lf 3506485) (lf 13691363460) (lf 13691363460)) (node (lf 131404458745999) (lf 1144013269854748700) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832738445) (lf 107763951239216) (lf 14832738445) (lf 14832738445)) (lf 1941613)) (node (node (lf 7895918115861830975622) (lf 3375481) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 9150611980239078457396) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348761) (lf 8117206980551277395980) (lf 53332287348761) (lf 53332287348761)) (lf 2007267)) (node (node (lf 87421577519247) (lf 1135014319756378152) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592315) (lf 135799081926668) (lf 4362592315) (lf 4362592315)) (node (lf 122610245099679) (lf 8707655914397899292686) (lf 122610245099679) (lf 122610245099679)) (lf 17114816731)) (node (node (lf 6912548903) (lf 1144030866671910996) (lf 6912548903) (lf 6912548903)) (node (lf 8412634141899923931268) (lf 90169483231246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229124) (lf 8191345248612301635616) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 8658034753)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 101716705222821) (lf 1144050657881211000) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729796874311) (lf 9932832788) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 891809489148756016) (lf 1908841) (lf 1908841))) (node (node (lf 5436219405) (lf 3342661) (lf 5436219405) (lf 5436219405)) (node (lf 1482931) (lf 9371954882630858309662) (lf 1482931) (lf 1482931)) (node (lf 794705) (lf 122058944790596) (lf 794705) (lf 794705)) (lf 7449960495)) (node (node (lf 102265185853586) (lf 878304192119652376) (lf 102265185853586) (lf 102265185853586)) (node (lf 11585104751533025091634) (lf 9150593976835685220424) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967087323) (lf 7305631306099873546252) (lf 14967087323) (lf 14967087323)) (lf 7852564565)) (node (node (lf 53330676293657) (lf 1144021519413788718) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862567473) (lf 1112511164489383968) (lf 70922862567473) (lf 70922862567473)) (node (lf 70925010313305) (lf 720657309608706068) (lf 70925010313305) (lf 70925010313305)) (lf 141304224719037))) (node (node (node (lf 2483134469) (lf 3227925) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 9371846792941266337816) (lf 26941055082509) (lf 26941055082509)) (node (lf 745539) (lf 129752707727386) (lf 745539) (lf 745539)) (node (lf 128108608659657) (lf 1062957271447371844) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 46732801187861) (lf 3244381) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 864793387331960876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330785941) (lf 15570108496) (lf 121510330785941) (lf 121510330785941)) (lf 7449976937)) (node (node (lf 33537319477269) (lf 107215269134364) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064504349) (lf 9396215820) (lf 33539064504349) (lf 33539064504349)) (node (lf 105181121531399715726983196) (lf 8117450174931155845132) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 974935)) (node (node (lf 1368227) (lf 1116999922454822970) (lf 1368227) (lf 1368227)) (node (lf 141300197728417) (lf 1112519963132674118) (lf 141300197728417) (lf 141300197728417)) (node (lf 140752589652128) (lf 1071938082557263892) (lf 140752589652128) (lf 140752589652128)) (lf 115457138711704186634616894))) (node (node (node (lf 13355835527) (lf 3309861) (lf 13355835527) (lf 13355835527)) (node (lf 16040468655) (lf 117653515894812) (lf 16040468655) (lf 16040468655)) (node (lf 7315529805) (lf 96768029491236) (lf 7315529805) (lf 7315529805)) (node (lf 7449976939) (lf 1062977062656868432) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080579607) (lf 3359079) (lf 2080579607) (lf 2080579607)) (node (lf 1466535) (lf 1144037459110920236) (lf 1466535) (lf 1466535)) (node (lf 122609976533143) (lf 129757271130206) (lf 122609976533143) (lf 122609976533143)) (lf 8657903697)) (node (node (lf 52231030431759) (lf 1135014319085289502) (lf 52231030431759) (lf 52231030431759)) (node (lf 95509714816837451367415836) (lf 2023504) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1826911) (lf 5682263785514463297550) (lf 1826911) (lf 1826911)) (lf 1153058410315284664)) (node (node (lf 99517145063557) (lf 1035937878545055816) (lf 99517145063557) (lf 99517145063557)) (node (lf 1859779) (lf 108861046964236) (lf 1859779) (lf 1859779)) (node (lf 130307497681061) (lf 8560081971703559094304) (lf 130307497681061) (lf 130307497681061)) (lf 70927023841345))) (node (node (node (lf 2080497671) (lf 3359035) (lf 2080497671) (lf 2080497671)) (node (lf 3288719401) (lf 1144019866924613660) (lf 3288719401) (lf 3288719401)) (node (lf 7449747535) (lf 120958090969136) (lf 7449747535) (lf 7449747535)) (lf 8389501029)) (node (node (lf 84628054252200188107210772) (lf 3473785) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120705081) (lf 8265042170506912530496) (lf 8120705081) (lf 8120705081)) (node (lf 53332287332425) (lf 5903624713299868942348) (lf 53332287332425) (lf 53332287332425)) (lf 2023651)) (node (node (lf 7010483411371519295630) (lf 109955995164716) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341807) (lf 1112519959240359948) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161194654) (lf 990869989521752078) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 2072701)) (node (node (lf 11342766215) (lf 1135024766928781398) (lf 11342766215) (lf 11342766215)) (node (lf 56630687899719) (lf 108861181181966) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074083391570215076) (lf 792723700276658212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 141304359002337)))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123428) (lf 954846689523630104) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57730333745221) (lf 130851816718356) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121032807) (lf 1062946276331094064) (lf 8121032807) (lf 8121032807))) (node (node (lf 1812111379) (lf 3260743) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 8486403086197690269736) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 140750642741316) (lf 14295916691) (lf 14295916691)) (lf 69826438324327)) (node (node (lf 981886983952621714) (lf 963877532842246168) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12685107355) (lf 9371972920119112007752) (lf 12685107355) (lf 12685107355)) (node (lf 14967070931) (lf 6493992581253686394892) (lf 14967070931) (lf 14967070931)) (lf 16712114405)) (node (node (lf 123708011454623) (lf 954870335466537012) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268288241696) (lf 1112519961656279088) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 70925010313249) (lf 8707601874500905631764) (lf 70925010313249) (lf 70925010313249)) (lf 139104664527069))) (node (node (node (lf 4630814725) (lf 3408153) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 9150593950447406153752) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679555) (lf 96767761055776) (lf 1679555) (lf 1679555)) (node (lf 128108608430249) (lf 1153029265337024580) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 83418980840616371656237060) (lf 3211615) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 466983) (lf 1135012667535654956) (lf 466983) (lf 466983)) (node (lf 134705007206549) (lf 14764703832) (lf 134705007206549) (lf 134705007206549)) (lf 8657952873)) (node (node (lf 51131384602653) (lf 125357412614172) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860061) (lf 12013748250) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890978005) (lf 76971720179724) (lf 123709890978005) (lf 123709890978005)) (lf 2023639)) (node (node (lf 55528357437477) (lf 954870336271843392) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197630113) (lf 135804584968280) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 6936696432321592819738) (lf 15504007331) (lf 15504007331)) (lf 141304358887615))) (node (node (node (lf 106507) (lf 3522857) (lf 106507) (lf 106507)) (node (lf 131404458762415) (lf 136347495268380) (lf 131404458762415) (lf 131404458762415)) (node (lf 5167947789) (lf 11006509092) (lf 5167947789) (lf 5167947789)) (node (lf 15906726115) (lf 1153052355081388112) (lf 15906726115) (lf 15906726115))) (node (node (lf 10671562903) (lf 3309933) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 9371846805035894243374) (lf 2023615) (lf 2023615)) (node (lf 1108007568553853078) (lf 130857453863016) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 13577380159482921549872)) (node (node (lf 88521357615247) (lf 878304193193394216) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472885) (lf 16577822828) (lf 139101174472885) (lf 139101174472885)) (node (lf 105785658228184424664186958) (lf 666610815545278478) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 8523849851)) (node (node (lf 810740302977712260) (lf 1144024264971190339) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 97926090784102505085681668) (lf 122055186694156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132901) (lf 8707745996286051516448) (lf 130307766132901) (lf 130307766132901)) (lf 8658083937))) (node (node (node (lf 113260302033030) (lf 3350935) (lf 113260302033030) (lf 113260302033030)) (node (lf 4362477609) (lf 1035937872303685660) (lf 4362477609) (lf 4362477609)) (node (lf 5302181903) (lf 130853695766576) (lf 5302181903) (lf 5302181903)) (lf 110016824868412175078228012)) (node (node (lf 101715631349909) (lf 3219847) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622761) (lf 9298167925027583557696) (lf 12416622761) (lf 12416622761)) (node (lf 66526426865689) (lf 666609716570521612) (lf 66526426865689) (lf 66526426865689)) (lf 2056371)) (node (node (lf 8191210140627843072142) (lf 123158389325868) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341855) (lf 98415820800014) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 1071934784022380558) (lf 1843297) (lf 1843297)) (lf 68726792364093)) (node (node (lf 11745419399) (lf 1117015865977405536) (lf 11745419399) (lf 11745419399)) (node (lf 98531217821735768159698950) (lf 122055320911886) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798886) (lf 8707745998485074772004) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304224751841)))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 1335431) (lf 1335431)) (node (lf 1044936280432255140) (lf 1026904284635430936) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 13490503876) (lf 103364428267546) (lf 13490503876) (lf 13490503876)) (node (lf 8121032805) (lf 8781695110963702595632) (lf 8121032805) (lf 8121032805))) (node (node (lf 10403111059) (lf 3244363) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 9150620980841263448104) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 122059079008326) (lf 1744981) (lf 1744981)) (lf 140203773452463)) (node (node (lf 51129505521691) (lf 1144021517937393688) (lf 51129505521691) (lf 51129505521691)) (node (lf 16845856923) (lf 9372081006510169096264) (lf 16845856923) (lf 16845856923)) (node (lf 16846119067) (lf 8707601870102859120652) (lf 16846119067) (lf 16846119067)) (lf 16980549845)) (node (node (lf 1008911880453079192) (lf 1035935128759353396) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691421857) (lf 1112497972765573188) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345490653) (lf 7231970434992514236436) (lf 141302345490653) (lf 141302345490653)) (lf 9445872513900345131196))) (node (node (node (lf 11074183301) (lf 3162395) (lf 11074183301) (lf 11074183301)) (node (lf 59927477723149) (lf 864783491727163420) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794255) (lf 10738073632) (lf 1794255) (lf 1794255)) (node (lf 136904835670185) (lf 1153030364848652358) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117110136316053) (lf 3342687) (lf 117110136316053) (lf 117110136316053)) (node (lf 319511) (lf 1008916274136809516) (lf 319511) (lf 319511)) (node (lf 1098999269653364884) (lf 15972810840) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8657952817)) (node (node (lf 51131384569869) (lf 139651063988252) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 12013928496) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218709) (lf 1062926485121794060) (lf 139103322218709) (lf 139103322218709)) (lf 113643749955258445950943288)) (node (node (lf 88253503491431971867082756) (lf 1035935129564659776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9445602264933595480224) (lf 78074720927756) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731139018789) (lf 8117360110635189665818) (lf 57731139018789) (lf 57731139018789)) (lf 9445881521099734106334))) (node (node (node (lf 3020136461) (lf 3375413) (lf 3020136461) (lf 3020136461)) (node (lf 12819226767) (lf 864790088797028380) (lf 12819226767) (lf 12819226767)) (node (lf 14832738501) (lf 127554355527716) (lf 14832738501) (lf 14832738501)) (lf 16846282987)) (node (node (lf 14429642899) (lf 3482023) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 9298023803242437673012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 66526426882133) (lf 140753461313646) (lf 66526426882133) (lf 66526426882133)) (lf 1007715)) (node (node (lf 122606352326807) (lf 1008913530189774888) (lf 122606352326807) (lf 122606352326807)) (node (lf 138551351550138) (lf 1112477078286237708) (lf 138551351550138) (lf 138551351550138)) (node (lf 140202833862871) (lf 6936696425724523053070) (lf 140202833862871) (lf 140202833862871)) (lf 16980599019)) (node (node (lf 1026919682161262724) (lf 1026937276360065108) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377215173) (lf 140746884644876) (lf 125908377215173) (lf 125908377215173)) (node (lf 134706081079493) (lf 990879885126402080) (lf 134706081079493) (lf 134706081079493)) (lf 70926889590849))) (node (node (node (lf 2214715405) (lf 3473729) (lf 2214715405) (lf 2214715405)) (node (lf 105564995961000) (lf 1135023662652096540) (lf 105564995961000) (lf 105564995961000)) (node (lf 14966972615) (lf 122058407919676) (lf 14966972615) (lf 14966972615)) (lf 138554371817700)) (node (node (lf 101165808427158) (lf 3383707) (lf 101165808427158) (lf 101165808427158)) (node (lf 12953526425) (lf 9372081002112122585152) (lf 12953526425) (lf 12953526425)) (node (lf 66526426767385) (lf 6493947545257412608012) (lf 66526426767385) (lf 66526426767385)) (lf 9224480056518695862450)) (node (node (lf 4362346527) (lf 139651063988268) (lf 4362346527) (lf 4362346527)) (node (lf 17114341567) (lf 135800021450778) (lf 17114341567) (lf 17114341567)) (node (lf 53332690051105) (lf 5903651739295679725588) (lf 53332690051105) (lf 53332690051105)) (lf 141304224768237)) (node (node (lf 57727649128485) (lf 1035953271707844708) (lf 57727649128485) (lf 57727649128485)) (node (lf 7896134315035445444742) (lf 140747018862606) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777063) (lf 999889283538616356) (lf 131407277777063) (lf 131407277777063)) (lf 1157564759124410592))))) (node (node (node (node (node (lf 286725) (lf 1157563659344150720) (lf 286725) (lf 286725)) (node (lf 97318121824421) (lf 1135033563021803622) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933166964805) (lf 103364025614356) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076843046387410583718) (lf 882802289357127728) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5436219407) (lf 3227973) (lf 5436219407) (lf 5436219407)) (node (lf 12886352040) (lf 1135043453861691420) (lf 12886352040) (lf 12886352040)) (node (lf 16040714383) (lf 13153992772) (lf 16040714383) (lf 16040714383)) (lf 1957999)) (node (node (lf 85232590957989897477251082) (lf 107212584484888) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9150449853405299277976) (lf 9150548940839411433544) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6376104027) (lf 8117261023746805940236) (lf 6376104027) (lf 6376104027)) (lf 8121131061)) (node (node (lf 53330676293661) (lf 1008913530592428078) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325167) (lf 135800424103968) (lf 17114325167) (lf 17114325167)) (node (lf 53332689952801) (lf 8117261028144852451348) (lf 53332689952801) (lf 53332689952801)) (lf 139105067049149))) (node (node (node (lf 873787397950718084) (lf 3326223) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15704998050) (lf 8265042148516679974936) (lf 15704998050) (lf 15704998050)) (node (lf 745549) (lf 120956614574106) (lf 745549) (lf 745549)) (node (lf 8121032745) (lf 107758045757508) (lf 8121032745) (lf 8121032745))) (node (node (lf 29139004497941) (lf 3277145) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996881045) (lf 1008905279020367916) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 720976) (lf 48933972254741) (lf 48933972254741)) (lf 1144045712696787118)) (node (node (lf 51129237069837) (lf 107214061027356) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026781) (lf 9372081032898448162936) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 7231970430594467725324) (lf 68725718556701) (lf 68725718556701)) (lf 991351)) (node (node (lf 11208532131) (lf 954870335869190202) (lf 11208532131) (lf 11208532131)) (node (lf 106115557171361) (lf 1044942877702815812) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709958095008) (lf 81369766690836) (lf 123709958095008) (lf 123709958095008)) (lf 2089087))) (node (node (node (lf 4764852231) (lf 3391773) (lf 4764852231) (lf 4764852231)) (node (lf 11879702695) (lf 105557411594268) (lf 11879702695) (lf 11879702695)) (node (lf 1053962173398220994) (lf 129753110380576) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1117020816129196200) (lf 1044956066809086032) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7822230218758660702340) (lf 3391845) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515671) (lf 1026937269984591916) (lf 1515671) (lf 1515671)) (node (lf 103367511432038939215151126) (lf 130856648556636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8657936465)) (node (node (lf 52229017165851) (lf 1008913529518686238) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570745373) (lf 655411) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135030266232520908) (lf 8560280119092047478796) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 141303956185273)) (node (node (lf 99517145063587) (lf 963880284506996808) (lf 99517145063587) (lf 99517145063587)) (node (lf 1614019) (lf 96766418878476) (lf 1614019) (lf 1614019)) (node (lf 128108474425541) (lf 8191345245313766752282) (lf 128108474425541) (lf 128108474425541)) (lf 2105473))) (node (node (node (lf 1671309) (lf 3359031) (lf 1671309) (lf 1671309)) (node (lf 8781505959783715618958) (lf 864793387331960860) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906480269) (lf 108863462883376) (lf 15906480269) (lf 15906480269)) (lf 7315742821)) (node (node (lf 1253401) (lf 3408249) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 9298023806540972556346) (lf 8120639541) (lf 8120639541)) (node (lf 66526426882121) (lf 8190993956846249820172) (lf 66526426882121) (lf 66526426882121)) (lf 2007251)) (node (node (lf 122606218076303) (lf 1144021519011135528) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592303) (lf 1112510063635562508) (lf 4362592303) (lf 4362592303)) (node (lf 140202699579551) (lf 8781442890692871716878) (lf 140202699579551) (lf 140202699579551)) (lf 17114816699)) (node (node (lf 6912598055) (lf 1008923977362178134) (lf 6912598055) (lf 6912598055)) (node (lf 8412670170696942895236) (lf 96766553096206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041039229092) (lf 6936768495413189017636) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 70926620958785)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 128104984289445) (lf 1144052856904466556) (lf 128104984289445) (lf 128104984289445)) (node (lf 57730333745223) (lf 120956211920916) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274597) (lf 990888681219424304) (lf 7047274597) (lf 7047274597))) (node (node (lf 5436219425) (lf 3162439) (lf 5436219425) (lf 5436219425)) (node (lf 1532083) (lf 7822320299542938452008) (lf 1532083) (lf 1532083)) (node (lf 5839167571) (lf 127556503011396) (lf 5839167571) (lf 5839167571)) (lf 8523735143)) (node (node (lf 119857371898002) (lf 878307490654584856) (lf 119857371898002) (lf 119857371898002)) (node (lf 94905178124558541550665754) (lf 9371954905720602493000) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853203) (lf 720652911562194956) (lf 14832853203) (lf 14832853203)) (lf 7852564533)) (node (node (lf 6510092321) (lf 878304193998700596) (lf 6510092321) (lf 6510092321)) (node (lf 70922862567457) (lf 1071955128611618852) (lf 70922862567457) (lf 70922862567457)) (node (lf 53332555800609) (lf 8117288049742616723476) (lf 53332555800609) (lf 53332555800609)) (lf 141304224653533))) (node (node (node (lf 4630618117) (lf 3277077) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 8265096191712208519192) (lf 59926672416805) (lf 59926672416805)) (node (lf 876635) (lf 130852219371546) (lf 876635) (lf 876635)) (node (lf 128108608659625) (lf 1071964470836330564) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 83417800140907063963435012) (lf 3277149) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002839869819446395028) (lf 1135009369000722476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 15838576720) (lf 117112149942421) (lf 117112149942421)) (lf 8657952877)) (node (node (lf 51129505521685) (lf 116561319460892) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570860085) (lf 16577036300) (lf 68723570860085) (lf 68723570860085)) (node (lf 105181121531399715726917660) (lf 8560172032700990390284) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 2040055)) (node (node (lf 1859747) (lf 1135014320964337722) (lf 1859747) (lf 1859747)) (node (lf 106115288670369) (lf 135805256138832) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040483) (lf 990873288056700948) (lf 6913040483) (lf 6913040483)) (lf 115457138711701987074490430))) (node (node (node (lf 13355901063) (lf 3375401) (lf 13355901063) (lf 13355901063)) (node (lf 97318524477583) (lf 123151745122332) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448781) (lf 103365099356196) (lf 5436448781) (lf 5436448781)) (node (lf 7315742819) (lf 1071984262045827152) (lf 7315742819) (lf 7315742819))) (node (node (lf 5838675991) (lf 3408231) (lf 5838675991) (lf 5838675991)) (node (lf 1466519) (lf 1135043453861691436) (lf 1466519) (lf 1466519)) (node (lf 1108007568553951430) (lf 130856782774366) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8657903665)) (node (node (lf 86440483642843358226989070) (lf 107213658357800) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 106115557187765) (lf 16577708126) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701911) (lf 5903624714399380570126) (lf 69825498701911) (lf 69825498701911)) (lf 1121531563521933496)) (node (node (lf 125906229469349) (lf 1117002671837872200) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 9395896332) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 8117414157129253093408) (lf 125909316706469) (lf 125909316706469)) (lf 8658083961))) (node (node (node (lf 3154370575) (lf 3522875) (lf 3154370575) (lf 3154370575)) (node (lf 401455) (lf 954873077803057180) (lf 401455) (lf 401455)) (node (lf 5436465167) (lf 122057602613296) (lf 5436465167) (lf 5436465167)) (lf 7315693613)) (node (node (lf 10330573028832560988180) (lf 3506553) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8120639529) (lf 8412616123096857378880) (lf 8120639529) (lf 8120639529)) (node (lf 66526963769429) (lf 6493920523659648335884) (lf 66526963769429) (lf 66526963769429)) (lf 2023635)) (node (node (lf 8191075032088930599054) (lf 109964249595948) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341791) (lf 1153057303689166860) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161129118) (lf 999877188910710798) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889492573)) (node (node (lf 15503532199) (lf 1144031966183538774) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821735768226848834) (lf 9530114062) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9003074085041038983332) (lf 8117360116132747804708) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 141304359002305)))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 1335429) (lf 1335429)) (node (lf 1044931881915957412) (lf 963853888912588824) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57730333810761) (lf 140747421515796) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274569) (lf 1071953475720052784) (lf 7047274569) (lf 7047274569))) (node (node (lf 10134659219) (lf 3342663) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286613) (lf 9150485872852442087464) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698602707) (lf 13288210502) (lf 14698602707) (lf 14698602707)) (lf 131407411994799)) (node (node (lf 18143888236565) (lf 1008913529116033048) (lf 18143888236565) (lf 18143888236565)) (node (lf 16845873339) (lf 9150620998433449492552) (lf 16845873339) (lf 16845873339)) (node (lf 16846151899) (lf 6936714439023520940044) (lf 16846151899) (lf 16846151899)) (lf 16712114389)) (node (node (lf 123708011454617) (lf 963877534721294388) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228421268288176160) (lf 1112510066856788028) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 53332287299617) (lf 792714903646765076) (lf 53332287299617) (lf 53332287299617)) (lf 139104664527037))) (node (node (node (lf 10000375941) (lf 3424537) (lf 10000375941) (lf 10000375941)) (node (lf 33538124849165) (lf 9150611964845915668504) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794253) (lf 103364830920736) (lf 1794253) (lf 1794253)) (node (lf 136904835899593) (lf 8707908145663846449220) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117108257235091) (lf 3244383) (lf 117108257235091) (lf 117108257235091)) (node (lf 466967) (lf 1144019866924613676) (lf 466967) (lf 466967)) (node (lf 134704470204565) (lf 14898937944) (lf 134704470204565) (lf 134704470204565)) (lf 7449944145)) (node (node (lf 33537050976269) (lf 126456924258332) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977645) (lf 16577151002) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103322218715) (lf 990868890010124300) (lf 139103322218715) (lf 139103322218715)) (lf 2039929)) (node (node (lf 55528894308389) (lf 963877535526600768) (lf 55528894308389) (lf 55528894308389)) (node (lf 7121298999747529801888) (lf 135805658841176) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8634112179769926238370) (lf 720660608143589402) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304358756543))) (node (node (node (lf 122891) (lf 3457325) (lf 122891) (lf 122891)) (node (lf 131403519221903) (lf 138546786959388) (lf 131403519221903) (lf 131403519221903)) (node (lf 7315628109) (lf 11006574628) (lf 7315628109) (lf 7315628109)) (node (lf 16846266603) (lf 8781713156148537688168) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893319) (lf 3285391) (lf 10268893319) (lf 10268893319)) (node (lf 1368215) (lf 9371954891426951331886) (lf 1368215) (lf 1368215)) (node (lf 9076798001593970114710) (lf 140753058660456) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 13577380159482652917808)) (node (node (lf 105014166282395) (lf 878307491728326696) (lf 105014166282395) (lf 105014166282395)) (node (lf 105565801365684) (lf 16577839214) (lf 105565801365684) (lf 105565801365684)) (node (lf 105784551419033653416149022) (lf 8117234003248553295886) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8389615707)) (node (node (lf 1026919682362613922) (lf 1144024269602144328) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 97926681079912863791333380) (lf 127552744914956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644037) (lf 891800692518862880) (lf 134705812644037) (lf 134705812644037)) (lf 8658083905))) (node (node (node (lf 113261375774854) (lf 3375425) (lf 113261375774854) (lf 113261375774854)) (node (lf 401449) (lf 1117002666804314140) (lf 401449) (lf 401449)) (node (lf 7449862223) (lf 140749300564016) (lf 7449862223) (lf 7449862223)) (lf 139104127639781)) (node (node (lf 87971199107220) (lf 3391869) (lf 87971199107220) (lf 87971199107220)) (node (lf 12416622745) (lf 9371954901322555981888) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769417) (lf 8117234002149041668108) (lf 66526963769417) (lf 66526963769417)) (lf 1859795)) (node (node (lf 8191210140077751713934) (lf 125357412614188) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575611) (lf 135799216144398) (lf 12953575611) (lf 12953575611)) (node (lf 53332690051161) (lf 1152999578523009038) (lf 53332690051161) (lf 53332690051161)) (lf 114852675792889672658419772)) (node (node (lf 15503581351) (lf 1135030264486920288) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 127552879132686) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777123) (lf 891802891542118436) (lf 131407277777123) (lf 131407277777123)) (lf 141304224751809)))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 1597575) (lf 1597575)) (node (lf 12550791331) (lf 1134990677302935576) (lf 12550791331) (lf 12550791331)) (node (lf 127556839325892) (lf 107762474844186) (lf 127556839325892) (lf 127556839325892)) (node (lf 7047258185) (lf 8707746011679214305340) (lf 7047258185) (lf 7047258185))) (node (node (lf 14161207443) (lf 3260747) (lf 14161207443) (lf 14161207443)) (node (lf 93091568007182266614972436) (lf 837768490630152236) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 51133264076883) (lf 127556637229126) (lf 51133264076883) (lf 51133264076883)) (lf 140203773255855)) (node (node (lf 15944730714125) (lf 107212987154460) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 9150593984532266614870) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 6936768482219049484300) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980549813)) (node (node (lf 123158188531870) (lf 1116999922052169780) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115691323553) (lf 107764152664132) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212065) (lf 8117414150532183326740) (lf 123710025212065) (lf 123710025212065)) (lf 9445872513900345000124))) (node (node (node (lf 13221666949) (lf 3195163) (lf 13221666949) (lf 13221666949)) (node (lf 11068316686594672459788) (lf 900812289282998300) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1925327) (lf 10738139168) (lf 1925327) (lf 1925327)) (node (lf 1117020816129425608) (lf 8781650087062056714310) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 117110136283269) (lf 3440993) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123072213014) (lf 1026930672914726956) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1098995421161226388) (lf 17180917848) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 7449747505)) (node (node (lf 85835946946058649289785356) (lf 878300893987373086) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311917) (lf 16577331248) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218701) (lf 1071933684510752780) (lf 139103322218701) (lf 139103322218701)) (lf 113643749955258445950812216)) (node (node (lf 88255274414894044227608610) (lf 1116999922857476160) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9445602264933327044768) (lf 81373255860236) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 59930162274341) (lf 7231970438291049119770) (lf 59930162274341) (lf 59930162274341)) (lf 9445881521099734106302))) (node (node (node (lf 81000834017453136196747268) (lf 3391797) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040583343) (lf 900818886352863260) (lf 16040583343) (lf 16040583343)) (node (lf 15906480325) (lf 129753378816036) (lf 15906480325) (lf 15906480325)) (lf 1958123)) (node (node (lf 10671546503) (lf 3391859) (lf 10671546503) (lf 10671546503)) (node (lf 1515577) (lf 7822320306140008218676) (lf 1515577) (lf 1515577)) (node (lf 48934106603545) (lf 5460875833932270125068) (lf 48934106603545) (lf 48934106603545)) (lf 111830139851395718072385586)) (node (node (lf 105014166282383) (lf 1026927928699289640) (lf 105014166282383) (lf 105014166282383)) (node (lf 138551150198964) (lf 1112479277309526028) (lf 138551150198964) (lf 138551150198964)) (node (lf 123710025162911) (lf 8560009904213916385294) (lf 123710025162911) (lf 123710025162911)) (lf 16980599003)) (node (node (lf 1026919682362613892) (lf 1035944475614822484) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125908377182341) (lf 81373390077966) (lf 125908377182341) (lf 125908377182341)) (node (lf 134706081079461) (lf 1044923081460154400) (lf 134706081079461) (lf 134706081079461)) (lf 8658067553))) (node (node (node (lf 3288457229) (lf 3522881) (lf 3288457229) (lf 3288457229)) (node (lf 105564995961000) (lf 1026943867054456860) (lf 105564995961000) (lf 105564995961000)) (node (lf 16040714439) (lf 129754989428796) (lf 16040714439) (lf 16040714439)) (lf 130307833233612)) (node (node (lf 101165808427156) (lf 3408255) (lf 101165808427156) (lf 101165808427156)) (node (lf 16711688377) (lf 8265096218100487585864) (lf 16711688377) (lf 16711688377)) (node (lf 103972048137830297584173128) (lf 6936669403027247153164) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 2007157)) (node (node (lf 6509830175) (lf 878300895061114926) (lf 6509830175) (lf 6509830175)) (node (lf 12819325103) (lf 1112479278651703328) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018385) (lf 6493947549655459119124) (lf 53332690018385) (lf 53332690018385)) (lf 141304224768221)) (node (node (lf 89464347826477860678582308) (lf 1117018065000661092) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8486430125394151096454) (lf 84672327663636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608413863) (lf 1044925280483409956) (lf 128108608413863) (lf 128108608413863)) (lf 1157564759124410560))))) (node (node (node (node (node (lf 155655) (lf 3227907) (lf 155655) (lf 155655)) (node (lf 128104447402149) (lf 1144040762276560998) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 108861583835156) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 882802289893998640) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288604685) (lf 3260741) (lf 3288604685) (lf 3288604685)) (node (lf 434227) (lf 1144050653250650140) (lf 434227) (lf 434227)) (node (lf 6510223433) (lf 13154058308) (lf 6510223433) (lf 6510223433)) (lf 7449960551)) (node (node (lf 85232590957988797898440714) (lf 878294296514854936) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1531963) (lf 9371909869724328706120) (lf 1531963) (lf 1531963)) (node (lf 6241869851) (lf 8191048000041778364428) (lf 6241869851) (lf 6241869851)) (lf 8389566565)) (node (node (lf 4362346521) (lf 1116999921649516590) (lf 4362346521) (lf 4362346521)) (node (lf 17114325151) (lf 135800424169504) (lf 17114325151) (lf 17114325151)) (node (lf 70925010329633) (lf 6936696429023057936404) (lf 70925010329633) (lf 70925010329633)) (lf 141304224719085))) (node (node (node (lf 1089541) (lf 3408145) (lf 1089541) (lf 1089541)) (node (lf 128655344124066) (lf 8486403077401597247512) (lf 128655344124066) (lf 128655344124066)) (node (lf 876621) (lf 122056126218266) (lf 876621) (lf 876621)) (node (lf 7047028777) (lf 990899676335702084) (lf 7047028777) (lf 7047028777))) (node (node (lf 46731190542357) (lf 3178845) (lf 46731190542357) (lf 46731190542357)) (node (lf 6936804533563976614036) (lf 1026919677798285356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51132995510293) (lf 14764703824) (lf 51132995510293) (lf 51132995510293)) (lf 1144045712428351662)) (node (node (lf 51131384569883) (lf 107214463729692) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311931) (lf 9395658764) (lf 68723839311931) (lf 68723839311931)) (node (lf 105181121531399715726983244) (lf 8117414146134136815628) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 1040503)) (node (node (lf 1351843) (lf 963877535123947578) (lf 1351843) (lf 1351843)) (node (lf 106115557105825) (lf 1112516664463523908) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214564941984) (lf 990873288056635412) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023726687))) (node (node (node (lf 10134610055) (lf 3359007) (lf 10134610055) (lf 10134610055)) (node (lf 12819243183) (lf 109955994976284) (lf 12819243183) (lf 12819243183)) (node (lf 5436448837) (lf 130852622024736) (lf 5436448837) (lf 5436448837)) (node (lf 1117020815994978472) (lf 1071977664975962192) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 954862087049461892) (lf 3424613) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2023609) (lf 1117015860944044076) (lf 2023609) (lf 2023609)) (node (lf 103367511405016791359471638) (lf 140752253354076) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8657936433)) (node (node (lf 52229017165839) (lf 1026927928028200990) (lf 52229017165839) (lf 52229017165839)) (node (lf 95507501207548606221221916) (lf 1466448) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1135028616763703500) (lf 8560289126291302236172) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 1153058410315284712)) (node (node (lf 125905424130211) (lf 1008916280780783688) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630403) (lf 103363488743436) (lf 1630403) (lf 1630403)) (node (lf 128108474425509) (lf 6493992592248802672672) (lf 128108474425509) (lf 128108474425509)) (lf 70927023841401))) (node (node (node (lf 13691363460) (lf 3424567) (lf 13691363460) (lf 13691363460)) (node (lf 1450033) (lf 1135009369000722460) (lf 1450033) (lf 1450033)) (node (lf 5436465223) (lf 11811815472) (lf 5436465223) (lf 5436465223)) (lf 8389501035)) (node (node (lf 48930482233365) (lf 3424633) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362543145) (lf 9371846811632964010042) (lf 4362543145) (lf 4362543145)) (node (lf 48934106505241) (lf 8707502790911056789516) (lf 48934106505241) (lf 48934106505241)) (lf 2007219)) (node (node (lf 122606218043535) (lf 107214463729708) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592287) (lf 1112516660705427468) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194702) (lf 8117414147233648443406) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 16846119099)) (node (node (lf 11342766243) (lf 1026938375871692886) (lf 11342766243) (lf 11342766243)) (node (lf 8412670172895966150788) (lf 103363622961166) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8707908163813707907236) (lf 7231916400593078714404) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 8657838145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160357) (lf 810731499300290584) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852101) (lf 127553281785876) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755045) (lf 999895880608383024) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1225005489071439884) (lf 3211591) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 1466531) (lf 8265042157312772997160) (lf 1466531) (lf 1466531)) (node (lf 14430150867) (lf 129755526299716) (lf 14430150867) (lf 14430150867)) (lf 7449927727)) (node (node (lf 119859250970779) (lf 900827138058944536) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819341499) (lf 8486529204579442917448) (lf 12819341499) (lf 12819341499)) (node (lf 16846135515) (lf 8117288045344570212364) (lf 16846135515) (lf 16846135515)) (lf 7852433461)) (node (node (lf 106113677910169) (lf 878307492533633076) (lf 106113677910169) (lf 106113677910169)) (node (lf 96716463925156082222497824) (lf 135801497845808) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 70925010313297) (lf 8707583860102396117012) (lf 70925010313297) (lf 70925010313297)) (lf 141304224653501))) (node (node (node (lf 2483200005) (lf 3326229) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350157) (lf 8265105198911463276568) (lf 33538393350157) (lf 33538393350157)) (node (lf 99740291233317385855844362) (lf 140747824168986) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 136904835915977) (lf 1153029265336959044) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83418980732527781374738436) (lf 3342685) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857884217955877012) (lf 900825483422728236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 15972810832) (lf 134705007206597) (lf 134705007206597)) (lf 7449976913)) (node (node (lf 33537319477261) (lf 117660831105052) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064438813) (lf 12013649934) (lf 33539064438813) (lf 33539064438813)) (node (lf 105181121517887267174711324) (lf 8707745985290935238668) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 2089207)) (node (node (lf 1351717) (lf 1144021520219095098) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 135805658841168) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504023779) (lf 8560280123490093989908) (lf 15504023779) (lf 15504023779)) (lf 141304358985951))) (node (node (node (lf 13356032135) (lf 3408169) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221927) (lf 125351036813340) (lf 131403519221927) (lf 131403519221927)) (node (lf 6241755205) (lf 107763145932836) (lf 6241755205) (lf 6241755205)) (node (lf 8255283307) (lf 1153049056546455632) (lf 8255283307) (lf 8255283307))) (node (node (lf 5838725143) (lf 3178861) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 1144050653250650156) (lf 1564839) (lf 1564839)) (node (lf 1108007568553951382) (lf 140752387571806) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 7047094321)) (node (node (lf 86441664369572614550798358) (lf 878297596123529256) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139101174472891) (lf 16577790056) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690001951) (lf 6493920524759159963662) (lf 53332690001951) (lf 53332690001951)) (lf 1153058410315186360)) (node (node (lf 125905424130181) (lf 1135017070347386952) (lf 125905424130181) (lf 125905424130181)) (node (lf 55531042054213) (lf 9395961868) (lf 55531042054213) (lf 55531042054213)) (node (lf 134706081112293) (lf 8191237162221244547104) (lf 134706081112293) (lf 134706081112293)) (lf 70927023808609))) (node (node (node (lf 81605370723245044522893318) (lf 3277117) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4362477613) (lf 963880277192015900) (lf 4362477613) (lf 4362477613)) (node (lf 6375989319) (lf 127555160834096) (lf 6375989319) (lf 6375989319)) (lf 8389500973)) (node (node (lf 10330573028833030774806) (lf 3539321) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8120639513) (lf 9371846814931498893376) (lf 8120639513) (lf 8120639513)) (node (lf 53332287332377) (lf 6936642381429482881036) (lf 53332287332377) (lf 53332287332377)) (lf 2056419)) (node (node (lf 8191210140627843104918) (lf 116561319460908) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341883) (lf 1112479277443743758) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918370892693662) (lf 1044913185855504398) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926889492541)) (node (node (lf 11745419427) (lf 1026943873429831776) (lf 11745419427) (lf 11745419427)) (node (lf 98530627489893313900199942) (lf 9530179598) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 7231970443788607258660) (lf 1892455) (lf 1892455)) (lf 141304358969537)))) (node (node (node (node (lf 1597573) (lf 3260685) (lf 1597573) (lf 1597573)) (node (lf 1044936279962468516) (lf 1008889885857382424) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595147973) (lf 87971265249306) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274537) (lf 990888681219489840) (lf 7047274537) (lf 7047274537))) (node (node (lf 10403094675) (lf 3162443) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 9371846801737359360040) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134419) (lf 13288276038) (lf 14430134419) (lf 14430134419)) (lf 140203773485231)) (node (node (lf 18143888236557) (lf 1116999920173121560) (lf 18143888236557) (lf 18143888236557)) (node (lf 138001394393243) (lf 9371981927318366765128) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070875) (lf 7231862344203410636812) (lf 14967070875) (lf 14967070875)) (lf 16712114357)) (node (node (lf 105563922088088) (lf 1008913530995081268) (lf 105563922088088) (lf 105563922088088)) (node (lf 96718788228421268019740704) (lf 1071960077420576828) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 106390194929471084095537184) (lf 792714904183635988) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 139104664395965))) (node (node (node (lf 11074117765) (lf 3490073) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723173) (lf 756691601501437980) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925325) (lf 107762877497376) (lf 1925325) (lf 1925325)) (node (lf 136904835899561) (lf 999907975236288582) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117110136283283) (lf 3277151) (lf 117110136283283) (lf 117110136283283)) (node (lf 516135) (lf 954873077803057196) (lf 516135) (lf 516135)) (node (lf 1098999269653364932) (lf 15570108504) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 7449944113)) (node (node (lf 51129237020685) (lf 136352529055772) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977629) (lf 12013797408) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766869) (lf 999876089399083020) (lf 139103053766869) (lf 139103053766869)) (lf 70926621024345)) (node (node (lf 55528894341157) (lf 1008913531800387648) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933595545776) (lf 1112519964609069148) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 8117288053041151606810) (lf 1876069) (lf 1876069)) (lf 140204578824415))) (node (node (node (lf 221195) (lf 3359023) (lf 221195) (lf 221195)) (node (lf 11745419407) (lf 139646432804892) (lf 11745419407) (lf 11745419407)) (node (lf 6241755149) (lf 120957285662756) (lf 6241755149) (lf 6241755149)) (lf 1941739)) (node (node (lf 14429659287) (lf 3441009) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 7084387492795500675124) (lf 2023591) (lf 2023591)) (node (lf 53332287348821) (lf 130857722298476) (lf 53332287348821) (lf 53332287348821)) (lf 13577380158383141290032)) (node (node (lf 122606352326811) (lf 900827139132686376) (lf 122606352326811) (lf 122606352326811)) (node (lf 1135012671898730676) (lf 17181892736) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 105785658228184424664121374) (lf 6936669404126758780942) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8523833403)) (node (node (lf 1026913085091496068) (lf 963886881576763476) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115943859833552900) (lf 129751768203276) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 134705812644005) (lf 891800693055733792) (lf 134705812644005) (lf 134705812644005)) (lf 70927023611969))) (node (node (node (lf 113261375897743) (lf 3408193) (lf 113261375897743) (lf 113261375897743)) (node (lf 532529) (lf 1144024264971190300) (lf 532529) (lf 532529)) (node (lf 6375989263) (lf 12617121852) (lf 6375989263) (lf 6375989263)) (lf 139104127590605)) (node (node (lf 828750302635278484) (lf 3416479) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622837) (lf 9298276011418640646208) (lf 16711622837) (lf 16711622837)) (node (lf 53332287234073) (lf 8559955859918876213260) (lf 53332287234073) (lf 53332287234073)) (lf 1859763)) (node (node (lf 1318945) (lf 136352529055788) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 1153057303823384590) (lf 12953575599) (lf 12953575599)) (node (lf 53332690051153) (lf 8781650056275731136526) (lf 53332690051153) (lf 53332690051153)) (lf 114852675792889672121417788)) (node (node (lf 8486285992611741450374) (lf 1144037459110920203) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 129751902421006) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608643271) (lf 90165859713060) (lf 128108608643271) (lf 128108608643271)) (lf 141304224555201)))) (node (node (node (node (lf 1335443) (lf 3211535) (lf 1335443) (lf 1335443)) (node (lf 12483674274) (lf 7379508360984463310872) (lf 12483674274) (lf 12483674274)) (node (lf 127556839325892) (lf 108861986488346) (lf 127556839325892) (lf 127556839325892)) (node (lf 7047258153) (lf 990895278289256508) (lf 7047258153) (lf 7047258153))) (node (node (lf 14161240211) (lf 3342667) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 864790088797028396) (lf 103916265447589) (lf 103916265447589)) (node (lf 51133264076869) (lf 129755660517446) (lf 51133264076869) (lf 51133264076869)) (lf 1144045712696983758)) (node (node (lf 33537051025429) (lf 107213658325020) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548349) (lf 9371981940512506298464) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 7231916387398939181068) (lf 1810525) (lf 1810525)) (lf 16443547861)) (node (node (lf 1008911880453079192) (lf 1135014320561684532) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197744817) (lf 135802840023108) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490593) (lf 882786896194338836) (lf 141302345490593) (lf 141302345490593)) (lf 9445872513899808129212))) (node (node (node (lf 13221798021) (lf 3244315) (lf 13221798021) (lf 13221798021)) (node (lf 11068532865974057410572) (lf 1116985074618007580) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1794243) (lf 120957017227296) (lf 1794243) (lf 1794243)) (node (lf 1117020816129425576) (lf 120952453791824) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 810731505810817156) (lf 3490145) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515699) (lf 1035937872303685676) (lf 1515699) (lf 1515699)) (node (lf 1098999269653250196) (lf 122060555403356) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8657936489)) (node (node (lf 85837127663781805736230924) (lf 878304192522305566) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33538661785629) (lf 16577429564) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976811344076) (lf 1152998479011381260) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 113643491687329514818043960)) (node (node (lf 88255274378863047984037892) (lf 1135014321366990912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9445602263833815416992) (lf 84671790792716) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 107598678076773038304280644) (lf 8117414153830718210074) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 9445881521099733975230))) (node (node (node (lf 1155204) (lf 3424565) (lf 1155204) (lf 1155204)) (node (lf 16040452239) (lf 963869282075574300) (lf 16040452239) (lf 16040452239)) (node (lf 13758931085) (lf 130852890460196) (lf 13758931085) (lf 13758931085)) (lf 1925347)) (node (node (lf 14429708439) (lf 3424627) (lf 14429708439) (lf 14429708439)) (node (lf 4362543157) (lf 8265042163909842763828) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348809) (lf 6936615359831718608908) (lf 53332287348809) (lf 53332287348809)) (lf 2023669)) (node (node (lf 122606352326799) (lf 1035935127954047016) (lf 122606352326799) (lf 122606352326799)) (node (lf 138551351550132) (lf 1112485874379390988) (lf 138551351550132) (lf 138551351550132)) (node (lf 123710025097375) (lf 6493992582353198022670) (lf 123710025097375) (lf 123710025097375)) (lf 16980598971)) (node (node (lf 1368103) (lf 1117009268907638868) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 84671925010446) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497435301) (lf 1062937480238071840) (lf 130307497435301) (lf 130307497435301)) (lf 8658067521))) (node (node (node (lf 5435940877) (lf 3547567) (lf 5435940877) (lf 5435940877)) (node (lf 11879694504) (lf 1117015860944044060) (lf 11879694504) (lf 11879694504)) (node (lf 13893165199) (lf 130854501072956) (lf 13893165199) (lf 13893165199)) (lf 138554371817676)) (node (node (lf 32437673631771) (lf 3441023) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416524441) (lf 9150539933640156676168) (lf 12416524441) (lf 12416524441)) (node (lf 103971162662587912732344344) (lf 7305604284502109274124) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 8389599349)) (node (node (lf 2214830105) (lf 878307492130979886) (lf 2214830105) (lf 2214830105)) (node (lf 12819325087) (lf 1112485875721568288) (lf 12819325087) (lf 12819325087)) (node (lf 70925010329689) (lf 6936669407425293664276) (lf 70925010329689) (lf 70925010329689)) (lf 141304224768189)) (node (node (lf 10920940892388331929636) (lf 1135032463510175844) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8486466157489704943750) (lf 87970862596116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 1071946878650286116) (lf 131407143297191) (lf 131407143297191)) (lf 9482770506747171569856))))))
set_option maxRecDepth 524288 in
private def p27089 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x349a6d9cdb3022e04c46df4db39b9a04946d9481391e6204a738c3c9088935661e2803f07c5352e6ac81270272352a6accd55023e35626e2c28d1ce11f3e4db89c10f9e26f2456c8ad11aa221a6a1cf870219341e6e28d43024e341a6e2c123027637127cec1531e953e6e3b187be9f33096c16d4f978f66098c3524f818a8a15043af871b1f010c76146837f063933e667c812f023204cc6824cf99f2e04ec0938cf89f2f343c0918db69d3f1cb474f45938b2614b27cac28d06393e4e12f865d04413e460d3822489a31ccc2684f8f833a066417d83b691bb237436e4f8d8cba1a927c5c01b03ad3e2614980c69f0f00640394f6f84be19747b74f8584be01da7c1c1191a013e062558f799ef21bea7bfc0871a793df62c685289e8f05947a34f7b895e12a47b843af81a60eba78bc7331e2d20ae470882a917b239c45e483b907623c44404f798796197c2224f778cbe1bea7bac1ad00493dce7b884449e2b1ccc78a4f718cb6196437d4f6f844e006c03c4f258a163c927b6cf3505b61d144024e3983b20a8c16d4e379c7a38e423a8e369c7b11ac2348e3c9ed7162c2934f698a2e043a7b3c1ad044d3cee2cf8f3a9ecb1c443d04eb988b63ae27b1c3cb0df53d8632e84449ebb3d740304f5f8af214b27aec43502193d6e0d381d290df2354437481b90e6206a7acc01b00e93d5e12f8074915323cc4544f559d2214b27a9c50b0ad93d4628587b10b3615b27a7c25f1e9b1974760479b8e361e6a7a5c0970f453d2632e82269e8f025c7a2c51702193d0e23180609e831ccc39785709e7f1ccc39785669e7b095403a484191aa210279dc7b10ad91dfe3bf878b0df53ce621b84310bf21a7a79bc1a703ad3cd61d083b105b53cce148828f00493cc62fc841707f93cbe0af85689e5b11940334f2b807a116c25883e09d1711847454e5782b2057416d48d383c6395a2b7c8b911a515ae2b7843b0ad53ca606d84ce90cb1cbc1c088648f7f1cbc3df4f27858a0b040ba4f258b3a151244fc89f085d1d2e396874a897f1cb425f474f8e5a1d3a73ec72d1cf93c8e1818e7c861b0a2407f830c9e4321d447cc8fb11f13c7e39683010e913c7628481490205220e47988829e37040c78cc849102112fe31d84be9e2f037c78ac48f09a13c4e40d88731115217e474885e90d723ec4354f1180fe2fa2787c125182d3c360f686049e17170c37d4ee18e5a0c04770483390660a6a784c72d0c6e1d22783c72d1dc13bbe39282e51ddd3c161c286a29df702ec2a048a18e4a1c0c262873f1df62282781c71d05593c0609c8d0485370a1c14d4eff8e5e1d643dd4efd85160d4c178871d05553bee47d88e29deb0bb43928ef490a3236c4284ef990f2239e47488e69def1c643ce485980da2162157c28b055d3bd6100873f1de7214446d88ea9de30a2c17882aa9ddf1cfc14c8edb90ba23920b8c0891db505b60b682d102e13bb60908cf89aff35fc0928d9c90fb1c743ce480d901a21f2775c07f181120d647488349dd31cb43898ee305861d22773c72d0e2e0bdc3a44833906603aa772cecd106120ce42e88329dc716bc302485d91ee2172432c7650f7d203e40788650579232e47d88ca9dc31c443a448d991b623626bdc1311af53b7e3ac86fa9dbb1c841564edb80fe2f8276cc72f070a1efc3e086f31daf093c16d4ed598ce31942018c62906f049408b8d8c9017202c41b4c4f98a6100c6274ed3851a1cbc3b286fa85530a2c15442ad85160ab2185c28906153b4603f8bc49d9f2f3403e8c669d9b23ec4504ecb8eb21ef2764cc951d8f01fc5f54ec5979a2f242018bca9d87195c760c1a704413afe06880f883ef06940fb482d91aa20b275ec48f09791e8e288810c854f0a2c153479f8f461b843cf4ebb8e66035c24784ce9d471cb43898ea29d3b1cb475d45ed8e361e822f3c72d1d390efe39881f10b66180a07ec5e70dc617b207ac0fd058a03d21ddc3bf05820eea75dc3010e2a1d3275cc4b10a813ade04b810c9d6b00e40304eb38e3e178a758c7f106f61efa757c2ff043103ee07d816105b50ebe17d818f01f50e7e1d7839f05b53ab62328eab806e018a468c8d1110b23844424ea985f20864753c2cf076d3a96231803500c1228e17e874e90cf220c47988a290b3090c15e885911d2219a1fec3c707f91b9639684be88bf00e422f8062897f0c043a744b989721b9425f421b8dc21bc425b4215842a0b0c10d4ea386021d32750c0bb09793a7e181874e9d3b0c0c3a64e9b83ea16bc3014e998e261d1a74bc24b0d453a5617883b89d27205c748c8d511593a3e1e084510b7a00cc1ea4e8d8e321bea745c65708893a26444884b9172212a743c5130df53a16188815502153a0e3c986fa9d030e0c16d4e7f8a2e111273ec7110e9539ee1248074911b23c4446485b857a216c47d88649cef008c00d85f907f923061c387591ced2076478881c909323c441d4393902a238442442b5856a0ae41c948bf918222fa262c48d098939e629181830b2d39de39785610fd61efa73ac4810d4d39ce39881ed05b539c61c08765063939be385866d1cc139b624280789cd70bfc734c0d701f1399e397869b1ccb07d43044e6383da180a730c60d0b5a170272fc2df050e06dc19a82989cbb084410482da9cb701341ff4e5985be0c841c84e578b5a17ca39cc7250e71) (q (ReplayFast.packedGroup 6 0x24c057508388c21e4c2598546a10306b42da4e3788fa38da83fc221002a019a83ec6511f8141ee2328064a0a31c5c8285079829223c283bc4c320e141d605f872301810c763af831ca0e716842a2507188e217c41f6506f9e260f52836c65520d7194c37d506988c219f2833c0bf01821c8c1545065835a17a2831c78d0cfd418644888aaa0bf130c1f74e8388c211142a286551d05417672486fb0caa111282dc25f044d416643488b2a0af0f1422e8444a0ab180c37a84cea0a701347e3431b8a360c6c08840c988ba032279dc65108fa3cea828c2f70e95356600f81d68193177c6ac40c38192004c061504f8cae0882826c45d0b92176c1ed8e490a8e19d4222504b8a321bea824cf1d04aa09840ae81591cae3974823c3ad0505411612f8ec2a087233444e85c0a083118433c8e718f261e047248e710df540fe0a98eb69fc7054c7f18eb69feb04747fa4fff8cae3ffa819c44f206540f623f8074a07712941e95039880e40d27abc4851ead40de230878d0cf140d62dd83d4a067129c1e9503185e61c8c155502f807e177c1f3502d900a200c815c7590f8540a61c087650f853c2e2e78f0aa04f16bc3015025886210f433e502380e6011c16d50218ed614ba80fc48f099d2106420842ea03b16dc33e501b8ca219f280cc091020d405e1248ec2a02b142444f88430205404e2828528a023132c0714feb8a0a3faa807d00d07a5402e80583d4a01b2234440500b910222341f850098ba619f2803c37d1f2940162aa88b71125400e0d686faa003142c23d8e8a9fff11742e8867c9e731ec479c4ffd8f62159a7fdc0930242040a7fcc76706393fde06c80dd00493fd604981029fe700d402f4ff19f56005402f4fef8bf20fe27f6c8810a0e20227f5c5750a5139fe2408e7e900f088411181a3060e201c41f81069fd300dc02f4fe784960a0a2e3c1a90b8d3f9637884d09fc710ec12480769fc3127c1e94fdf834a00927eec50702093f6e25686fa90db21b44814fd9826e00a402e4fd7807a0f9a7eac015044117862e685e10df5237e28b88de9fa7129c1eb4fc780763f1a006c8490a0e00340814fd19092141c083800d801a20227e7c5071f9b024c0834fa58be20fc27cbc45b007a12c41f34f819e5206827a8c4171e553cee2fc86a29e6314244784f2981e203cc16d45c78b8e17d42da4f1d84aa121403b4f1b887a0882777c47f009601e2750c01b044d396604b80c09c7b19741114e378bf20ff26a1c04b118923ee23f804b00e523de106828491eb12147b748f3851a3e0207dc0d301f523c60148f1a91d31c1477748a189b62282470c4851f2d237e2408f3a91bb015c78e48d38e52234a41bc11d106d1eae3918ea08be71ca42f943d387820f4a1ebc3c107ad0f461e083d087ab0f041ea44c58e56131239ec7250e791d0639287408e771c9439d473f8e4a1cfa263c72b098d1c9e39387aa8f5b1c9c3d647a98e4e1ea21f9c3c307e5040602b8100820f015c083410580ae04121f6c3c307d90fc61e183f08207015c0814299850e0a6214ec287053901be02a806e87df0f0c1f748db86c6396202ec05300b9231e4638e3691ab12147d248c98906350a463c4671c79231623e8f3090ff12047a8486d90fe21b2429c87f10a520e643f88388dbb23a436e487391d2231a421c873108520be439882e904b21cc412486991e621a245cc8db1191215646d8854916323dc46e48a591ee23d244ec8f71189211647b884490af23ec42b484791f6211a438c8b910e1226e46a88a4900f2384403489191c22242404c8f11011226647888b08dbb237c36e442f913a10ba44bc89b085d21a644c842e9013225c21742bd90d20af2007c809001d201e403800e9e471cb47914f0d8e623c32784c4971e513b2e3978eca9dd30c047844ee38c523ba2758c7311dc53a6e3978eb09d331cb474c48a38e5a228a732c7311d350ffe1e383fe87f30f1c1fc4e5b878e396a3ddc72f0f751f0e39787c28f7b1cbc3de4499879212623a6c72d0e991d2639687488e8f1cb43a343e1878a0f823e0c72f0f81028614880a085570a2c15546058e62181272fc7311cc9182639886088c031cc4300470d8e1a397a731c7311cc5180e39886028c0f1cc430343fb878e0fea2dac3cb0b690f7e1e283de87cf0f141f343e5878a0f921f1c3c507c539de23e8e76899b1ccc26644d58e661352267c733099d134e39984d29f870f147e14261890a0982795c3c51e553a8e31b8ea29f9709240a98077087a3b027e4c04b08fe39ea45bc8d5116d3c6e029811d01263c6c02e4fc785b603cc15180be9f8b08340eb4fc3807e116c25785e107cd3f0623e84449c93143c7244fbf86361bea7dec4c3085e0fbc44c88f3111d3eee12682da9f7317142ea86fa9f6f0f1421083e29f6b09240d3821f1d8210f4330831d00ed3cbe241850b0b3a3cba79ec4851e793ece1ce825305053ec600d821e9f5f118c0324eb588b63ad27d6c07f18ed3eae32e8fa9849608827d3c7730a59077610782da83ab077400a81d484c3012413080749f070bc417d80be9c93143437d4e379c6e11bc2388e489b6b36d40978f829b6b34340918db49ecb20047b28802907b23cc41e4fa584be3e327b3c65f1ecd3e8e32386450b5e18227d0c74310093e7e20d86409a87145c0b28d429b6736cc6848cfd0236) (ReplayFast.packedGroup 6 0x2012517c4510b7210441ea4a299e260172511c5c31c91287606d80249437444450cca911d9d23c614781ad1c9113962728f668e8742ec03a40d981b244b47b74643884232ac6648c9d196e15f48ac84c316051396221843b0e621cbc35440dd84be110c7e540d98a22142c0cc8f2701ba13947fc83ab0f220d7c06c8543039602f427ac7230559139606e850b0a22066479381410a06110c21a82250446458c00f8015051e069c0d581ad0496097406c821302ea419c16c80df054e39243c484e50e86150c87f84af09f6190c50e84f522c23472321c64311e2022c03e8a4f1436354a478c8f11b2a01fc6a748f188b2286c4788a4d1496294c2708db88c87190c67d8d1d1a26347c6908ced023e16f450c4643949e286c66e808519e113ee27d8d2319ce021469d44fb89f6384c03f8d6289f7022c03e8d7089eb08ec11c8de481bb13d453e81990a22142c221843b01b23fe41128223051e06b412e817505b2037c724878909ca150c25787151c42396c20d84df0c8632da06cc5110a1610fc1d5879106be0d6c2a1828b0e460dfc0ba82d901ba03647ba8e4889eb14440cc8443002a08948968ff889cf139c69c84471a59139e229844d1c5113963c4871f0a85137e26f84e509ce28942708a2889cf13a42718b0a89cb137c5818a2309f22c1226fc4df09ca28bc27a8a3089cb13ec27b8b1c89bf137c27284e7146529f628585110332110c53e85430f221e247fc8ae305a60e0c7b34a7d94fa0682587c45911e129f653e81990a1e1444285844307560e848838ae382ea0b3416c8e49035a089254cc04508e601ba548c0851da129f629b81990a22142c21d84af0e3e1c548968ff9100a0ec41d083b302ea38f471080df05aa182c72d841904322c3a51ac4151531286651a8a7d09f22862541c031224128d65418a35014a2b8a30ec61d1521293e50e8a4f0cd6295250ec233045a08c468a4a1b94360294553866b1551286e50e866b14352c5638290b091af239c46b4a9b8c4a185c58a46158c2a188c3138a9aa2cf110c21d91658e621cbc34f4b0fa2ae2c3a8b1c443086a019c00a8224a2c308dc689515f809a0ff28aec03b017d456e04a80bea2b3102465b5157a2ae45642068ca4a2b332548abc40b082a325a8aac44308761fbc34f4f679e923d9c1478e489c431a6c3fd4b118076030c060828b21892a66208840b1c41187631186270c3a2a62548ca910c3e18945884a91952a186c5484f6f8a1e144421d825f1ede3fe471e4f6f8336441c7b751538c9611ac40451518cce20228a7c7b10d49453609285070205452e112822106fa096416d48698a0a11a44344549808a0fc22a1c543086a15228a4ce910a61451e3d38556a28b2264440514385fe085a8a0c249227f0e9c140513d898644ee02283eea2730efc11051379f9e02c4196852ea26b1dcc2974ffb8a0e3fea899c657044944c62518feaa25f22b4297512d87560682895c843115d44a6408805ca24f03cc1d681a0a24b0f4c4568528a2470b0c07c5121888e0f4a88fc2a1017d447621b843522370c4c0889119803e089288bc0970d070c4c088467b8cf610dc341511588063292799c1f50c053a0616a860491871d6441cc55b1d35166607785991072230a0f7c0251e6607bc16d46f38de61ba40fa8e808eb71d6c3ae8444a2270dc43d4511197762f940458beca21f098c0ae8076a21b0f1422d8444a217118c2a051098e0a1cfa883c3751f2940f6025903ca20b1d4c3d451038e3a1d7c7ca82c106fa3b0c154510189da1cf2587cb0f152a2a4c3078a90961f44043108619161d440658a8611162143fe328867ea1fb1d643df4f5f8a0a3d7a87dc50b21f312042224fc5807e069c2ec8fc49ceb1ec473a4fcb844210ec7ac4fb59f963ed287bc75f044943d60d384430a22143c7608225048e3e52879cc3501062f9a878c3870f85429e42888609d6f429c75b484f83fa213c2e050cf8a16433a877c4430cf922762888540909f2274427439f808e0e7a876c59b1ff93f6e25a8fda9ffb12047fe442f885e3a4429350eb82ae3ada874c72d0c7d41ae341867d0eb641aa873c5d11f2d43962e8901aa1c70fbc27584e3015d4386241815f00e5437e0af819ca1bb1e342d0854521b7110c33c50d9807e17641f350d78a7e435632a8653095e12a437d50d387660a12868c78d0a7d433e2418568a19b141c434501581264052865c15f1e39432603f8bc6a18f145c0b9505b8cba416a862c09505b53a2674481bea18700d479650c1915a0f4a85fcfbb02cf059c03950bd8492018c03a84372177006c11050b98a2a198422250b78a2a144c85250b5890601ca859c0330b7a0f5a47ec8fd0f51404e22784a7206622b480950b185ca1cea857c60307fd42b622883d2a15715142a0871b0eb61bea848c09321210e063b283810f7942a61c48282a14f0dfc0885033806240ca852c5c90bb61bea275c4eb09ae0fba7bec49f1ef9428e2fa904090cf037c26944ff87a6219c27f50a188ea20227ddc0731f7601d2837d06f00b9427e41788aea13b12ac8364f9984ae3e6284dc16702d20b6a7ddc3831f75426624b84d0a02715ec8095097812e044284ac0992127132424c5091828a423e2848102a11b0efc1ff508b808e012416d4fa588e23e92844c80f109a080283ec3c720f9421e02782daa10b))) (q (q (ReplayFast.packedGroup 6 0x476e3cc9012a3b3195c33f51d782a2065a8eac5050aa944661899119021507be04b8e85074e445c189844320be08941aa822302a2006c00a82a103dd471e01d91c6a3a7127c2028e20a3a31c842f151cf84960a028e6c24b1d753c16782869ea39705541ce819c8b5f16bc3168e62a23f3ca488f51c98a1616742a04f9580763e528e3c2a51fbe3ca48ae51c58a1e4292809c5110a8d2ec6096901296ef055c7a24b6d97622db403f8b76a3870c3c123821ea383195c1878222a37f00ac11c805ca37b0c0c3a54f7d889e3df28ddc4a30a5146e623d8444a36f043421d8072a36b127c7f551b3808636ca8d8c4610a8146be29a8444a35b397414250698cae41a27b1c3c91ec5424608a90909ee71c543a34533878a12a42998f729d2f197474b51ab878614142378808a35300f47db50eb8a2e43aa8d3c5d107c540be282852e9ff31174817410982123fe2744ce8907a9469624784cca1431414850486d831e2912353c47b09021802185c36f0eae0c2c43687a88d431a9c21e86a09db7465476d8b149c6315dc8a988a71c61417e04b810a9fbf0f1c0278fde9b6711bc82f469d8f8221941bd835a8d2f1a5c34e844499f3092c7a64b0599f236ca2a7c54f16091dd619e86710ee9468e380862123430bb439d461d85de18728cfc2ed0c4a1d028cec6850f513c8606f81748f5b3c843d6519b819a03aa37fc6ff0c4a1cea8ccc1e103f9465e384829aa32b1c1414c519385e2464638e82a8a31f1fd417e8e7ca31b13e4571c70515c5462e34887d50eae444a8c4c3850f81461e43a918591f21ea2083c00b020d0e4e8bf828483830e4c0e051838b3a066a8c0c7910a8945fe1798721039a0ab28bcc71722f145f61bc83b8a2f70bdc155517985ee1d328bbc2f70e2e0aa2437c86f102d45d63c7867ea2e71e6433f517188b20172681c1211a0545be4428896a2db01fc5f7516b878e0f245214f5d82a63d740308019086201ca2f3c7150bcd05863da81610ad9387670e822f1a5d45a63cb86faa2c714448b1429f80960092107c29f041e074a8b1c313021d458688e8064a0330c1c80c48f391e604428aac14100ed44ee24780c490d31124434512d808a3e92888c255207943be11a805ca1a316242518afc9f1700447c550bd80360efc1fe50b18b5e1802843c21f003e04427f7c0e50ae6067a7eac507028604127e5c113003e087a7e0c3a703413e8600381028137026c0a8810c9f2b0a940e94f75809638da7b7c6571c253d9e2ee85cb0df53c9e21a90ee9e370b9414e4f1981062fda768c2f5017603e2767c1a51f8d3aee18982229d5f092475780630022005478d80749d5f092421884371faa42f272dc5070236040a2bdc1330af638c628284551f4d3886229802d07a5384e0d38313044937961e98db9915a149a6b8c073033e011c0248f349ac7037c2674d4f8ba619ea691c15311f5348604f84989a3b1c6c25d4d1582be23ea689c8ab19f722141e84ced8f1e19ea673c3a304160a125acc50b0b36434258ec50b1d152c3e2318eaa960b033c2624ae385ca1cf2556c04d210d2aae0fe8aa99de61cfa54fc1a703b52a761bc816f058a0ee2525ca4b195a103c6474a4b9c82292c7184a9b878e3f02549c297141d29f6025847f07f5294e23e8fee9497103c65c4a4585f60ee2521c0d709a128c676d829c91e3116c1f348e18076031400f81d88fff11cc89d464388b60f7a30ec4f30e061cf22fdc561070e1f022f0c33b067e0cbc56b435986b214dc5208321148914de1ac832506562a7a27aca9b152a184c54943a1812600a40838f1900b90d665218a9d066e2aaa12ec48b09122aea12cc7891f41037606e8ab315520c8455640dd81ba2aac1968a9e81bb0c9c19c8a9c80a301443c887890a1e1444285844301ba097447882d905a605d4028819d0f121e4428785110886441c8b388f10449036606788a081ab0eac1af40b5817613d2028c051016a0eac40240b581b2014451885110a1e1ffc402843b0742142c2a18ebb01aa02d42868e3d04b238848b38f351e52396c25e841b0e3e18f4757861d0c85035602880d906b214dc06a82fb100903561ac80d507ba014429b84b1095e02d406c850f0a22110c07c82d901a639248408e211ece1ffc1d5819c81ab0d6425884af0a6e014406c8805076203e416c88f101a913966048cad161e30821acc3590a85035621f80d181aa03440124359816a1e242fd878d0c5214342878511088610d421d84e507ce0d648b385e08bf7110c2fa91671c91139628785110886005412ec25d04410d662f281ad0b5e294a12ec22504ba3e5205cc0b916b202145b140b980fa022c5ba40b58dce0a34272825f04962cbc5a380851675014606c85110a16110c21f843b0e5a0c0c52588f106b203c43a68ae30a8602e405a80250bf6238402885f90d46455453e48e18886097c4708f67051a0b6a2fdc443087617ec12c86a295c7110c21d87f50fd223543528a7d84ba05d40ce4a35946a3212527c25904ba0b6a314c7910a850d6652580d906061cb428684430e9a18a41d587911002150c25e85f51c923b4c14583588beb17142fa462994960364181874d0e5a23c428884430876293c3148a538d3e37141124a4f888617d472482cd01f117d62fa908094971e2438a8542946707b410b47ff9b8a441c3ff4a318766) (ReplayFast.packedGroup 6 0x4a6e00383f0a5331c642f552959f0e047460c5291811230ca941c153252149f617882daa4cf022c2bdc3cd24ce15ec9418a4b195e1ac463351b7a48e012c71b92008af749f4933857b252a30847aed1b71eb949f6933857b252a4a6c008803721c24a64941923f24f94a0e941929b80be4a5294cd267195940ee018903aa52f026425b5295a4ce2f3293ec4510782383c6f48e1508ea49f2949c48302be01e2948ce130626110c087528f8d3618fa946d28522563fea93ec0570a12192c93e528ba06622b49425289828223ea8dbc0110026054c8db528780e6006405f82f1032d4a1628384a7024214a2933d267250a4a1c92486c9250f4a1466b86bd18e14a1602f928380223d5a940c25f23e915ae399872f0ad549fe2078bcea4cf499c5e2527da2de3a3a939c773024e14b2933c6c917ad37b63f68eca9baf054c3d1458586ee0eda2bdcdd70b0a15ec6f6525588a20f54468c8d10ce5494632590a0a4971dac2a152058c560ffa8efc5730ad141fe3258471101115ee6568c670af648fa7a3c12d142527167a38c208af712146528c3b079a41fc6548f4f18a63a3c440888710923a444e28ca70a0a15ec7be8c770236458461049c58cba32946548463240a14448ef8f61192a106c1e484c3099a2712902cea5240941fe6528f4f18a63a3c4438e9104be4944610907f24aa329a83fc65d20fd21066548c21108248126f6c585179937ae1bd87c08b0b375c93392732496161492448d59bda127c6f54585a47249cc619924b088e319446a8c6d0b0a49f46358ea5180631a427fc4c309fd49f65d88ff31805235636288d518e945268a48886a4f70fec1ff85f9084549e621183fca4ef025c0b75275886e0882470c49b11c149ce04686c918891d0e12f84850e85499602b9264a4e315dc620526f8bf20ffa936c01f018d49ae0218074a08716b482185f2a4cf499c5e25269887a01d2933c08d17811aa6242872f0e62097c32e86a89cb7059447d44ff81ce13fa001c0031092396a932c50722a5405602b90149d1316f474452639de61cea930c28b051e076227fc031094a13fa81ac0332069497e06982daa4bb069c7ca525b804a02547cc52598d821abc70d52578d7a1b3c72a52558a0e046c7be5253803e074a6e6c47f1b9923563d888d4a4a3097c242924f82ca01da926d239247d382e2838e0aa49731140468c70a4931abc6395231811a2cda6ebd2311bae491e30a8c94a4831e9446a507f88c641fa91dc00b0161382e08d85289083015c2848840840f069c91d41dd840e07726ebc403081e48c4705808d1bad48ee189821ea46348c491d9240a48b127c8595241995a490463352438ade19ca920c4011eea48fe3588caea47b05142848554a407015c901523b881e31a4207808d187948ce8558444a46348cc65592310d86319a91cc25f207948ce2089232a46b48d491bccab080e325291ac41108063272919d233011a31ba8efc46323bd48ce61d8411188548c6656841119a148be60484a51949425e28890969b6f04bc09a8d8a9af7094403b8379050120de41b8d7b025204dc6db4d7b906e35ec6c2522d83aa3bf41424d5980263562915c20b054607526edc12f0276376a914ce9300b9059e0238166a44f141c092852ca44b1cbc399815f0ae1488e1d3835ea44310d4221867ea43f012c47d81591f753736398873300960ffa6c3cdcd027604dc6c34dcd9b9a04d46c6521d824604d45fe521b826a1294789c05d1e260f4a0aec25102ba01c290cc5070a0a309a90bd03310763fea667c5770b1e333a90ac3ad04220a1264dc46708d2326a909c7990cf548465ff8c3f241f40cc7898fd8a41b311c35c8c48a417195c33e5209880630e282ec46120b9481e2308679088614fa8f0c43123c148166048c21212232a2901c5091011480665284131955041628481450209088e32b8249044547fe32b82491d750d76145828d06b9215e148828d0221090e4268857048521be241816500e50d1e02e886f068d3e1e0a98f870f45412e28d904aa00f08948038220a3fb076c8818680a233195c88c51fb803e042a8fcc03b054a2a7a86dc43521b547de84e8546a3eb120c0af8076a3e7005c01181d2a3e3168c0ce51ef890601e2811c7210551395e72b9022a1d31cc487451ed9e52065a0b1c1631cb947ae13f828105f2085a832c657044a479c83251b5869e08928cac4610f323c928acc7190bd12a0e2528a829fa30a940ea4e8980663a223bac0571fa1003602b800c8d3b3bfc34e45e18e0e1dd229bc5e10a6d41e62849078874304741d051538896454a86ec46121b944f622791b49db70b9476d4fd582363f520b0c59f02c11bfe3ec86fea22b11cc89e440b8816456230ac405222913d630a84f480a3168402851018e06440281cc0332071404602690109fa700c47e948e9850e23a2436c37910d9153e26b854e9e370b948ca454988e6152232fc7051e3517d632f85f48c53168431450b388a242ca881c351220544261729108a21f12148874fd988ae3f6246fc15711bd3f3e0908fce91a7184446951e9890605a41c28078a3270d4c8c951e78cae3e428f2c7f31e45420632f9080816b0bd405a51e381ae3c522e3c6590b8d3c263998f089dd31c4c77451e1887a19fa8b9c46122e5477e2888a9aa0030f1c80051dd8a221512132c37704c9)) (q (ReplayFast.packedGroup 6 0xea413e52c587520a02961d2c525854b260448c48a58f01fc5fd52c581f605c2961c0fb1bfb2fb455ec07b18751aa603f8be281f703ec95d8abd0d5237f49618cda9bfb2af46fe92c387660a026fec6a90d5e32c255ec24901f51aa655e86c50d52480255ec6a90d8a4b0c95f80fb04aa40f467c83cd083a198c1e680fd1bfa2af2961c6c5047631dc1d380fb258309241404aab85da2aaa92ac5bd24a9491e657840f1975325e30a9247081e325a956cca9081e32d2354c0fb257e3cf400d82550d524ab482452bf8d5a1b1465752bd849247d2781cf031f694aee79e92b980363eaa781c3a704f7092413d45438bf2294c8af869f1e0a133c37887be83ef0d6c781835481f7150c07d920103ed03ee0fb80fb0a8644ec92340fb8a8632bc2a180fb256f1ab465851c7910e20b405950c5a38e082c10290c4a56b32ac959c07f17e945b6207916ca10317dc84052b18d7e32c254cc24115313fb67f69032a36f08148db4d7989e61cfa0fbc0fb1af201fc0fb8cb0a4f71cbc35041f78d7e07dc6bc926d80fe32aa933c5050a4d07be88b843f03dd35e66bc81f701f635d435f8d6e9af307dc07d86c10d8a35e2928c01f002a031a922c28b051a0d5262bcc55093e315a917c50518f5486e04b8fc6a39730249078ca69daf00b4229921a91c3223427541f783ee08e44708ed722bb01fc6294ed791c2472c0fb48e183ee08ec10688e100fe3f9c63b48e197da03ec5fd8cf915d9152601d8f3683ef03ec0fb8ed700fe32c46528c531d1e1ab44408caf111a44ec76491150a9232a42f784811d2d07de0fb8ed700fe48ba2f3c13500b907de0fb80fb0a8623842f38cb101e600ec106802d1fce31dc3b792550b6e491432348e19dae150c0fb820d01f600b47f38c7719621dbc8ae85ef0bce49542db864720a2494476488e1201a1522922d0510e96076438a926c83ef03ec1e6841b0a8648bc9338cb116962d1c0fb9244a45f083401684531fce31dc917927b1811499e1e6841b041a3f9c63b8cb10ede4574928c5f9248b1ab4657515d8076083401685e722b93b5e2a18bec83ef03c4079820d1f6617e476b8f29155a07da8aed2550b6e18fc82881d9003e45727f3c3a70509150e03f854295db1ae45fc454381f61b145fd45218e5a1cbc40140fb81f649149289267240200b42298dfd07aa221c74883c118a608e42a185730b3e16846548ca5194e11dc282849f0a42199c2934543805a114c6fe83d51116206c629823900ba198c1e680fd0a86329c09b8125181230848758423194a32a42ba8b088a8700b42298dfd07aa222c40d8c53047201741d981a11112212c33183cd01fa150c3b5879124aa31dc3258caf1fce07e421181c3066e2bb2955c15706263da2926d24d0341499e07d9245195633e43558cae8bcf192c67c8cae8a87179c2a14ed79f663b5a928d24517d94936069819ca497150c0d085e78bce2012922c07f255e3e028e5c23917c53e063578bf89d13127c2538da4919f130c8ea40fba3663a2495580fb0472314a07dd2af08a6014c1e08c5301f616849288ca5194e220492240fba55e32bc62985bd08a6233c07d90b2919f192c5a38b4b076622242b7924d0ce503ee62992af195e192c23c9267194e16f4229849b01f6233c925867281f70ecc23c84531f0208241088b4716960f0491781a1033a3ca407d91cb1952480c6104f81968e2d2c1d98283245e091c1228f80a4cf16f40168453078214848e990b28a43014c4448881111615bc404881b0ce6148402e524d8ed64932928c59f0b4232bc6549251194d013e23e85f9009e457c9338e5ca55f0ecc8e752ad851a3d22955cbed1d1301fc953807f255607e48d9845317c608e474486af03463eac5fc52ab876601fc3578fe717f14a9e2078beea097412c089529582c2132c16d527ba4f642b292ecc7724ba30228e9c49f194928a6016845323a604ec514527b826a28a22ebc5d70e3a0752027c47d0bf238dc322915f009e1d1416d926784a61ecc3504b119e522c42926c801033a06841c380d31eda39748dbc245050546ce1d988f6a27711f42fc8e968b2717bc74b457b8eda164a272c4e518e2139463484e50af644ec8db91b3249a103c229802d2522300c541920f111631ac357881b18e601742429294a49b08e462551b78af6139489d91b32522103c6258e8f0d5e2204639888d24722cf459d910f04c23ca42428e5718ca3d5c0088043250e36cc0af8c6c91c3114c01683d51c4216dc47051b39e9e44ec2729248a277319c272d26709ca32b27c2c63908451396953926709ca32949269247192a314c747923f1102223412f8f5723ea010c6d98ca889cb499c6529267255615ec11992a71f0a44ec8d9804b090a13928d9d1b7090a114c6548c09192a40ec440888d2366139289dc03b1f0a4aac24292a724ce0f345a38b4b04c2443c72b8f29058a0a8c956804b24f63c2489d84cea55b4aac2bd9267254e3e141308b47169612148878e57058a32a48db8233079a106c64a84d309862ae27c2d2ab090a4a9c0af8f84a557499c91f52a9a3f231da953d267254215ea8dbc401236d4a961899096a26b129c2829134a4ef025493b44e5a1c201cc654814102a613942848c20a54711bc90152a1810e30ea94fc6b10d86393294ec3cb035200926fec5bd0b7237f2303c1f50c0d) (ReplayFast.packedGroup 6 0x34c83351cb82a6065a8b4c3b30b4206826bfcd7f024604ec6c2511d8a1611842cd911c8de311841e6878d0ffa1f0c37886e1097a151a88ec78d0a89133e2ae84ce8f0b1e148b44f0f9e1e04c408b8c24a18f30d411a8c30a10f487460d811d18093fbe38f84b70dea17a27d6d0c702210816105820505b53e36283852e96e744745b9867c9daf40cc4438e91105a129c90b8093250a05047f780ae813b3b5c04e926c9daf02745fa4d8b8f4e2c32445c07f00f6362a1bfc0071b650276958837f08a600b404e8f8d210e30248e5888b239630249098fad1dae3292843cf8d08a600b46a9920f210e222e2db83d51116206c02e8135220747dc63b4f8d88a600b403f8bdd1f1a440c2db83d51116206c02e813523ee2f9a881c07f210f3e345ee921317ce3b5c5f743578f1a1684903409da5620dfc229908706ae01fc03d805b21ee2d1c5a58c3b22ba485411a8c77074e47dc1428281194e08241239033094e0b6c4438e912206170c2e7917f24462d2c5a3876b0f0614bc37d85070a0a02746108b771951440e33d8ced0ed632c4298858b19490d5e5f690f706ae2f8c11a8be6a1ef08342e9922d1a9d0d5e0b883a7050a473c5fc86b917f633b43c7863722fe20143fe92d506ad421e1bf8eeb06fe2f727bbc313210d1e5e288831306b604443c28797003e027c7bb822496e7195c96b4a9982822a62259d0f7200d0dfe1bf926d09652af633d867d20360a1413f8653231e397c31f481d9e46463c0d0437f89662af41bf881d23ae329c5a38b4b23a6114c0168b7307a5333e388879c8b07333c65f8583198d0dfe259837f157b01fc55e437f903a4ac4259910308a600b492285b70b86173c1ea888b103601fc5a38b4b1f5a39241bf9228a5bb0c6c37d5245a0d24ac2914c453005a01740918c20a3af01fc259510388c21e641ae921322e648842e78547095641b403f8b4a9f7f19ec3ca906a89672fd42598bee9d93114c016813b24522dd63b88f5e89674914958881d17c212cc5ba4b739116206c02e813b024a31dc5b98c2096eb114c0168b31165e2fc424f83d31116206c02e813b024a2f9c5ef8b73874e025c1428e8523ad12ce2598b75220631dc5b98453005a41a42db85c30b9e0f54724888b103601740918c2106ff425c7a5809b06fe397476484ab1f7d3b2623085411573064c14244b388a600b41e68b31165e2ae41e98881110e222c446889b10360174259841b1d92119c83485c30b9e39248818be702462f7c87590971e96026c5f9837f0afa130c72e84fd25ba0fb2259cb2f1662118497184b3095641b48b98be702462f7c87590970a2241f45fc90290d722fec1d9878d0b42200255ccb2f16621184229802d079a126c971841b1d9241a42db85c30b9e0f54724888b0a82151c40d859d0f3201745f98be70246130c5ef8ab90136134a971cb2f1662118483485c30b9e39242a085a117f61ae483e8bf8a5c3110c2a34d7788d635da96ec5ef0e6a191240ec81d24da2fd440ed2b125ba207296fc3d5201a445240ec81d046a4ac48ae8be325bb00ec96dc20d0ba63cda96cc7710a614ac602192d125614b5e189867f0f2a4192969c5b72415475e1048e5d1e52475a8e0c24723814ad62e98fd0903b207403d924581122fb2860cf270a323c2a40ec81d1f5a2f9a40ed2b521824b5c969881d1f4301fc61d481d805a114c1ea8881109220741d39245050a0a04104824100b601fc5a59103194e473c0f78247195e308479484790a0e065c0a08fa100dd4b5e016845307aa221c748888110924ac402d8be1074e0a141048281248a473c12391f725ae2dd46b581ef1e5230840cb81a10a0e05042b98fdd0a5a0c1c3b5835aa5af0e9c9228b3117e22fe40f78f290d722f7c0cb8bfb02821e3c7ee830706b54b562cf9028a5871bb425b51f78cae45ca881c3a7248a484c8b9879908c2173c22191f6a183114c01685b72586016c969867b1e4e484c3b5807f168e30ec6538b4b074e445c14282811842082412385071cba3ca492691030ae6126c860852ca5a7010c968c07f19593c3e7878c3ea58716dc958867b0f1e2fb45fd8be1074e473c57652b180862fda881c6570186440c112801f2561451e23c85090292451a958c0150181483e6a9920f1ad5356e0448d5aa54b0dec3524d5b80fe356a6dbcdb718ed3e961278fa4a4fb04a402e526b8dce1d2a934c7310e5a1912930c3a905094976145828f03a545561d488f69f4b094c16d4f8d97e2483c5ee4e398076498400d80471c713d26145927c8203092c7a4404381f600b42298101008630ec65585b907aa2204445888d103601ec5f68f8d22aa0174629812f026204a49588c77194e30243c883a9054a0d7a7c6c23918a633e41248fc91d8232bc64a843d24d63e92103c24b1f190406021820701f630ec080915518a6083413f5155805a114c747888b103601740978117026204a463b8c21194e4a94604420784924b0a080c04301f630ec96182390476314c106925d0492069c10f8129060e083492e824918ee081c61080931d8210f48aa802d08a6040441f888507aa16dc93452cf8b36433a2c9d11708863aea021c08925864b3c07d8c3925a2119c67c848501f630c474788811e7a2234021859307e14b4607d86af188d49a61248ec11f1649a2967cfc925854b363f99050a597)))) (q (q (ReplayFast.packedGroup 6 0x10d424d858d02ca31dc7e88c530056017440891170eea41fa0b2c45700a62d2c3b9842f0a62141428388af1952308440d816521de314c03b886f041a09341288e38820b058c0829085011206921a4c5d9041a15220d2c6af1ffe2f5a082c163000e0fa43428bcd16962d1c0d28cab0692329c09886ab195a210422e8c53235242c42e485db138a08d463b82490446481c8ff8307062a007c00d8c210df60414256883f112241c42608499087601d24e2c5f114a10d261f484211e5506965e68163000e069465381311f8a314c1a48fff19590d26015845700a60f0c3258239035b0174408907f2356141c4e28ca8834b2d1c5a58bcd02c6001c2588f9708b616dc2e885d90b8a17546528cad18a6392412481a5209a31da0d2c23908b2192c238812f21de20642b786ad0ce632c43b5853f202615cc2cd8c2106fe32a20b1ca2507d2058c762808907d2058c0b7cc971909058e0d68349035a022475d81ad000e06945e18bd102c62f1c2c88033088e09242c98bbf0a0e046c892849f179d058e5948b2d063e1abc5eb8249240e006c00a828100ea01c40b18379090605ba0d2c3e901122854106803b0d0a174c0eb81a9034a18247cf41ad979a06b47ac8c849d773aec512ca25210b02245084ebb944a475c75d4a238b9e288a75dc6af01122f5a512cbcd035a32145128ebaa0ef0924826c03d1e5612c47cb845b0b8a175431c8e4904fa151c1a987850132031a7dfc45d007a17441f384ad1f7d40e622e83c50f323cac2588f97209a3f7621d85469fa308342ec8fd09f63114c8e74a27841a4ad2003ceaf000d06b60d68c528eeb141c61043dba38e0f4a003c3db179a0f6c00383e90eea289c64292371eb3010c75dd017195935ee21083e0944f32ac42086ab195921061f480c88eeb0f6c00388410ee9289630a80429443474c40a48418c2a010c87b8cac8eeb001c1ed8fc519090f6e1ed8a1107b6001c87b8a148de3120c85f43db87b6001c04484030086165680b8c4487b70f6c50883db000e3f145e440c9884203221edc08907b513fe35786b519a10f6e0038c371f8a3c22003c3db000e0f3427f81ad969606b227fc7750de2001c1e683e901ea106c2018447079a2ef45e7859501ce13fc35c84a5144a2f4c5ed8a210b3612e23bacbc10de302240038f090806010c62286b918921bc48638249075233b43c7907725951bc62018043188a1ae462486852422118475d911d0f1a484c1d491e1244249846bd86370de1001e00383db98a630c40448bc2816714348e240078eea001c05983db10823ffc7844a0f8cae415a1edc84107d21a140448bbd17a22f3c096840901ce0f6c5078a118d6a2f52507c5d119da0fbe35c8bda87b72f445de8bcf094603d45e38a1114260a5c21083db1f62283a059c775000e3d645de8bc1108211741f4868501ea2f3c20480e701661e641f78bd5084217c451390b10c02194c34040b3977a2f045e780e7081203d442083e901662f1a7d8d177055e0a9c179863f0dc60b0c3044f598eea001c420808908ba3aec1f78f098d6a310a75dcbff089a00ac96a8c34943f0c4c75d821f087a3d62420c841142b1abc5eb48418d5e20f60448c44800f1dd41f48007107a32b2089c307022520f65e68c3b181204a407a8ca501ce3ffc655842122ae28421f7c5d1242502ce14b80b31ffe1082059c45d143e0abc2ed872307bd001e61d8bcd181204a4015805308e20f0c32584590472483c408881520fe20ac2818a1508b602cc20080f5194a039c42084590472483c40a882b1022223423886ad1962039c41e800701260fbc6d98c21098232a40b292ce942b30245e68c3b08b208e4907881910e22044325812900a6329c8508507195230842418165142a09241898fb100f1285663b8773052e3da4183834a8167116c02984590786302461d8239241e204483f8503102a20ac3258129005611c407a8ca501ce02cc420cc7710824adc3c8859b0a7e477424d9085184121066048ca501ce0f0c1f488411952130c50a88671e121e8a059c4590472483c40a882b025200ac14b883d0166002c24d81c10b6e190a3bacc85186e0d260448bc8835b3abc642927d069232b40d686938492088c903801b00ea0a041a791e0820b04147ee8ca9028247ba0d6cbcd1876329c0988453168e11c41f4868518ee08d48778811102a221481c8cab0492088c903801b035606b43048163060e2f3461d8ca7026230846e2877514a21a4c52b4349990a49f461d8cad179a440c229812f046a43bc40c887108c2088c32b83070cfe1dac3c68349071a32c296ac235240e482c0d185b70381058e140827f00e20de40b151d788c20924111865705020dd413f867f0422475a93ecc851d5e0fa464b8043179949de17681fca48b1dcc2984f778a223dda91ec71d055d483e014927ca123483c8484b1d89062c72916c1371fb23a4c8985229824643be01590eea43b1a1c1f6520fa47a22ee42188ba801b00344535077a2fe0d7a831c40d20ed259e21e843120c522d64b381b512e920f6017812b052e02b20e0c135052e070402e437f8986051491e8509023222cc45a883d11220dfc08141678906059a375c6eb0bd1481e124904ea3ef0f2c21984410cfe456433e51d7a2e61e341dc51d3910a0f5a8e7c447089e34d26dfc11d1b7d05be93b816f058a) (q (ReplayFast.packedGroup 6 0x47c7804b95826a35fa085cfad0215107e1e283c70c16107c8ab89c90c1a272a5c0c9610c3e27f25b2cb8116b62d940998b6097032e045ca812f17112e06098813b17014a8e0938bc6a20f1d7c76187a0849b012412680709c3b1d7c8834e079c0e35521fac3f509a129ee70e8231046634920f5c7730272129c53d41e783d6079a17dd05d0332067417d8ebea423130490852a18b161db45ac4f5f8eda3d7a94fcaad00494a4632b91e7034e19f433f85dd0b9612cc3af8f630df61464222528d889e06f23a3c7471d321c4433c528b802a3eaa942c8650d41337e684808319bd38f61258e3ca33713a48cd47ad8f5a0e5a0f3c1e700493b5e380861b0e751d867c8843700c513f63b087ba8387130c2bf84fc837b048476b4005838600140de47678ece401a93ed115201a3a3a1bfc46f06fd49761e383c5083d147637a86ef0a394956227849f1a2614c27aac4511d1e4954443842d1ea949560199254a4b71b8437785eaa4b31bd437184b6a4af1c0c2798ef4a48b186c46bc8d70e7548de306922ea46318c4786522f8d1a2402916c901244f1a1472f5225a46a323290fc69112031ea436a88d912013c3e01e8f0ea4233fec45d91d4a257101488a4e6d9f9a44ac8e9426384c639b246bc8d70da909ae0f0826b040140ae17991908eef1ddc36c877895af0a2c17982da87330e1481543958fd23bfa158c39905620e52198c34106622b5a907c3911df22c5256cc323067a0cd456c410988ca04226cec13102523672904c44f251928862298a20a0e71184839410582ee04128fbc457245947be1e291f6a3af0f0c95151d3889e4a128e7c6c9253d4736227928aa38f022c95051c581164a428ddc6c924ad46e636492589fa337347e8510b8b3a442a75bc0971d6d1bde75686f69bdf1c3c6f750958a264252420c44d10812a0e2078a82a20719748e650998906489237fc2ed0dfd3f4e2278fd29707037c88140db81b64262403cb37170514e602b88068a6714e42994e31889238c2855c44321553df63b084448007163424f844f0a0e3df48928003114d469e2248589237545de0a485090afa1ffa72cc511007a12c47a58eb903223962885c50b2215457e2428261221e395a83fc3c320fd453e240914e8eeb170c3ba51338f1a4884839404f882e013a1cfcf3d04c20e7a084c65700c6111400a8109044944a646280111e1d448e37a86e30975447674c8f731fad445e0d384b2a03f457c80f51038aba407a863c76d0ee6320276bc0311dad42fe09d90ee945308bc5144e1782921ffa703c07d1b312c963f18b2495ef1f343ea87c915ed2c963ef8b249b2f381c70b84a71b2d421613c82f90b0907de160839b06fa07da790cf21032d28860168a2100b91a560398077002207cc79492871cad11c634a81f508e141ce3c69072a0ef16cc3de50718a2e0f1c8dc506da1aa443282ec1570f453dee7bd904c96b3115c91345b388c22d620f8c1f10b661812802c1a724b51ffe23b84c3200a1ffa7fec6251629380e17e87130ff21d2a6f7c2e301520a726f3cde7045e08ac6f74de79c0608d46f34a65a3c21a9229bc6df25850d661ac853714ca29641918a5a94cb0cd41948a6495e33ff482e8af10faa2c8282ec7d30fce2be27fec7e30fc21f3457a4f179a4e33bc0908cfc85ab0b54891487f8a163ff478b887ea09b0f1422d90faa01301d41c180729fa311fc90f4497892e036c05047698e2a1d2a147c37b06ea1da210fc28f051a087a597c07f165d3e7e14691e69f13012c23f83fc806b00d475286f885230a34148815302152d4659c8b508df31b9c37c828b052212dc0634f59841a174c0ea429f851e0a441e3829e9e130a341458f089e1f11742e8841707c53c261d383549c7311742e88678966f48c471c8b2f01062cda71ccb3b1d5e2cdc0448b288def1bdc373828f051600dc22f8e390bc6076a71cc0371c713aee20192b082030a3c14681009c73083492e4aa78cc61bdc373828b035e0a5c11b85bd0bd62a9a59cc28f051a44ca1aec79906b929a612a84850ca21a8a528ca69065a2992512c51110ad271606082f5018d210622b84531c4d1ed63cc8d4e8eeb173c82e4693841a174c6a781d50c8e1e4c8bd44158d26103c20a8c8c8d27321c2088cb68b9348bc63c4595826649122c9c2491ddd152640288010e8a1ed416d4163800e058c7e4816488e316c430143498e421bea182c745060905960448bca82c7001c7e48c94800f3abc0828c3b1e1204145e08c3b089a2cdc59c800707860fa40b18165186e3f447df8c31188a00ac11c9077187e09242c98c171e1e499489441ad8b1230f20b2d20900861a4c6224163820a2f0461d844d166e2ce40038c3502c631140b2803d08ba17447cb83e7187a30fc24d84ad096a162409d906d201219e4618876b21de3a4c2984165820a30d40b18c45178230ec226800707d230dc904802d02ca431c8eb8c3f0276017440c881510e2221471083d5093616dc11192070cf60c1c00f80150ed63e241a54165820a16540b1c1050d5e30ea082ceaf000e058c0828165081202245e7416588020fa45e68165034b455c6554165807a0594656845d234d05960b282390692314a0b2c64b1e56329c098845700a60f0c0b285d918a600ac0d641658c963cac653813108ae014c01e847107860f8c1f28ca50862) (ReplayFast.packedGroup 6 0x147c29d8a771602016c381813f156616fa318c1770bc31f8c15845c1867a40ac58d45bf95c2028c8bf41b9a2262bbc8cc91811586492c58d833d060205dc4e889d30e0e19c49718b010ed23a743e2860b0c620ac458b887910f621dc2d6887311b222942e085bf0da61b5c3bb85e10372113c235868722421d548b752e39586492c58d8671067a05dc3ef82b110ee22943bb92e18a4a29da925c3010fe639f28cccac315de3a8c589919924670cec53b51998cda2c342458aef0fce444c0bb82b110f221ec42f88d90e1a1b5c570860b22f140ae18f833515c2073481551819d462c4a889caef221b09bc56150dd9aa233be03e8ceea1170cd45614ef985d60e5c77c8ed684d309a48cc4cf3955a0ffa567ccf3023a2b3a03cd08b00f1436e17191969b0b14946c250878156029c48445978b2e1cf27bcc69f03ea1a927b8c45d0bbe19f260ec12d026633ba59ad0b91ef12ad60f88605079600923e5c7cb156904a60948c2081ab1e3c06a438383d20e0a599c7991665143e287875b0a8d04a60948089182d2cce8b98f09222504a686e8129184a04ec60d914121b5066e0af819a81ab0a9406a4129825230a47b8808b18322ccc61785a107661e349254b338d9630a2094d0db184604a408e8bfd21ce30745998b350a0230bc305840f013a412435c8c2c82532cd45998c2b00fe022c5ef8c1920921abc616411d814604a408e8c17210e308486d914121bb01fc5ef50db811630627b8c6c1185539ce2d091808a0339cc83941c38e6e070c05385009ce7288c86e4dbd9c9215026c1c4a91c9248ca1fcc7330e620fe2059c0b321b5140639b857f0a0117de6de85b581f631f21efc45b0a1a143c7dc83df095e10ec2218e490bee16d400d83fc95a339242548f7122192b3e6d681251b052b3616282c102e52ace055829a9563034c1c38e728f971f2c55987c715611f2e3e887cb15992ad65688ab50fb62b3a96bc44100464b561ba8377044d4b3e22084330f0619fa965c433253b005c031525f8e3612da3cac77b0f0e3d8a3c1c7830f2a3d8a89bc1ab04ae413a155c71d05553b960498507094e40cc4408887109220b474891369c27195c7098ee48f371d6c3cd4d63859e0b0410c45638ac6358a90ec4170952190a8fec37902e546be55d8adf066a2baa8bdcdd702a60064038501d8a0a11d421748ab894e0f0429488a7115620244428649203a3f4a879ceaf21e5259e4b38e8aa13b12cc33f500d8cae119422247ef8fde1ef2330cdfd17890c5633083151f214016209903a9e13110c841909c9dcb195c22e91e7034e177c01f91fc8aab119c261857d0aa914ce257853299bf1a8435285b10c092e5e01681250a0e44925c6c42314f92de694e86fa947709d413b8a3a96d300ec802453d8a7a46ba5a0c2fd0e912cee17e87f90ed12cde1bd8f9a9653337c63b43838706497a418c715237916660c484870b3103ae0c583690fae03ac39388f9106128761c487fd164a320238bc71722f5131e38b82f7055903860708a1c891b22e443040ed819a123405484c71dca03b2344c4fd1dfe19fa213c42d084e15d424f85268853130c21684290afa2ca445b86890aa52ca620484c30852224c90e4aa7806a2ca45a0489f8a7612da01ac03516a11bde3258479113d00d65a38b3b166e03ec3578b69166e2ca459d86f71e1200d40808b8d172e2a9c5bc4b2fa01a44aa594cb3b043e2ca45978b469653117c5944b6982022da210fc249043d2bee57b8b2515f54b0e0c980728ec300dc3b05279809611fc93c52b7890616740af8f52a56b214c47791a0a38b21dc1584dbb96762d1c0458b289aa72314008841714a610dc32d83e107c6123c7dc4d4d8d461ef266ecc6b178a04dc6014087810e36ea51fccdd147e189c53a4cdd8c4a188c51e488b99ba33ac4458d4c99bb354c66e808319e1354e44580891aa5455e1e284330cfe17aa889d15722e5356e08d812516b534161bd87be99d305c46ad4a6586f61fbc1de48378ca2299208ac83719d2341467a81151a1d1d8e3b18e869fbb139450d4b7f81162f6a043c08716fe022c5c24a35a44a48d451a4eed811a34a2674cce91dda33aa674c12d023633a27a4c18f00e537f68e291c718cd2dbe5b78c6a9bbb06cc62d417182e237f25bec47b08392dbe0458ca696bb2df45ae807b16dd021e0438089171d372e0a492089b772d6c5af808d16c5340e67a8da701163662679ccf31a0635026c0c45d07cd22f60248072861b0db41864597917a165a6bec691222535be5e091c7238a37226b3c45d1fad358631291a09abb35846ae8081010a37726aecd6f011a35726b0cdcb1ac2020c7084d5788623f726a5cd571afa359c6a58d81010a369a6b3cd67010a31da6c0cd4b023e02146e14d7d98c2366408f8dba9aaf36046ab808518c204e40938d7c9aaf352c6a881211aad360663b8139024e360278bcc2517a2048c63c4dbf97e202146534d079a0e31ea0f9c37703e63d226bfc433087e15025cacb951e2e35fc09b8dbe9e2f2e5478b520183c22aaa554c1e124ee0bb43818aa89a23001c61c4d0b9a22001c6854d5b97762f340418bc099bf356c66f5157886e4b826dacdb518ed3eb620a8e291e03105490047fb8e5a1cbc3fd416b8ba6191a085c379021605aa5c0c5b70c362e025cacb951e0233a40938cf49e03))) (q (q (ReplayFast.packedGroup 6 0x321a1fac4b91b42368c1fa85890c4a2c2a249c1730076124c6068499893e302a249c4a5094e05cc65943f789720b541fb84931c7e369425383dd87ba2a32249c3f507ba127c246c4a51b4d0fde25c8e271c4a367c1fa84a307bb189457f4395882a0b567808c8482e7073c1ca848d07ba1e343cc803b147e05cc16a8c77026a302216ac6cb190204d460a4173839e0e5424683dd09ea1cc42e587190cee174c59c8e490cea005c22286a707ee073c1ca848d07ba13d43988173007600dc2e585d30cea19dc38c8b391c920b5454d849285ab181416a84df179d124e7998ec287bb0f742ef85d3092600dc6468bd5013a286a249c5df0ba63eb2246c3dd039e00dc2e987190f1a2d042df43f787ee3a042694173802e19d429e8799002a004c0b9855f0f4612ca0b9c799002a19d4259853507ba073c01b8013021a05cc0c985be82e719d429a8ec102220df4086853b091a05cc06f8498891b14d43c08675144a04440868f671d820df416c817287bb1e342e98e99072a073c246848508fe42c427a83dc891b1e342e98e99072a073c00b85cb0cea19dc38c84451672392439884f5169d0f762e98cd519560e6635c8cd2872b174c2ef842284c72ce41ca87590e5e074401d81cf006e005c00885cb0bbe174c33a86770e323d9c1ee8399091a14642498f9b166e098a249c78f0f1a1fb45ca8dc506b20a1451d8c60891b2a6c20e43dd8e5e1d8c5be8444872b0f741ca839987323b0a1cac66316a219dc1ee87590e5e07440e785cb0bbe174c33a87191ece124c1ca43dd8eb2172c33a86770e32198c1ee87b90f622d4424643dd839e00dc00883dd1d960dec1c291e9099d0f763f6878f0cee1cbc0e7803707ba0a3494884830b7f0a1450d43dd8bbe174c38c9064872b1d64397803b006e004c0d785bf072a3bfc87887c320521f143c7878d0fda412c1ee8b9509ea17822dfc03b006e005c0d785bf0f8a1e3c3c687ed0fd2170434d8699220e111428c8b9514ea0d6452e8a3f1db517060d784f50b821a5c28c8dc5172a178653a83591db629722e0c27d0d46121450d45bf8eb200442468d0504c70e1c1c28263099f09f450d44bb859e18147824493946a1246008847d07f6125483e448da1fa005c39787bd0ec643e21faca95151a13b4547429b8faa0b7c1c8887910ea217c47c829b0db21c9a1eec2cf0f66180a1c7c0d707e90e0e088801f044d0dc6124917a856b195c33c42ad882e294a134cbc30086317211fc2ff070508f61b8826d243d085e1728ed683ef02a486d41e79b0e072467581391a1d072e3af87a0839307246ce8c1d1a4d07266c38d08838b498c10141b999f6225a0c5c62b216103a640580e8830b1c0c6bc414f86ee09e41de414d8e1206c414c90a704d104f63368c7c81ef122c61d40ef85c6029438483431065034614c848d1cc102f606f84ce8177060415840b795862c640778ae1016e23bc4068aef161a1f949198a77030a09bc15840b795de2c343f282eb13aa440458080bb145613e439e87410e02182c589919f152e45fc17981cd016e02f40f3821681772bbc1758b0d0fca440458089d505ea02d405d80f7152e468c0688b1281ef2bbc17587e522022c0405d917f16261c0439e84e101ee2c1a077cb19161a2bbc3f2814d15c6138458380ef1456422c38282eb2226053c54b80f701460a6c53b885d030a471207bc2ff01ae04f407b414f9ffa2c620a6caef161a23bc4068b1921161f94886818d056103be84587e505d613e48c6818b11da23bc405880d056a03ba068c1c903a2034209ed11315de05dc4ea8ac303722c64175813d161a1f940a68ae114ee068419d82b110f2239c8808b01016a02ec0e281cb029d05363f282eb0e0a0cd4158887910be239c14d918d0e7a028c51584e11cd62c1a09ec13d15de06e458c8ac3222605dc53b833b00b6178419d81af10f6215411e413d83722c640a68b130e022b0c8898aef02ee07dc570813d0e461c745808b1b0fb60cf433882b110ee22949708778827b07dc57082f303722c64561911315de05dc15482ad063e028c53b805b027a2b9c1a88b1b0fb60ac443c8877106a21143aa813f0a4a2c0209ecac303ee2b8417982a9055a29dc02d80a3063e06e458c814d16261c0457782eb222605dc1b1838f10f221dc4738835108a1d5409e8b0101fe2a240c88a2b1af2182c3078a33162d07de0a68b1315de06e458c8ac3222605dc19a870d10ba21dc2f0414d95de06e458c911315861704318887911ce187457081f70e0a0bac42f829b01461c1c43d885514ee016c0558b010e3e053411f85e5224614ec50e423f8cc608fa0fbc60b0fc62c520a6caef0c3a2b840dc8b190e0a0bac8898ac30b8218c443c885f053629dc0528a2b03222a241b382ff01562c0438f805b01461c1c43b884510ea211c553817713aa0d7c1aa85bf097212ec22f83dd0dda123c2498491160e0434567814d0242053c00d821d00e22b4c0368ce2829f0bfc068c0d101f105360678ac314ee016c0bb89d5029e0534261806d19fe2b4c0fb821d253d18760dc8b1915de2b0c2e091130c6221e442f870710ee211441a88e702ee0bcc811917f014629dc02d813f027a1d54580852516360d4457380ff1512064451587e30c391d5657782eb02ee02d4515819723362e0c5834707835e073478d8ae08b7f) (ReplayFast.packedGroup 6 0x1f7449845598046005c38c855890e70d4c74a410b8a32042c36283c51909042e0858865878a323a42ac44108720ddc95248478cd625d241ac9790fb225da419c07519d1202e03a87dba59633a23e3c56110c91e0e13c82208e7b34bc6b4807f1c5506ee5c081ba869b007421c92c286030d34112410b860209d408546378f9a27f2159c99d0f9a2682101c9df0f9a278a085c10b078a318a0ffc203056607fa30ec8b5036206cc4cc4321937e14641e483c70bca3b8c3ee87c9137626dc4e083eb0e8226d2180c7390c3a1c443968637088210cc1e583c5002e0f2421c80211cfa414479182bf0602241c3c18e7112a21ecc25b895312b2031419080a91b35187630e8441086619f230ec61d0a32180c39e85cf08820f2c01183c91da6089231bc7390c3a1cf428c844108660f244aa86370c061cbc3ac867d16723c2a3dcc71b113d1ece396844108660f2c21c875f1ce2333a30ec7390c3a0be4085844100464b5c3d6d1b5076d18de22084330c6e19f23d1c433002e1de60318a1a8c3b18744b287790a321f348c789608c3b18743bc810b0e5e0dec1db8b390f0518763bc810b058e0afc178878308660f1400b894d23e618723bcc51912c6110421986790fb21f744b08e0312b51d363a689628e7b1cf41e28c8c8eef1d7c43e4763811a37423aed0851d851d56220802304411d363ec89608e930b0c753474787960f1c4dd8f0d12a91d062ad84cc897711041e58439078e12ea39ec51902160f1436686cb1c091bb639787591ec518760318de71a4a347c1148d168433085410c82c71ecd106638985e885b310644ab410b84ce2a9c21985190c3a0b648f786ed021610e494846ed878a2e9c3598ba88d9f3ba40e943dd94061f3450342d9821618742208433078a10e41e391650d9e2e9437683dd05b219fa39cc441086619fa393c43307960f141e491f30bd241aa383c2bf0dce1d22376c43320351b3e28c83c50d96321216cc44108660f2c21c8e710eb23bda085c61d0a3211041e284390d9e2e9c08591651751042e1e283c717361cbc39682d90e6210fc21c80210be2280c50387c70fa21e9c50289bb17460e9c1a78f41000e042a367c267154e4b3a353c34f0ce1187628c8441078a10e430e8b9f22ca1ae45d4428f888210fc17e828f07711a6e34d89f30fb227d230ec4410866187433f469b8fba1f845044699938e1f744e7461d84ce2a9c30e467592f61f344bb461d8c3a19c622080230449180e30187d50fc6282a318c7cd1315187621983c90ebe3c2c905460f8faa1f7c506460393821f344de45e58bca26fc3ec89bc8bcb1f8c3ef8a088bc31f8c4f94571887e10e48b585708b83184c30b89608abf07b430445598e3a076229ed2c917b506ee4ae862513f9002e00581ba8a330f146498433002e018c5ed85591962146429e8cd5078e0f2c30083c5083a272c65185f119b514f6658853d18ea007479e92c68ab310cc94e860b0a7a31d465885190ab202745ed45598a7a31d400e84391cf514f629e92cb17b514f60458cb08a330f141e385191c46102471945198806103c71d44f58e061ce224cc11f0931139e749852e899f276424989de8933113c0188ee489270f241e384f909c2244452189d680f33e6403c433994a20c8419c8a66892304d487744158a160f1425784a916690fde2838121234d0dfe2c792d885ab16041bf42cb81864a5c05f425d8ba62f520b9c5d30bbe108c0b941e7998a2fc479e8c6a83a3113c6f2417382e600ec0e78037002e00442e585d30cea19dc0e8825d05aa079c1fb82bf05963c1c27a86a71d6211142ac83fa87ef00dc0e7803b02e6074412e82d503ce174c33a86770a320fda0f3c78f0b3e1fcc0f342d5839e09740e884150fe613d459c82d483cf28fc0e4c1e7039204bc099812b19e910560e881730b450b560e780370022172c2e982d504fe286c81e8075090a18021fbc74709e90f767bc8eb10d3d0b562e585d31e6607d416a8eb084bb07442b98173007600dc2ef85d30cee1dac2db841507ba0fdc6608c8d181e3324234825c87bb105401b80110ba60f7220ac1d1007600dc2ef85d30ed616dc20a8d390ae6115c6d48e29026e129c8a48fd2882b05cc2e98e4487ef351467b8d2d1a8e141422784a71b723f4a12ec50508ae014c09b88aa83a3174c0e88cab03a205cc01d80370022177c2e9867704ba0f765ea808900fe310c8708bf484bb139c12e8cc117aa32346078cc900a6016c282857708d222aa16ac6750cee2a6c8b386750cee124454d875d1ecd0a6e227912f1fa5098e3fa8b4083a305cc0e8803b0bbe174c33a867709720f743a3918f0f1e098c16a8c7705360fdc7138e250946367a1fbce89194d0a6e55b8add066a2ba2131c6750ba619dc1ee87470f1e1f1438c874d05ba098c8c7803b0bbe05cc25c81d1082a0fdc14d8c0d0cee19d401d81d104c6177c0b984b907ba463c38c85d30e9a0b743a387c5082a1e3c1fb829b0926122c57e4493894a32ca14dc29b094e2bf45808ae90d6a1b3c2c8857706d21eb214dc499156e2b7457e8b0115d21b3c2bb8369066a0a6a1fbcc8907ee36846cd8589235d0fde25c90d1190d0fd62c48afc87bb00ec2ef81730972073c2e983f7082a0f7424983f5099e322228cc731002e172c2e986750cee1a9c222875b0a263d9a267c5df0946)) (q (ReplayFast.packedGroup 6 0x37b2052c76b01490e6e00a8f2c86eb14842a4436d889e3fb21a1c47d0a850cce079928686431414718430180620f6a0e0c23503810bf6227912485c728943cb42dd88aa44d2147c437215507de9348fa28323118489940038236000a0b1c59b10fd053e22a8594829b05dc0b140ff88aa15ea076c24b04fd03461e583c72461029638580a4819706d450040a581a2032c05280e9021614641e583c701da0dec18089cd029e0ef417c874d0c4e053407f8986829b0344065851901d203b41bd80a5077a0bc44ce82f90e9a0b741dd831f029a20d20a7c0d10602032c0528433002e007421c819112c20be40a780e283230c04068851901d203b44e681f904fe0f2c1e283c71cce191451a40ff9cce191491a40ed8fb2282a068c89701960bf439680a501d2042c1e583c701da0a3c1dc82c9059e0dec1ba88551ec641444d089af0c121bf4389832d14ee12fc06840ed81960bf405280e90882008c18f80ed24ba12fc317863520a21d2c37e86e101a20dec5328fa90fdd03be30e895d12a206dc4a640d192ca281c50089a10cd60b840da80d081db03b444b80cb01d2042c0778e0314ed03be96580a5019603b417e8a650e5a042c133803501de0f2c00e83c701fe399c0c88641168233a437086f11d3506460768e03019503fe00e8439106503be17e801d0872053c40540ed8a3203a419980ed07920f2c38a8ed30ce103b628c80ed0d32029406582fd01d20ccc532872d06f60ee40858267006a4b3c21f8433004614fc077889f1dd23e54389843f07960f240108ed302224b2c08a887681df042c28c87dd14ce2762076c10b014a032c17e851901d20ccc5328267006a0dec3968441087e0f2421c83c701da228c521874b0c5e1b8468287bd0ad21a8c0698fa481db032c17e87690a32008c00b802101da03bc773863b0c6a03040eb84c681df1f744cb40ed8526029406582fd0a3203a41998a650e5a0dec1dc810b04ce00d4967843f0866005c010853f018a1f744ec8915015203b43b685f70d9e227c6c981b713dd03b66d8866b0d7e27bc31a8dae81c7018c41940cb84e614640718a3304e6032c4c787090a3203b44d8925d097e18d4305862f12aa26e44dd82e1036a078c33585ad109e1aec82140ed84e603a44e08741136a225c4d9810b079e13644dc8ee90e260c844aa91bd05c203b448640cba0a228ca052c2730a32032c05280e38fba26da052c0cb04e6029444b89b301d227043a089b5021610fc2198017003a10e4010892b0a8e14940719051237a3a7c0c8898f018e1c4c305807300c202ac4dc8d5519ea0f3c03e809d1b31038e49589b3002e008448680c1014e13746d640cb814a03a421f8433002e008417e8343112e06541a685470182183c1d380e324d6032a071c433002e018444b843f0a8e03a482889e31276268429280ab10c5032e1d3839b063e008444b819503260d3417e872d003a1d0407182db03be03bc065905101fd032e44b817720a2032a077c4410046452c1c040cb927e242c4c689a51252269c06584dd01dd03fe0108017018210fc08681f7127a2424493899301fe029c6c241f78512008400b80c1086601840fb8a5110c61494488894313ae0b8c06590db06da216a431ce0719e907de144892d123a2414497836d05c6032c0fb885b8e56216a307c021002e0654060843300c210fc0c9810d172a1c5c49d8927125a24146e280a912520cb460245f78fba25ca1a1c10b0a320f141e38c9708361a62199c7dd13f10c063ec8518814b14643ec80a483b30d3450d40a581d209cc2208023137a282c1bd80a505e2076418083b683b309cc4de83a701d2282c28c83c5126e4b2c34d81930f8e25246e289ab01fe0ccc67e87390bed029628c8273137a2674052869a81d314640ec860e814b05dc0c981951292245c49b80cb05c602941a1919701d2218a3d5c3c507921eaa394c3c7246909ae428826a8c1f1f343e48a0883b3042c28c8023002e183c3948897119a4144452899f0e1e228c70189ff079e07644e748a58f9214620ecc4bf0c5e076445248cd8f922782452c7a50872110434f810b0a321f244ff899f12c6281417081b50d1a234c70088cd094a217414e47298f921f4c4fa460f84e614643e489be84e7146413987a50c1d1c2e1e283c7083509ce28c83890bca2974506851907960f241e3870b1dd21c4c77189631da6281451d82e704e6078c4d687290c2e1d048de828906c627ac48c80cd21111c2e52e810b0a3227fc44b89e10e160f3c4e7925d097e182c317896320a22814173827303c6267c2d681b503fa213c452884c912f0f1400b83c90042225a53bc9d514020f3c4f14a67879e27ba52ec7df0a31294e4cb80ab13b129468438993014a244251fc9750fa6270251dc7df0fce27d23ebcf3d02d91f3e3eb87ce9467179428c47c7887e008408887c7021928ae38d83c5079212da50ec4db121a45ac4da44bd8e3612f2341c43f00421a0a4e9c023002e076a4e8c3cb078a47424c5c023002e075a4bac7e70faa27e2367c023002e1b3c0ed49598fce1782483c1b712ed1f96472885d0e1a25ca3ebc7d713f21f444f947d78fca1f5c505474187920f1c3a048b587960f140d881b3133e27fc39085ea914b232c35688d2913f0f2c1e287130bd5225e41890510e2a02fc25e487b8e360f141e484bc90ef) (ReplayFast.packedGroup 6 0x397c4a742138a321fdc4ad848b0fda25941e583c70426397c4a784e90d223852109c5190fee256c3fa896109da13d447588d909161a142a186d481c714640718433002e084c3bc83ab014a10e42208023003a01cc0a984b28427146407187db05f202942208023003a10e480491b50769038e2198017003a10e41d980e2810f029428c87f70fea1fb42198017003a10e404383b30426038e13c80e284270f1c1e5841d0c0225944ad84d112be1a342458e4c810f029428c87ed010e0ec40d983c70796107430085190432107c10982d71c22473c72542d7a37646e470c4213814a198c1098b510f29084e16b8b91175a084c0458ead16cd086605283cb078a0f2438c85e30bd21dec7cf879505ae086205cc0b916e22d7c03f8b8e810f0f1c1e580a50fda107430087f5078a0f2424984d1083e0be438c85e3099e17a43bd878f010e3d9c16483b4892702941e2801d08723574804849309ca1e3c1da82f90365124e70487631c51080617681e30c324ad410042bd89ca124a07bc2bd1865029605283c5078e106c07b455b93660604496454993e648044c2454384e2253227dc3c5078e3b5227cc02d20dd13a613a826d129d13462e0895f0c4a280a267c3cb078a17a475685e2892732b40428bf6883b110400b801d087200841e38f79156a1a7a1d7c27504ee2552052c433088219fc00b8063014a13ec272886486cb01b46b243418912122c4e342d987960f1c2af42bd81062f9215bc1ed0c661812135c4cf04d613cc27789f284d72454249891681db09ac07689e509f227a2135c915122e138448940df887e0f2421c83c7099a134406f856c83270b945188ae281db13a427189f281d303a40c38189136d03a6486818d1229034692e89ca814b0f1c1e580ed014a182c786844108660f1492e8a351396184c30689cd13921c4c13540a5814a03a406840fd878a0f1c20d8c971391034607684410866029433c802310ca1e0c06892cb01da03f41088209088210cc052867904ce0f1c01a870b0c7a1cb464b82bd003a10e48048e57188a2f5c0448cac81a34b2c07680fd0412110421980a50cf2099c1e583c5003a0f1c06886090c66179479e85190e7a33a40c987fd02ee399c64b89cd130227241b28ef884e7122446b41939362122465640fd814a1104219867919a203a6074884712f103a6337866d13fd0296076844108660f2c1e28439078e03f43e28273014a03a44df8a0d04f20dec33f81931e1a178c35186e10f79064e22083c508720834316925b1a9903f60c980ed056e3a8c2208433078a0f1c33f80fd13a238d40d7923524ba273c4e6896d13220d0476d42b781da064c28c844108660f2c10686390512273c33f896d22ae1c844c8834118fa0ea41af419381da064c31c80f7851203da0c9c3c5078e497491280f7939e19bc4b640ed81da029414283b303ea064c13383af01ee1fe43f8860b014a1f141e283c708360a244e689d50dfe0b643a988e303be0adc47c919d03ed03de1e283c708360a244e3890f031203da20cc0d323f90ebe14283af01d90b6617682d8875f02941d98433002e007421c83af00e6018467443818d1e281a1b5c1af0cc617aa186c72d13bd0b661008ef30dfd0a261e283c702dd07d61e283c7083605bc4ab4193832606ce1e283c7146a0b620c9c0ed014a1f14133844108660f2c1e283c7051206bc0d98663032619e42f481f50dfa28d420e89cd05da4684475885111b21b4c34286011396078c10041b3878a0a240d780fd078a0f1c51a841d139206cc4b64289888210cc01180170512075c0e9867f13a10af69588bd68513316c0c9c61f088210cc1e28193051219fc07e42898c2e27ea0fac3cb078a10620c9c3cb078e18140fa827e81db064c07689ff12c6110421983c5002e007421c897900c61a040d98289080219b46f98d1b1cf64ac2144c193078a0f1c4e78c4f18a1064e4c580ed81da2824220843307960f14389819304d719fc2f1419381da28241e283c70c6a273c0b7c48902dd03b64b1862501da1f142a182ed04ce110421983cb12f219fc135819322ae1bf40e2419381da258c21984410cfe25e413590d3002e018c31287c505da099c8f9819313c21c0c0e241938f56246449c817f00b62f02076c54312c60bb439a826707960f2400e83c70a32042c13980e9006a26fc506872f01da399c34d873912f2281431281e304d649dc426885310d623bc14491f30e421bec76989390f8e1d444d6832f061a252c0c985610fae17ea144c44107960f1492d915710721bf438f89eb0e7e136c4f0426b835e22d2076c98901d228340768381135a0dac1448273137e0dec3e0896303c2146417687250e6a1a6c2fd855b0c4a252c4f580cf04d60af22a1c4410046150c2a480ed01d228341c082268a93258c2a1898903c227fc31085488a87258c4ff86210e6a099c1e583c70a861f148d188eb11b2158c0ef81e3140a182434286d30cda25e22b1c9ff12c61cd431085430a931f148d188eb10a20bb413382008a8727fc4b183cb0046005c1e380e9141a399c31f897903ae3772292c7b50d25070601781c085bb04e416e44dd8ae628fa249c4ed0925136632b911a898f0bfc5584495879a3c0219ec4551ebd0cc619e833085df1f54592418585de06121edc45d21c9098e3888262877b12542b143b986f6))))) (q (q (q (ReplayFast.packedGroup 6 0x7401080cb022a278c496872f06f60ee487e87c703be3cf4063899303160e9c121418b9c3a2e544d2859d06562ca208ac0a501fb0f141e487b881971e94133810b006a1464219801700c2021c052843f07960f2401087cd01960d4c1a783a7022203f43c2818b1676479449680c50229062e1e283c9031503f63e687a50866005c030844108721cc4396916507ba24dc33a868d00b62daa065c0a5019603f43cf418ba4be080a065c087014a14ec06540fd84ce042c01a8087014a110421983cb087203f429d830d1ce103f6133810b006a10cc00b8061010e029421f802101fa277c49691e50f6603040888b9481fb28ac05240d99286122c3e985510a3234dc6b683b300fa383a065d18f13bd021e052918f01b2182c0438275014a03f43fb810b006a032c0c58201133a074c0ca891683a707fc6f741958872007404380a501fa1fdc06c860b04ea042c01a80cb031608044ce821300e60b840fe81f9093610fc1e58023002e0f240108195148a043496581d316ba24dc06382438f0a0452109c2e104ea084c0ffc86110a207fa109c70f053237bc18f886d122d07f61e583c7059e0d841bb885506f20dec4c3860912920784136806d048607f2100c18b010e09d405280fd0fee042c01a849b0796007421c83c70e3a1bb40ef82cf06ee402442a8379130e18244a4826d00da2fe20efcefd0fee005c0108873032a03020c5c0a5010e03f413a87f7021600d406c860b0196146424d82ed0e061f3410082130e3a3bf48c982f10dda062c5548aab0c62077c0f1837707ba21cc3988b1084271fdc4d0837b21fa2304461854b0539080605280fd0fee14643e6808704ea042c01a80d90c16032c0fc83cb078e080438c863f04261d54733818b12760cfc47442138c161fdc0fc897b06f60ee487e88c3251e152c10984db12e1084e381910915522aac471898305763b3426242018fee14643e68703021600d406586ed031608044bd418b89e6062a100c6ed0f9a0f2c1e48aab11d2078c19483dd135e1cc43af86fa81971fdc28c81af2326080406587190dda0acc0d88674840326740d8897681b3021c13a80a501fa1fdc08580350a3207e413181bb040206bc8c982130e32032c4ce81b513f9032e0d791930fee146417687cd01960dec87e88c11186152c14e81b5128e03644f3429d927a03644ca40cb81960aca109c1af07960f1437685e9056606d431b8a008403029404381f904ea03f43fb810b006a098c0dd85190402084a0ddc3cb079213440dd873104f21c6476f4213814a1fdc085872904c600d428c843318b615643768a0b083a09e41ee868d1c363aac6a480a50dda10745dc87f70216007421c8043013a3954804834d10e61c9a100c27503f2189438187cd18b61564376827907ba078c92b8aab0317246c26d916b13d903f60438275014a2a9c10c80fd0c4a0bb4381821305ae0714052808704ea0f14553821901fa084c0c5827905ae1c0c1e581af2326456413a820113f606d44cd418b810e03f438180a504ea0f14553821904260b5c6b088eb11b218941e5818b09161b5c331829d035e4a6410c80a5010e03f43128275154e084c16b87030316122c0fc82ed11ae1a1427683cb078e18fc30481df1de90a7613a86250e060bb424588d70d0a3584475885103f20f141e3927703be106c0fb418b810e03f438180a504ea0f14553821904260b5c6b088eb11b2214447188f905da18940fc83cb13f20a741b28381031627c40f1868d03fa0dac369418b87960f241e387310316397c37d8341130a1d4411e4381888210e4342869f0daa18ac1a0436587960f241e390e90c7e1bec3a8875f1afa26a44c2836f233a397a14ec08701fa1c0c0528275154e086410982d71ac2239442e82ed09361c6438e89ef132e06d414e82f994a624c216bc7cd0fc227e2109c7030c4a07e424d83c90fda0ee4376851902161c6438e85590fc227bc4cb83cf036a271c62d863f251e152413584db071e279207ec219010e09d455381f9014a27cc24580fd07721bb438c871d0ab206ec4fe899d036a316c6f4928f04fd03f610c89f30916021c13a8aa703f202941e583c914161f4c28c80fd0e6209e4305821303ea3a34323427987960f1c20e86008427021c13a83c5154e08644f98a0b0fa6146405281f9091603f439883cb0792182c31589fd03ea1bec3c4871d0ab226740da8df91be2127c6fb41f587960f1c3a8875f047a26ac4c3836f245903f650583c5154e02942208433079610e434f84d114061a3470a8baf1c9a38b43ca86450c7e39442008719008617ac7558d3c810f029422084330796005c00e8439078e021c3e2810b03ea084c42a82d704f23cf403186a50d4643f4786862d0c66182c80d8ce9074e1e7c07e8c970b3a25b404e83410cda34ea16bc85505f2029422080230f59084e3e280a50772084c1b282d70c610d962208023236a421216bc2410ea9084e22080230f06084a136c6910701084e0528441004646d41094219a31e0292109c2d9014a0ee417c801d087216141db807506f2463c5018a0b130e2524346826d06c9038e35380a4810f029428c87f7010e038c4ad87f512c213b4305848b0fda2594220843904261a7c4af868d1c85084e28c87f712b61fd44b084ed09ea23ac46c848b0fda25941e583c70426099c36a86850d22) (q (ReplayFast.packedGroup 6 0x44413383c5154e030428c802301d60f2405283cb0a421dfc7b287510ebe05e40c68183091605f406f8a2b134e135c4d24183810e04441338aa70182146401180eb079202941e585210efe3d943a8875f02f2060c2458c7683070c94191892282ff26841e583c71afa1ea44be86850d1a397c4cd417d9c82389469980fb1bb105e60528267154e030428c802307920f2c290877f01d626dc4fc89a9019a05e40be8325126105f663b82b118fa21d4357918482f3008c4db8181126104460438267154e030428c80a50fd21bb438c871d022205e44f9899713de1f9410b4179822202940438267154e1bb438e83c9018214641e580230a421dfc07587590bda05f40bc8993091631dc19a896e82fb04440c68439003a01cc08880a5010e099c55386ed0e3a1c641e480c10a320f2c01185210efe03ac3ac85ed0fd210fc00b8021018e067408681c91652371460b8937126624a41848ef882f304440c680a5010e099c55386ed0e3a1c6437e83c9018214641e580230a421dfc07587590bda1fa400b801d00420e1c0bc87c30d0a3cf4063817d03922ca444589371266249c14a848b248905f60528759070e1f0c1338aa7004610e40d0824b1d2e131c1414179822202940438267154e1bb438e87190792030428c83cb004614843bf80eb0eb217b43f485650a96005c01080c702f207240ab8b9482f324dc499892f05d6186c77c82b911410446052808704ce2a9c376871d0e321bf41e480c10a320f2c01185210efe03ac3ac85ed0fd226dc4de89b31372263c245861b05ca085c27688d711c623b43428ecd117e04442a58e79125504461e483c70f8643c4168894109aa153c4da40c180460294060818b019503ae01180a50a421e52071c99d066a25da066c36906c626ba065c95902fa26da060c4dd12ea26da05cc6850d1a029e72f89ba810f008c05283c5002e008404380e90342029c3e280b90dfa1c6c3c587190e221c7483a878704d60724482892d126624dc49380a91b12363c2de819281730304011808701d2068440380a50dda029c3e2843f07960f2401080b91256241449d80cb0efe1e5437d81cb0ea2044460b80df05d224ec21f83c50872159c49784e3019a15340758c7b1b9e166424c8de2819710fc21c87331e7e2e2c2a6892e8173029c011808701d2068440380a501722d945c48d5b0d06305a05cc3cb07921dfc05c40c1814e008c04380e90342201c05283cb079224c40658b65017305e437d40a78046021c07481a1100e029428c80a7136e02e437689748173029438880e2814f14643f38023010e068407480a5145624344958017004203044d98523014e3632043c087014a02e406585191e46038e01185e1136d032e01180a507960f246dd85210efd02e604380a507960f2406580b900461464071817d8fc226f2071cf230149032e06587e70a310366396872f0f9d032e04380a507960f2405cc78f1b761dfc1e280b909ca2d0a043c0870042029421f831b10ae008c1e583c922d6032c38e887d0a421bea065c0a51456008401183c5002e031c06c892b126224b449784d70196365a06cc017014a28ac01080c7087e043401181c902a603640be80e3136626d426b8523015636b20bec9951326135c2918dad1c3e04d46a040e3866e318413790dd015625ba06cc0170042031c4db899705f20cdc6a88cef18c1021e0118087160a24ac498818d1add021e0528023033a0c7421f83c5002e10e40108087172a1be48b58a2b018e1c7437685671a0e03644d489a70a9a26ba06cc02301b226dc1928c6104de25ca06cc02301c60c9406c8c6081c726d42a689c081b309bc4b8854d12f5021e011892b1262021c065c26f1245021e052916b145624bc49684d718d1008e220802325aa038c0658433002e018405280870fee07641dd4087819610cc00b8061014a0f1404383b5077605f415f87950cc237f46b78fdd1dd9021e0658433002e018404380a5003a10e40bf89d9125a35fc0c189e3091631dc0c4818f0ae201cc06c4189802e00840608efd14a2340c09d8cf0830705fc6bf8087125a032c052801d0fda43f41db8f8f21c2055c0c48d4a82ff032c052871b02fe1fb437682bf076d05fe00e843903063d240bf8183014a032c0c483b70fea1c6c1e583c5002e0f2401080bf0332419c14580df01da054c70e91e709ca077c3be8ba10df5077e0ac828b0872007403a80a50bda1ba47cc4189802e00847c1418381961e8a0bfc87b014905f616382d3076905e621f80210ebe1df40888b048197099c05280cb0fee2a9c1d483b30fda10cc00b8061010e10fc00e8439078e05f449889d912e61c6c02d818302fe05e448a81fd1289060e1e583c91a122d6c19786fb0ebe26a20bec267014a032c3fb8aa707520ecc219801700c2060c491848b18ee05f40ef823b03f105f6043892d01960ecc05287f70fda10fc00e8439078e06240be8905123a07f68f185671cf610620fccb850f2a377a0c1c43f086610e4010818303be122c63b8db5170a36dc4798dda83bf122c686419599d22f0c07d8c5c8197032c28c819504321f4c3e689f2832b032c133810b006a02940ca871b0dda14644fc87e1231e282a0cac0cb04ce042c01a8519010e02944ec87d30fc2278c4ef818b8e221bb2065c267021600d4219801700c2021c05283cb0792) (ReplayFast.packedGroup 6 0x1a7c3e283cb002e0f24030836901820e441cb831f0302061c06f80d90e061cec47188eb11f2236434687a911ae1b4c3a880890df62dac3318f430f41032e2f783cb078a182c2e0841f039a17a2060c87511f221e447380ab06d202ec17580b90f8a1cec36c868d0f51018605580bb05d6021c05287eb0f8a09dc03080c111de20341cb81811275030605d80b9010e02943f5861301560bac3e2873b0e0603f44f14061814a029c38e828b0156021c3f584330796005c1e480cd0ebe0d4437d8061127625ec02d833b16c1029e05d80b90156021c05287eb0f8a03044d0861304ee2c54477880d1276060405340c1815609dc0558369017602e43e280c1019623fc47386131629032e05d870501560da417580a5010e10e422087eb017217bc34f87c50866005c346861311ae1ea458a920f0db6238c4778337154e232c40685f3072e078c0f2818702f602240308905123e24744928b6b047d030605580bb05d602e404380a50fd61f1430980cb02fe1b6439d80c111dd032e1758903018320340768396817702e40558087014a1fac3f987c5141609dc34683690176267406089ab0eae461c46d40c18156021c05287f301761fac50580b90d1a09dc21c84410bde1a7c3af828d133a0b7c1b487c5088210cc1e583c50792038c4bb839110f221d442f88f90e1a1ea44fe86d90e320a6437d81af173245d42f540bb810e02943f587f3141602e434680ab04ee10e422085ef0d3e1f1401183cb07920f1c145871d017626ac3af83510df61ccc1638b93175627a48c883eb139a23dc92e40bb86d21d5c3d48903101a25dc49b8323017502e60558087014a1fac3f987c507960f1c05c8a0b140609dc1b482790c16032c3a8875f03ea26ac24489cd0c66258417380c107220c9449b40cb810e02943f980b914061cc41e583c901962674145871d0df5032e04380a50fe602e45018731015609dc3f58a0b0f8a0f2c1e48293019626ac146877f0f2a1bec38c89fd01c604f44bb40cb86d20f2c1e388db0eae030643a88f923161ea49138986817302ac04380a50fd61f1405c80c10196034406980e913420da407589991df203b60c0892681d718ac144899081d31cc407480d301560bac05287c507960f141e48705162a23bc40688db01d61c6455387950df617ac3af81af038a254a075c7c501d2034405580ef1db60cd419b892281d3034406980ab0f8a0b64319862d0d0a0bac0748705162a235c472848910ba2724386896c81d326644c8870104e5034e13b80aa81a302ac13b8087014a1fac05587310e3a0f2c1e4828b0df61d7c06682eb0f8a034447188ef11f220341cb87310e3a0f2c1e4828b0df606040c3817b0ea224ec482891d1afa0bd406986f31249037e3d5890481b3008c2ad40d1814a1cc438e83cb07920a2c37d877d0f2a02ac17587c500460f1476b873b0e06086c4ed862b0bd6270c47b84fa819702e405582eb010e02943f587c5140e09dc1b480d1072e21e4473873b0e0603f44ee40c1817202ac1758087014a1fac3e28279140e09dc1b480c113361c7406588ef101a0e5c068c1811269032e3e283cb078a3b5c39d89fb0e06178c4ee878d14550306175920f066e24d205cc087014a1fac305862304f20342055c087014a1fcc01189bd0156182c30986250e8d02ae01187c5014a021c3f589c101821fcc4de80d907960f2405586fb0ebe268c05c88ff11ce1df406584f5030a2872055c023010e02943f989bd0f8a1c6c38c871d136626e44c7821711d622e405589bb12d206dc73740ab8f8a008c04380a50fe626f438e898f0e3226e410b88e510ba1c6c4d980df12aa06d432f80ab1255037e05280870fd609e401187c513821fcc4de871d131e1c644dc82e50c361c6c4d986fd018203643ca83c907961dfc21983c5002e0b643198685136212241e7806312d229ec46b40d985160a344c789a305ca1c1405c88ff11ce358439d860b0c261d1a05cc75706de0f2c1e38d7d0f5202e44bf40c18046021c05287eb138211041e284390e6245944dd868d175203045db8bb50046029424f80cb945626ca060c023010e02943f589c10e6226ec3468733136a10e422091650fe626f429d89b309b62ed2043c0a5010e030428c877d0f12008c06589b707960f1400b83c90a42122c37d8b9d01d200d2060c7c5021603045a886c70069032e0438023014a10fc21983cb0792037c3e280d901960e2c55385410e361bb437d87cf0ebe41441ac40cb81be1f1401180a501da03ac403881d019503ae0528087087e10cc2a0871b01da008c06f80d90f8a0f2c1e487850dda1f3c41881a11869037e04380a507960f2428c87910f121df406f80eb0dda1bec0768b3f087e10e479f872d0e66147c088817d066e26544ce817909c22eca0bec937124e24ec49782eb0e0a1534270859682f326842a689948223265c19b893081db06040c6893081d7021c00b8aa701d3099c7a18dba81bf0294043877d0f121e4401183cb07920a2c37d8733058e1cb415580df01d203b40d08b8681bf10fc2198efa810f10cc00b8063010d029e19b82b0810f02940438267154e030428c802301d60f241e585210efe04447b2875f0ea2200c38883c702f2037c4e089a309160dbc0be860b047a2404917897f0d0a029a0bec9c107960f1413c85e3137648dc4dc40df810e))) (q (q (ReplayFast.packedGroup 6 0x19441758c53190a329c604823508ba32940c091f719510bae0ff8a1885d30ba45e641ff87d207fa174c3cd05d22862080c06919d228641338aa707d202e41f4810085d301a430582e90139074e22b902e8357130c0f240b98a2241cc04d84610ca2092c834904f070643fc2e785c303560c640e987310172411c16d427d890a459482441ff849607fc71e8dc5040e20dc13e902485d3185464242df805600a46c8410188c21944905810104960b7c2e785c3015643fc71e81d3049609f670e80b904f90b9e328874285cb118415787230f26151a170c46100c90b7e21d916708c219440c586a31446428a16cc09d1c510b5e2c58b5885a7025c01241fb9956319c0fd8c52859f116c01f80ee858f09548bd42bf8252049478b42bb847608cc63042b9824a04a2110c3a7034e09248e18f03236e0884105843d1cad08fe0ce823f03410ade7599250856711848ed42b1893e16e41e842ab889215dc933429d8a0e49ca14cc3e91d890a5618b810e851b111c2248d2a83eb19540fa428b8cae3dc207fc11b0a0e03fa144c4a1093a22c2143c45d0f1a168491087fb21ae19fa0e9c24b1c7a074c942427984963eac71e828103e20e741d98e970d4212043b287be84eb02cc2a342738126047c05842638b42098a138c5a108b6144444e8545095209be3be85f50df509b680184b28447397455e40758446481c124801b050201d403883a723c2054c18e426b8a2239ca131c5d104ce2a9c1d98357206e148486a40d984aa03648244243881231a211ec1532231086e8d284cd0a1a14fa0f2c88f11660fcc2a985ef03c903be24280ef04361082113cc710ba231ba10dcfc30b8e176456883e68433126c3148cd881d3195c8b980e8842f3abc5f342138496197429c42038b220312100c499037a163c63083ab18e907fe1258e3d1b8a1a820feccf917f107e604d921a83ef237c5f941f58a2a033a0f6c40317d107963d286a083c70c4c7e541e197be45845f341df97ee001c66b41d3890206240e941d988ca482a0e9c48122ca3a1c06741cb8266046c60d41c980ae43320e2d2bb19d1005e00b850e8377005c59a41b5802e1e6a0d9c0171fed038600b80e08363005c8064109802e04220c9c01716d1063e00b8774831b005c34b418b802e3d820c4c0170eb5061e00b90fa830b005c85c4183802e3a0a0c0c0171cfd05f600b8e8a819f005c2224025802e0092062c17d019e33a495d80c481831ec4060417d9ade033e61c845f019e05f461b8faf080601141e1846d00aa30fc0c08ff317fe00c4819888120f631148b08c170a0e04841b6809324ca192429c824b188d06062018c3520f631147f98bff027205fc7f48c30819f033c5f0417f8ee608dc0bf417d819e05f20bfc48b1ea905f65f08085186505ee204917682f3142470b413d8806473208ac4a70a5104463b38224819f3abc067410b8a0a15dc29640cf88be033c33184e5186d033e06780391e5a3112067d07b019d03f624f858905f903be00b8fc308b612141f183e10b9a14cc6c140eda14a3eda075c25f0736413a074c6572139038e282857705f9037e00b8b1c81b31cc493d40cb819643da069c50d09523482068c50b21d9033e2728dd2819b04ec7d340cb88ba177c8d4820d157903166888c468183120410340bb802e025c01e8024817307b43168eb08157005c4b340a9905648ea053c1211dc9029628891b0810f0bcc0e6902280e7005c7cd8f7d0f7d01b6014811d00b9018e32e904c80c30f0c2828fbc806b0c4c8fd822680473c6462240219a1634f40828d30803b0b0c17981f6802f007400b860b00c2042c28c8023014a0f2c1e386cd0c0600d437681bb0e323c3420f401d802e182c030810b014a1c4492e87071e3e1bb439481b304f2185c4e54017814e01840858087004602940108017131e26e400e889723ca26cc48683cf136212fc1d780ab12a9007601180a7002e263c1438021137201840858519010e029422084390c0626f43ac88c10e4a0b9405c894113660f3c4d88741136a033c45084db0a96442477f87bf11c60d841c284bb1e0a203c4bf863303c2255200bc021014e01840858519010e02943f18277006a02a446086ed01721c444ef899d13fa25241e7828705be05ec1b389cd0e8227a439580cf017603045018063130e274c48380a500c2042c01a86ed0e2227f41e78439003a021c460807300da027400b406383ca1a3c42c401793fa02943ac80610866005c1c287bd00c625dc80d866d1a3501b605280871182018408580350dda1c444a48439003a01cc6af8dc700da261c1c290fd0b3a2352060c3cb078e0ada05dc0610a321f8c0528087014e008405488c1021609dc01a86ed0e2225244fe899d08720074039802307960f1c2ac8961036a316c31f8e67130e0a0c0368d5e815309dc03085190faa042c0438023014a180c50089a1112e47944f18a77123612fc05589648043029c030810b0a32021c01180a5088210e41e38719017600d43768603112e47947718ee90d3e00843ea89a113c6246c4b281d3036225ea010c017004203144e0898f136624344dd80a90d1a304a05dc02304ee09c44b440b9822a021a055c1b503a5029e052871d05161bb40308519010e008c966860280c3029404387f30172029c38e80cb01a60a2c05580bb05d610e422087eb0bde) (ReplayFast.packedGroup 6 0x6ce0fc8bcd03f232a465381f9190a1f141338aa7010e01bc6298bed02e631dc1d3913f231201bc65787a7169615e43598cab038e30840929147116622a40d98b5883f307e4122c06f0d722f620fcc06f00fe2bb20e3c2f309b106ce3ef8a6a82e708d476440879d5a286c04381c7036605cc3cc81a70cae3b0c122824721ea12cc12e81f882e7021c0e381b30f32069c32b8ec3048e43d483484b302e60d347ad809b040a09765a5820b965a01fc59841c78ba6083447b85d71fce0e420d9c1b3010e09740e3803b04160e9c1b3420ba4563c1c037820a84bb06cc043825d074e3bf43ae81d484bb071c043806f050a3b84105ceff041506ce04381730bba069c8f38ec3048e1d7c3ce83a71ede06cc8f8420b8b462bc20e7c6cb0731021e6a78086839b21047d8828d1a51021e043846123b1021e756806f039e0734043874904ca3b0a043c06f010e231c33d85b70bbe0dac10583291ca6393c6ba8d3f1c5e17c40228841005a101c805420b810e19ec2ef820b04ba0a6416c425d80de1acc657420b8cf61b2c959825c839f3ab450d836300de0a048c482ef038f0ca465840879d5a478433d85df010e108c1fc40878cf6172c8f08087039a01bc0e78ea9073a071a0e7ca1b0cf6172c2ef91e100de021c1d6839d155a108c1fe8f3304fd037663b90c917cd021e043872d0e5e073a043ca1b0cf617742e591e1039a01bc142820b1e3e021c0e382d101ba0bbc76c828081bb320406e837d050107367568a1b0cf63ab41d38397039a0d7a1cbc3a70b7d073e1778b6c838f071c1058e63040a073c0708cf287233cdc0ea803b1de104562278114857f016415f42b188aa0ac2074c46101d1033622a80cc803b0bdc00e40a78062029a1aec35d16650db602b836c86c73a641b143398fbe0ce21a8c45306a10a7622a829c8223110c088438f8a26424a1c5c44f11550e263fd8f6c8703116c20a436d87820db21bfc41707bd0dee02a86f686f3115c5cb4377992e320a0d9c1b302e90dbe0a9810086d70c9464a43698dc61bbc3ce4367a3ce1ddc54f40b796162bac3e880b686cb03146ea43639dce1b940ea4361a2f21ff21a7cb7f196101be0378ead069d062633b81891ded0d661ac8c7686af004c9294331866231da1a7c34f00de411450d4353892e009219cc7c90fba2bd2193c33914b229841938a5a80e70e1c0394351805a3c4a1a0c01f1d9d0cde19b8bd486630cc469a813919e10cc609d81351b4d0b6616c8d38851b11341464329a58e2f6a06ec34101ba0cc456d832915c90bbe57b8afb05de1f6457c434f99f201ba1a6c5dd039a3bc4142434187122b6406e433fa22233a201cc0391e590cee09c8278865704cc09c8bfe848304e4173406fa0f601ba0f8c59124e101be12081f100de3252120c32b143644ec120432b8482097c79d4241848211f41258e970bfe47aa120d239143507c619d8a1b065601fc0f8833b065602245f086cb255e2fea0f8c33b14360cec19581f100fe2fd48948be9254e090219dd23903e10cde0458c6e865f1e948a28556865707c491c8a1b03e233a4195913b17a90cae95786cb17b507c6197832b03e201bc13ec08b18c907c6328866316a201bc0f88c9d04fa0cd604480c483e329a430581f0865f01bc5e5432b80de0c967638bca864700ac25180a884f3113c13c431da4c20c6e75187fc85d72b348be429b8106031207ec40f01f909e67e988ad022903ae253829a8173104c05c408d82b64042005c297026a002a037c08d04f201bc075810080df0fa4046806f14d207c60f89206811b09e4674808d05d60ba61748bec85d709e41758ce8811b0fa4062808d05d603da184c03b054a03c48ad42e7894e00c417e427985ce09e217ccb4b05db2cf40458b2c84f30bb403783e904f10b6e09d90ef1d263faa14cd2351c51093e36f86ea83ff347433c41ed8942127436e40a9852e12440e080a9102902e62dd845309f101be05c82eb00de071405c406fa0f63ffc037410ba1de3a4c085406f83fe194405c8267154e09f4037860b03da09065dd809d17d107fe32880b904ce2a9c13e806f17d904066fe8d6f0cc202345e640e39806022c5de40b985ce0bb2005c00b016101be0378ead00d233e450d406fa0f60c7408083e90106031403f866316a201bc05c913f242a2cb417c40b9820201fc05c8fff179102e6037831d02020fa404180c500fe100c2238bc3006602e48758bd301c62f445e7849f0635038e8758bd3178600cc8348bcf0b6e4b7a05ccbc300662f1c22384030cc62d445de80b917a2129c8198139110e3a441bf8bdb11be038c5e940b987d202e2037c31d02020fa404180c500fe198c5a8804508e619440ff9173074e44fc5e883db242a2cb45e18bbf0482094c12784490a0e2f2414c82db006606f45de8f290342065c2b9814102b601bc1848bd283ff07fc18ed07b1522040218dcb2f2241040683d810105e301a4674410182020bc4186c24b227d0c2640f88211046220c44888b707aa0fc42ab85b70bde1e94812869e85f33e9404d82f38a364302178c06905db41ec50d42eba5163cb2174cc67010230ea080d07b020106066df8e0c820301a467482e902023ffc694410185d2040463b865103020bac8758c53190a329c65485d11c72359c22b813b0a0a1dac24d84e721dd0606174810118ee)) (q (ReplayFast.packedGroup 6 0xec475f42438052179a000cbc5057a319c2258c610576318c50d8c6b0a0a15dc09d80cd114e22bc446881b18d21abc02e8c730002350c63282431b650af663386c1066d0606018811f012628bc41d88dc81df03bc7d7833882eb16843c883ab033a4934400838702e903be0778181191e060415e42e9889e127c8958405201d0b7623e926e83031b240778181190909de008805e830313940c084e505d209dc7f482f885b30b74456903284ef13945f682f905b20d3c63b80ef04ee458462982650d6211dc2828caf194a308432e85f908fa127c2ba81490d3e0cbc859427798a632c411683ab0836325c13b8aae869f0994629834f194903ae09c80ea86ab101493e434f893e42cc4568188869b199c0304343808a0154237840522560184830842685f31b2417c433985f203bc0458fdd17910be60778fdd190903be22f80ef05f2022c5eb43039aa60d0a17cc6c901df32b407782d882ab1164029812522e2204440b91ab1d22199c5ac410f82aa0c4408742f388b2115469a42e188be040216cc6c3195509fe1aa83588313141422a85750ee6149a077c45f01dd04ae0958a9281df03bc50d8d43247d03be13281890bb2286c6dd82f9007e325413f8ca708b603bc91f427f979a08cc22c8053194a14148fb857505c2302445380cd255106260808265069e0be46dd8a1b04fe2f3464a8c5300560b6401e8189194e116c7cb84b10b4217142ea8dbc831311640298ca50a0a15d41708811114e45c4066812518ee308404b903f02a63a1421d833303110b8665285750a0a130c237889920fe154c9208cae85b3329464a84c308de2f3422c8c5305f236ec13f8c0923ee329c17082eb18ee0a5c179849105b22042179c4af234a0abc55142eb8b420eac3c8924d0342201418180f885c3168422d802b0b6e17142ea8e491ce631dc1578297015207042488aa50012238440842d98b42116c5e6845900a623c444e80151842142483c907f17da3e4c65742a981ce3292054c135015109fe11682331a3109966368ca9010a09fc654845f04c90a3624f8589150604e48a441b983a2199c0dc427f991613945f9427d882e17e423e901f055909960458bd284bb0a74275852e839b02c484f852e838f09f45e54039807204020d9c28d18e5062645e8e5682e7177c811414797b201fc5fc412f84fe2f6208bd07b00430084654802105522f4a010c11705c200840d981008043045c2308065022e06cc179834d028e05cc288806f195e04bc010816d88fe05f2097c4610f8a01bc3d3816d18ee161c09785a90d122a020b9c16d00de31dc65780070f4e0e3423085870f8a0d94037868915ea2a7454581450b2637020a3c2f3069a045c0d987c50b5201bc0b68c77195e1e9c1c684610b0e1f143448af502e6051c67041738b0e04bc540416d8f8a01bc2c382650f4e16a423087c50d121e6491092130a7e2c8c38f87d906722c841d1874a822f0d342c382f303661f1403785a7022e31dc1c6816d077605cc3b88af31dfe0e2c57a41739c8e1aec706416d86ce0d34179811718ee0e340d987c50b4e161c037816d08ca1a240b98e470f4e2bd47578d6b028f051c1758a8a82e71f1403784650d120f0463b8587089e1414099877116ea229c44c82650f4e11d44fb8b230aae20241b481470c921a1c345867d163e2b540c48e5f08fe2fb20b6c367069a0bcc08b8c7703660734653816d08ea1e9c2c3806f0a0a04cc5ba88a71132155c0a0814717da05cc2c9802082e705cc80b8c5282db01bc7238d3d02e637fc03d90171ae5045e0d987c50b4e0d342c382f300de045c0b681c70f4e11d412e846521861a244fb86bb1c1a0b646ca425d8366045c08041c78b0e01bc7238e151efe141403790c31b5604b412e827882db381435d8e2c822f41ec0d987c50b4e0d342c382f300de0e2c13286b302da045c69a91c123fe1f04680811b1501045e2c387c500de071c8e091ff0f82370c08b8a80838f161c3e2806f026247043e08a8082db099c55387c50b4e161c03791c10f8205c45b18d3919c2051c54581c702d90e2e3d38cae86cf0bcc642434d83660bcc1a643658f8a16a21a6c06f1bc20d3435d8dc8869b41ec0378de1069a001c7e48364869b05c468642f38da20bca193c0071f922f2a179c2a9036601bc35c8c730d720bcc757806f17b10bce03782f285df0bbc62342f38d721f1490682ef81062fe216cc12d039d0aa635c81b300de09fe0448c46836709fc35d82a9036601d463342d1a5124822160d2151fa10aa635c827f84fe099214cc1371fb23a4c08a427f84fe01bc83d828d81162f6213fc06f18e601d40d9425d8b6e07620d9d07b0366286a122c657038e2dca0d9d07b0365073e282838a836706cc5e68245036706cc3e28267154e021c0e7825d051a314c6548bed00de07e463b87c504ce2a9c04382650f4e09fc14c87c1205237ac3dd8eff0582425c37082a91842048c193429984ce2a9c03781f904ca1e9c63b823505323084288809b1e963adc5a58ca51cba15fc55c8aca853308d40918a5684ff302463b823508a601bc14b813520f23084288827f05ca40a46f58eff064d09fe288827e851b073c12e82650d66125416c427f85ca298a132c06f195d097664281cf839e3c44305916d0139073e03781ce83f31f143cc9173074e488c27e905105dd) (ReplayFast.packedGroup 6 0x11ec1c0818507c2190c009838f1f71038e3c89169249a3b4491140a186fe116c2a285410efa12a407740179cb2005a00fd0290d3a1e3c1ad40178cae11742588173003e401c2598d57002d00d601a8c6308be00d40508a1b02024a0401a80a1019301bc030c06118e1028601a8c6308be00d463980a10d5e31c2050c03518c6286c553810101420324870801109062cf428f8aa70cae283c28990b71b0211740ff40c9a1c200448fa815f02ce120c59e83331f31028601a8c6314362f14639846b18da07dc60c80a108d6014c0d540a18aee040428f903d11f605040ac80c901c6484405040c99e1e03220fbc101178a014c235815311f606ae63282ed18d1055624183ca821704cc0938c16819323ec81e847f0096283c12b851d077a42ba030c6c5000100d618b83d100c23abc03092bb0356018401a8007025d00d60d58061154e042c01a81f70446032466b8155257a33320aacc2d16aa05541108c5e82ab15dc015823902a9032695e83a70a3e032465d422380c22a9c11192bd078609446138b4d199609ec1108c5884f700ac092838c84a3119c02982ed0d5e32e2111c061257a0e9c030851f044632d4064c0c9049209ec1da8fff226e4b14372914310ce10842d184de8447119c02982ed0aee147c12491c11ffe4b143e0840b084232f42d18d8a83ef2f6450a8bbf165a11740fb8bd323ea059c1288a110ba2088a0fbc05708ce07da085c1ab00c20c0c1e2851f057e014c1e1806104923ed48fa9219021631fc626802b079231f48a9823905750f2603a8060821709248fa8fb50a3e0afc224807503fa1dcc3578c5f021633321e2cbd9178e2efc0938057078609248fa8bd306420cd603a8bd686070184144c153049201dc038843d217507f6029846719ae332c1768cb883ef0bb45e741ab80c24aec5e58ca1066a018403a81aa806b054c01a41ab8d5e327a0a5c1530769018622f83c900c20c940a5858f0aee0ca40d5807f01822fca0d5c0c117a5052e674806f0d0a11240a5807f17be2fdc28381ab061a03720a5c14b00de2f5c060834882972efc5dd8bd302f62f3a030c3c900c233a403f814b0b1e15dc0fb8328829701bc03f8bf719d207f40a58bf283fb01bc03f8bf70d0a11242828303035704ec06688af103607f41e24061979633a4030858f0aee0ca446f8bd280c333a40378bd70496440c0308bd30297237c1a4406180de2f5c5dd90c90ee601142368055164e2cac34284490a0a12243628bcf00c236cc26181ab0ffe193432788931152052c45b82ab0aa60a2447e43cf80de0f721e4c3c9079e051a1e4c3c917b10f4618b8fc908be0f421e3c3c7181d0f461e88aa707b6051c02783eb00fe2fdc1f6c6c117e90fae5ec83df809e0f765eb86c117a90f6e037814687a3117c1e8432b865630d40968c0487b31b045fb41ad8b2206b2077c0ef0df50f56189865709b24464112843b077a006c84643618f1e0d841af43d187920f3e03f86af17ee1ad47ff8bf48793285435a83c88797145c50743c99ffe2f521e3ccb707ee30a21e2d0ef17c50efe23d818487772fdc03f8bd682e700f46b389c502e6031a050c47f009629f41ff84171e660efc23886f50a3a033c05083d900490d5e2608356877312b484a40cb9e5235c201ac2490069032606580c8876b0924903801b00e10d5e234857723a9013e1ab847d082e0fe402743578902105c15685f907f2132c2648d530d3e3c143db8e5d1f7219021a4c6c506510c0e88180dc809f105c0278302862f0ed418b907b0d5e323a18bc3b51fe232420f1cf451ed2027c1ab8d59062e0d2201ac1e3088600d21dac3b517910ede3578c8f011201d461b43b5811201fc61b8be9076a01d464743b5a5761abc64843af841a05ac38b8f58875b195c8ba41d9889e119432b81d90cfe16dc3b5914907ad0ea63b9839d889e16f48598397111210b492143998f8a00021cbc44f225e42ca1c8c4051fc10e3611c9265057509ae22d826a871713bc05842d78ee20b5a028c0511d710e1e08f81490126451c45d908e857b11a415e4369852e04d40564367881e127c1fa43438686474a1b2c47d031506ae28281aa86b311b42348ce486a7293c7a643398672123471f434f90360dea1a6c3fb217a0d4a1a1c4f7015d0ce619c84a3094e389219ccda5093e367a12ec7730786141c0e48809111e229c12e433782ae0672197c5770a0a100c17342ed8afa0bb217cc02b04560172176c4c3081210a41e1850510d2223c45983ed0d1a154a15ec46d1aed03be7dc9080800300040778c7084cb220485940018002117c13280ef0002319c15e8faf18d50af663184e5078215dc282844b08d22f9463480bf00aa127c7f48c4b037300cc2de81b885630d0c022834c838f104c15840018002040205fcc63081e31a2000c00105f203bc1978a1b0d5e1b040d98d43066d00060778bc504ca0be400080ef18ea0cbc15e805318ea0eac2258aa714360bb40e38c6b18d21abc0d98261090a443c8af80bf19ba038c89891f7114e19a48d540bf8a0a00f479483330542472c05f8141183202442aa88bb22990cbe7ee8c6285f303bc63342bd8c5212c417542bb902245c20ccc431087639ca000c0ef18ea09947ee810118ce00046318bc5143606642d08c61057630640918c690afa29320ccc5a11cb2054c6eb8199033a)))) (q (q (ReplayFast.packedGroup 6 0x3fcc608405780c2012400480fd012e015c0cb81b5033e2eec5e9835900aa49fc5eb8bcf0a0a15dc3b984470782127c0c4842f0cca344a0dac2890091065e04b844721d64af40a58bd7177a1dcc1468bce82970f3407d80bf94964ac204bc5b5178d015e004804900c203f41e683c1012e052c0cb8411033e2f5c5df8ec517a62f5402b80bf064244ec5ec419f81f60b0a0cbc3c125622f5c5df8bd300ae02fc190817f17b233e4134414b8012012403080fd012e0f040a58bd7177e2f4c02b80bf0642064e95d8bd882970024024806101fa025c07d814b02a34aec66b414b8012012407d86851f9207f464f40fd97a203ec6614097a57a025a072cbd901821b145ed4097879a025c52580fb24fd025e9588bd7177e2eec5e7805708da064a030d07b00122a9c024806124fe018403a916c80c301bc0da80e502960af40e08bd1178e2f4c07e8bcf0cae14142bb8241177a025c5dd805500de2f6459682ed17960184013803317863b040d38fdf048e414c1694061893e2eec02a85050aee01bc5ec844707820f4c0e888810d721ad43b5834521422f6c030867b0d0e434c2d78639157d03f65e985050aee09045de806f17b21ae45ed83b3165a0a1414081e9048e3ca40cb8bcf02a203f490d80331785052e0a581b481cb06d4037844721d6055c95e814701ba07045e88bbd0272129c35c8bdb0766167c0cf80e506020a5c5e190f703cb1ad403041c180de07020dac1e517a22f1c5df8075036907960378075038306740a341b5979e141c0378bd9024e03f435c86b500662f6c03091b31785067635a809c831b0ecc2cf90d30a42081207bc02117b502fe78b81252545018604e8bd4809301247d780bf031a018205fc009079a02fc004818d09ca03dc024819d019230620cec009031a139407b8c6b088e06746018201239906767f980488327127c2c48507088e0f043b98127085e199492a418da0f6012608080091fba00241e680bf00de31cc0f280491436037c230878d0b4206346328c6d00120f34634841b0afa130c10d8b02831b012450d88fb167a00241e68aa720e614041de8b8c809300241e680bf18d601bc639804918da286c5e2806f18e631a42bb846b00a6002424f82ed06f231946918c188093079450d90e10092059c0af8b3d154e167c79a819c821311fc08488fa82c700ec7618a9f0546064a063c50b1e5e057c68a859d213247d40b390e101b6067478a801103e6031a068c4631e4a442c2ce850b09023cfc0da80d102c5060e89d80c48193055c28b810d0026017a01acfc901890026004803508be318a01ac00918c600d4635845b0202060c0e0818d0191079635c8c748383002463981c1001200d46358c7118c6116c35a82270d7231d43c682b48383002492440d188c6061c32c847d22161674792828f036a1324068418f9f0a16bc7c4418d8a1647d40c692b68307002450d417b88b62314156841700221ccc1f08f7b04f90026004803519123ebc0048aa7179201fc5f492bb02f6323435a8c9082f701fc5f48089186e2d0c8248c9100fe0edc5f44071a4f2108c0c18a7c809f063c909400988be00d402781e7154e01c495d8ce9257601bc1dd800902f601fc1f6417b879e002603783bb064a05ec03f827117ba05ec014807f00c62fcc105844b0496197467c8be317de08e4004851122060e0c04d80dd060e0c6472e8297026a42a41a34009898615f411c807f08ce112c3428bdf00da14244088813074222648eb81e50aa61b14004830b0cca0702138c0630416116c79584b11f2e18e42e285d50c563ecc7248eb90a8e168487e824b0d4105ee5dd806317a6082c5e7817b0d8a2efc5ed85a1076609641384071806a013c0f382bf00e20314097800702c901c6027803503ce0afc038828700ea335a143c035009e01c40f382bf05f60cd4553803503ce0a1c226824923ea0dc47ff8fc5228230ac6658c5d18fa48a440891d7085232e217dc075193d01c60f382bf154e0b8c3578bd916aa088403886c119a501c662f823906e230b412491f5199a1424225914118fe48a440891d70c920bec6098f31074205041838ea100e10bee7958f970c720a0c36283b319b5038e071862885c71abc650422184423ed215fcce9028e2a9c15f83bb1ffe0a1a162c59d02ae0bea161c07f17ed0afe357814683cf0afc22f868517a201fc95c81e6857f117c5e8807f01122fc461f82bb00ea330a15dc6af1989013e22f804e84c73abc111cc3f01062fc2027caa704464444131804f17ea01bc1ec426380fe01bc1ef422384463f241318fff17ea1ad45fc426384c63f245fb42438476090a131cfc91f01088e01a822300d20aec674807f04c50a1e35c86b509fe0a1c66a426397ae2f641318a108207024c0a481031176451a131c26307dd0aee03f827b8d5e2f62050c27b0baa1684050427b882e116c90e864321020f8c257801325b909d67e48ce882b32eec1938bd8802f056400b422384463f245f8422380fe2f420c1c46108fe142c26480cf0ca611c4777855d030507fe21181fe831f11fc025818f0992481453e41ff9fa23e2453e82c5058641520fbc3a724261e6490a835f06ba3b720d5c3a70b3a437a0aec5a10766012c68a8fd102ba1d1481641858b4214041d9852082e70e9c171415988b61e6413a40ef88f6105c1fc841708b6) (q (ReplayFast.packedGroup 6 0x3e417f90d2814f01543259059228d01fe053840f24fe125403f82c117dd029e08580a702ba082c0c08173029605d41944181814e042c0ae80e3a5622f5c2ce8349074e038a0aec3cd1a2a44440ff815d018e03ec1f78bd882974ac43628bd68217029c07e83a7088e060407484690a0a052c9588bd717762f3c02a83dd021623dc0ca414b874e0f3469191111fa207fc0c1812901f6052a0c1c211074e0a8489380f3060a168a0c0c3a71a2a4ac45eb8bcf02fe0cdc2cf834882ff03f49588bbb08da01545eb8bbf0a0e1abc5ec810b19f20652085c589093e111c1e081b8814f01bc085919503220f340bf81470d6a029a085c10b1a464aac05bc06f074e007c1e6818108460d8419485a30b0602dc74f81a08217042c03783a7088e0f340bf814702a201bc1d383cd003e060421183610652168c2c191270e9e02da0c0c60b014e16fc3c7831b19d905fe03782c103fd042e0378d15028e0e9c223810b02a306740a5cbd1177e06f45de410b80de3454019c14703ca01bc0a383a70c16042c04e85bf00662f445df8bcf0412141c24f85890d720744194876b0b3e49341ba4057881e0f341e08a4b248e308c6598c0b00ae31520a4cc2d198a4a3460941299856330c9468c10821b43147ca410b8c16289c04e8bc280af129c9328264806b012402b803502163ebc062808919d22f2c00392bb025d042e0248057006a3ebc13a40c799ae1ae466c4097829a30f201ac057009200d41318035012e015c0248009018e3abc7f9806f0046111c086808317ce2f743b9828d17dd031e0858eaf05de0af47f9832b025207c423280c717c231045ff8055039d042e7f98eaf05de042c094c6af004504362238c3517fe1dcc1468c3c82170cac232865720e2031410180c78106031a07bc1df193d031e5ee8031094e076201ac057006a0122052cc3f01122f4204bc057018e01240048097006a3abc064822320f607c4011810b0822100c879829d0d5e229c17788491c7a029407b80dc82173abc06490f30d5e05fc14e82ef114e33e471e884918622f8c07bc3071fa903765fa913b17d502960c18c42806b33a495d8035064e04ba04bc0570092025c75780a501ee037401140f7890238f46e2820681bb1abc17740c9982e020c5ef40c7818e31e461f81191849031e08581cb1869029683d809780ae0124004809719d20024208840100920f3403480a51d8a2f547ba8158814b012401ac0890069025e04b80a501922f5a052c0431079025e6748483240e006c73d405780ae3ebc004804900ae025c05280c724fe03741b8819e81d32f4c07d8cca81bb031c207851120e60f340108cbc818f0dc406e92b117a62f5c086837125622f5c5dd80c704d103761b8851120e6029c3658328814f0f3404e80f6812f015c7d780490012029c04b807501b9021e6a7878d010d02ae0918128814f02940248009014e03ec055810d01f62eec5e98bc3018f1abc5ec8bcf0cc60d540638bca815703ec3578192814f029402b80490012029c93f80090092015c05280a7080602ac64f8fc9058502ae024807522da0022053c0a717ae11840558bdb01cb1e348ec40ab879a0082053c0a71f6a069c07492b0814f111c1e080a700ea3f2462e8c2b193e332c64d922919722044901842902a1029e1e6809d0c16108c05382350d51029e03f8a4702462f7a052c0570092002405580a7079a3ebc95e80a50296032407240a5a0ba027c2ce90eb08c2029425e91dc81cb052c5eb40ab80ae3ebc02b80490012025c03780ab01b9029e02b8faf0012012407280a6821b33e413d40e581f6032635780e4818f44ec1ee40a780ae3ebc05340bf8802149424a40ab88c2345479792b723ea120c0b3838503ea3c5483b40a780ae012400480a718562f5c09180ab182202fc62e8fb5077502fe5eb844721de20544428a83197102ae5eb83cd018e02fa053c05701be142c037814701561ae419440618cae118428591c921063c94255878104d9015e024800900c2015c0538c7d18f203242e48fe9189a16f410b805507823fc47f98c7f180a454c4408fd28193029c02b810d0192306a086c04900ae029c63c806118fa00242838217088e0f047f98c050242129c0868c4d0ec233e41838c7f1f9a210c1bd410d8a0e0f041cb90b3218e2204060926518fd029e02b8061009200240538149021a330c7f882ba821b3fa40868ff11fe606042bb85050d5e304c62f85bd067506063578ccc821b332c28285771fe6017c0328c1100260044218843502720cbc1738115021a327c20088a702820fec44c83568293062465f8c2519861424234844707823abc5f88ff302923034018811f0302024c80a8cc10c963314109913b008a32620c4c1890ee60f047578ff3032e07042088403036a2f7c6138c29183e0154190913b185906d62018411088e1abc0da8c13181e44ec60341c19fe6065c35781c117fa0b6461341c18ee6111c0da8c1319f205fc60040a780ae032403080090092015c0538cc30382331406086c5198d070603080090092015c05386af1985029e0c480a7081e100c2088773088e3fcc0cb86af181606d46168c292276307a0dac4a70a0e0e5c29788a710923f3c1838e3d0ec2317a053c6af088e3fcc36281b5014e30b40608c2e836b304c0608c14832f049c09c8bfc83130f345258c2b0932) (ReplayFast.packedGroup 6 0x452083c32d020d0676206912c8333458c54c8f76832f023c0cacfaf0105000e00183388327000c179418f800606920c4c00304fd060e00182a88303000c198417f800607ea0bac00305bd05ce0018b4482cb000c5a3415d80062d2a0acc00316f505460018c768297000c69d4149800634320a3c003195904fe0018ca8827b000c713412f8006367a094c0031739047e0018b9e822b000c604410b80063652082c003195d03f60018dc881ef000c61040e9800637d2071c003196103760018ca48193000c5a440c7800637c2062c0031bf502f60018de8816f000c62940ad800637e2054c0031a31029e0018bec80cf11e42bf8066814b000c64a40a3800632aa04bc0031909023e0018ca68117000c6334085800630ea041c003179901fe0018d34804b089480c802480e31cdc3d38a86806b0a5c01a40678a12029a032c237094e04e41d4405783da23fa005c4a3001501261878e3c8017124440a882b1022223440c884b026a0a5c11a802b0152002c0588611253500d6049811f071602b200fc76b0cfd005600f85a2801305a412d8eee8007000c00486c9002900ce7ca82a503520adc0ea402384622b2200cd27500cd005602b80030012022c5eb845f191d004632b845d044a1a0400a8d1d1b01000e01a8085006a004414d80191f5e000a00cc03500d201241118019081e012403f8034803301240118019006a11b402a84470782020c7f98bff094e40cc44088871d2200cc620850522a20aaa019c0350106012401180330d82310a019c0350106012400c80c50066008c3628c491e720192019c049006a01a401982ee804700d403480570046012601a80850021006601a8069003233a201ac03504ce015c27286c917ed00d60478faf00e200d404780110092025c5f08bf117e63fcc5ee8bb1025a0cbc20880dc812f09dc79e4071811e01240198eaf17f100d601a8049011e00447f98faf012e3abc5f58bf117ba100c1018070812f025c01a8049011e3ebc7f9801122222f845f892a717ba1644038d1cd00e1025e0478faf1fe600440198bf9012e304c66288c907d2080c09e8c2c812f32845fc92470096232485a8ff31f5e30b40a08c13242e3312047c011009200cc0e2812e80671af4019407f810630f2038c31f03c100ce038803522c201c47d78ff3002211ac3428057078201fc03480830046088c064803317fe192c090850706da229c243811480ff1abc03880491f5e3fcc008868500ae31145fb80f71822330c615859105a101c602b80191fba01fc13380028033015c00c82671fb9015e037805720f606cc1338011025d015e83d805700e201fa044c15320be40fc18c843b0d2901fe062810119d204140b240718d7a006202bd07b0006099c03781b30d7a000a027d1e71d863cdc54f913706fa2b5a001c011006a01240048003009e33a403880892222015c622407199d20f3403880210a7901c60378ced031e4982027cce900d244440ac4003802200d40248009154e000c674804f222233a40348159107a015e021840f012e491a027c3cd19d2373402780708067311c60b92651889000e008800900ae2a9c0048049006a0044019833f00fe000c72d8ce880ff2f440218cc2800733a403488fb02b205040218c451972000c61540338066015e207927f011230f2019c06f08f60f340198ce91b9a012c0b390091f7621bc67383a3008246b4211834c806702940d68ce900de11ec1e68dcd009640f447d816720123eec67383a3054246b4211927907f6399479984c9017a496455d8b0915be0d9c0db8c54802300d4024800900ae006402f802700223fcc7d7907b074e00cc03f8ff1011e028c3578cbb17f233141748ccc81472fdc6618ccb05d232e2047c2e3193d01fe64b805f00263fcc7d7907b074e2ddc09486af1fe20522019cc971eba3cf409486af0291006602b8035009200245538c970066006403f83bb256202dc5e78bbb01c603a41aa86c507ba06548aa832880ff465403f4019806a2a9c004804900ae00cc1e6841b192e06ac03f80e9016e006405180fb011e3e1c1638199018d028e5eb86c505d62f6a047c0fb182232e408e84a5098629bc8d28a6c803300240248057006a325c5538033035601fc05b80e900d2147c1e6841b02ee0c7c051801917ae2f3c04784c3104e1abc4228bd9027e3c744338a6e80333e7401680fb18562d4c65c80fd19ae3cf4130910f22be0064008911e81fb111c21491d711021ae410c83d2816f2f2c07d8c9e80ff0e9c3cc922300fe0e4c909407f80de06440fc8b5706b900ce64b84470066326c03f836b016e3aec1dd80fd01d22f3c5dd80550561007e00f878f063a33b203fc075006603f4074807f17ae1abc1ee80d917b101fe07d92bb19ae094464f4033a556325c1d38447257a01fc037803302a2051a03fd2b102fe2f3a019d2bd192e01bc0194057806a0124553800900fe017c0088fe91fe63ebc83d810b0802125471b916100ad042e01a8049154e002403f805f0022009c7f48ff31f5e41ec1d38eaf02164584094815d110e3a4436086af0292052c1e38cc082970a04129921505ba39a4790410b954e00240248035074e01fc83d8faf1fe6017c009844716ee04a408586c5029505767478c572159052e6638c2f037a3052085c009006a01241d38aa700fe3fcc2cf81a1249a))) (q (q (ReplayFast.packedGroup 6 0x2da033c0c5003e458490c4061889e127c1e0864b0ee601840628575203901862de90b3046e234202fc04d01f5009e0368082804b009483d814700c2009402c819700be3fcc0098027022a2ddc03380f680c30094026c45f012d0096041807d02ee01a4041806b00162a9c07c80fb004a286c2e9860b013a08347ac840102de3e2c0b58641204a3c9c93483fb20a20bdc2fe9294804b01a450d817700d201ac1ca80f901062a9c0058061093e3884440888d109203ec2a5809d033a00948f391c1034e0c1c0ae80a501ca04347e78114804b05dc034806b072a03e40418aa70016018424f8e211102223404e819d01f6221c74888490a3e108c342815102760dac23d90bd0cae479c761837d020600ec87580f70a0e0b5c01280e3009a0632081c423072a12e453640fb82ee01a4041806b00da286a07cc17700d203c60358096803f114400f408985220222077c06f0731030e23788ce8173141c736401d9d3e0072058c44f0721028610f8220812b12bc5684061812e0e5450d809d25620254047815d00c102562298115011e4014800888103420292033c64b093e113c1e0847900aa141c1b681210126019c404882f114e0d0a046c1d72062076a035ca1b00163f14005828b035a020a033c45506f5010628d8294803f0f0423c80550c96010200bc45705b500562ed84b51acd002e0058fa10291002e0058a1a801f01f4045400b801e020c005801704ce2a9c033801f00d6028403680a301621a140ae83a7238216fc89f91ad047e0254078808d002902c622b802b02a204ec0488815102e22147488097093e0f5c89e85b7027e19ec875876b1f1a03da050c06b02de027404b406b80d6182c050811f049e14dc24f85bb158a016c53c40a18c16108c1ca8097093e16ec0588a711fde29b2035c151027608d405c8096803f020c0338267154e003c00580170142007c0358f0f24d901ae035815d028e03bc11c81ef05722482035c02b02a208d40488819102e15bc748813b007a115c0518147082e192c3b986730b6e0f9424d81d30a5e04fc21590eb0185007e00f81a90d0a057422e860b07aa195c15c917501c6447439b858b14fe01ac2d140b183de0ae200fc45702a204ec3558091102e3a440ae814708ba01ac32b813f0a0a15d400f852c8143099c55380a10162029407c80a302ba3efa07cc3c301df00ac0ae8147047207bc061c45701ee0ae4283834f00b902c6050836b02a20244408813b08ae028c7ff8045078611e402a81470c96097485080f7015343ac09f40a1814a182c22b84790d0a0f0c0ce840d0be2223c409809102a210840ae81ef01ee0ae40e48a730c92181c89c409188ae42fa035c45d07720efc852920a808345bc859400fa2ba02a2005c00b02e20522005ca1b01063bac1338aa7010605d4005801722ba019c04880a11ffe01048e08657094604dc305815d012e09141e0809d037a03dc1bb850701264854556800f015e02c427b8298801f024c2838055105220b44248ffb004a01ac0d1800e8163128c05780b109ee06dc13c40219d260082050c4a3026e115c0a88323046a0a5c2db8fff09722a8491e867a8123024403692d1026e115c11c91f71fb2205440b881b10563a4405080c301cb04fc95580f68187128c283809306f614a405784f712d502867ec881123ee115c02a8417014a04fc83f92ab0a0e03da048c4a3026e115c0a88011046a0a5c40c881523ee21c44158273016203dc0488147027e145c3b9815702260d2a033c017011d008629884250a55002e50d801704ce2a9c041915d014249b408a808f001612e409b84a3072a108c536400b80160452008c18121de0542005c45d08ae1a1409b84a30016057432b802102a20f548ba80f701c6141c2c585290206229c09f884908f63f3c82b83070a2642dc0084021826e115c96983228017117422b8479031e0294005865702a245d40da4017810a286c0338017032a099c553860b00da061404b809d01c6325c800802080c34654875806080cf021400b8a1b032a028c0dc806c803b3b9c7b980c2802f007450d8f97032a099c553801721ce3d442e285d508b612c4042815d028e02948e48e591c9211641e18541027e03dc03385a101c5005e1338aa7010a12c4050815d002d02860d480a2803b286c0d9801d022a06540b8915d00da182c04b809d192e05740fb80e480db051c07d8096803b065477581b31ffe06541338aa7036645740b892d102ea072c036801d047211640ae813f038a41e405080f6803b116c11c84590d0a0dac09f9079098603dc288809b09a6007473981c4803b054409a829714be0074153406d82ea03bc22d81c10b3a08e422c82c5023a01b407b8815012620ac0d58151074e3f04926921501f106ae14b81ab09e202c20e5c45b0802105c96881c188b208e40e080a5027e011483c8db301ee223c288881304861ab40a88e7301c5071635680e283831674162836b047211640368815105620444468479008a047407b809321c629320dec405013906ce0ca926d037206ca072c151046a0a5c0a8813508c24004072813f01c615fc1c380f70a220b9452041b988c203940dac6b301c506ce0ca81ad835249b20d5c02b06d106a63558146834b116412141a1911a06720cfc297102a20ac139412b82a204ac23182af0e3a1c8c80941838306) (ReplayFast.packedGroup 6 0x20c05281151eba128c017829701ee09cc416888701620132008d0c3010500260848082800b037400280b716de00ac0a882350012024440a882b00220454251829723ee09cc09f815501ed00460b2815d0122205c74884570276195c22e8015003a17446b3849b095a005c09f84830376140c008401d81161adc05140118ba2359c24d90211c7100260b78009015a02f40748a29018d00265b782350276007404b4005816e195c0a880dd046a002422e80050022023c07b811520e247dc09f40118056054404781150122128c0cf40059e1e05fc00280f70096054c81e905f043a02ea002c47f141e140c22e804b01ba023c00290e1027d001604888171d22204442488191096048c01582350aea005c5ac849b1fae16dc0028107037d002602c815101ba21040048011102a205c4158e91005a348c07b402d812e00ac0478115006a474a004c15101ba002404b808f01ee02a424f80168013054406e8123001205fc10a8395084628f2004c1511082025c91488171d22048c11a804b011e059428382d7093e44f407183510a5e4ab42cf84010ed64a4c0048a7d04ae132c1c440239ff2177c01f8e13034e023401d8163008e013a00cc0550115002e06e800b020a01bc00c401d893e0d4200cc147003a117c016804502ca008c00e8097003202dc116803101a20544047877300ca127c1ce8115024e43ac07b4031805a011400c80b7004600747f9822d012e152c08a84a50cba0394018808f09720484524403188c6061a00cc02d008a008c00e8b0f011e00640a882310ee600c487580f7024e197488b8a5480632c3c04781510ee6025c24f803708a212e408a803102721b0c051803301ee141c24c8093080205bc07581cd1cee16dc14981da8067237c3cf81ea803300b400e802302ca2c3c0ae804900f600b40228267003a008c0b28b0f011e012487580f70a0e0c241528097093e00dc228815d0066028c6b181c70682221c00c8a4f1d220e94079807d06be0b2c3c580e2809300b47558437086a025c047803702ca0574240854b0972045402485c700a203dc0908f91034e01ac183815b01c2477c05c405182ae026c08781dd03c501260168097093e108c1ca8a6d02420392022c01d1fe2022a000c6c70001008e011845f0039008e00e80450046025c09f808f0aea3fcc0304023803a011409f808f0aea3fc404580ef01c6168c3b6916102a21e7c01140459f5e007600e92d1029500760348a1b008a0074033802d01060154031808f0182038c3b6858b0042045487580f705724a847e288af016e206c0159170804304dc25180211fb101160348a1b008a030400e404581461afc071401d828e2864041804500ce007409f85750a0a00b47e280b701020c340a8401d827e011404185750a3e01240518055022a01442d180e30e6e00745634051a55e00b2024c05523ed0116047808304ce2a9c033804902f6011401680a502ba04fc08a8f2b1f2e396420085d50b8a03dc72481790ae63ae2022c02d00ce020c0248267154e05ec22c80a502ba04fc02a8473008a130c83c80f70a22026c269805100be0fcc2f7865d04964a141c1405f911e22544098825034a06640a8405181a6116c1338aa70766168412c826f23b90126033845b005a014409f80a301c615fc39b805500be04547958e59223a108423e818b009214d4563404980aa038c024815101561dbc5424049874e01247cd87ca80bf04fc22c805f20f203da02fc0a301c604fc01685110136021c052818f0842134c261911514de017c44940878a22116c1b2405f9136130c0e1405180ce00b42d0805f00a2045202fc02d0b420ecc290845904ce2a9c09f805f01ee41e402ac23900a9017e09f85a108b609ac02f889d02a211f48d28135014a063c21084c314dd017e22d889d00be196404a408181223a4c066407d8eda3daa03dc03b061201ae0d3820f06a5019e0348a1b010601b4016c02d0109017e28880ce805b02040168faf05e100b6045807b005a023c0058083020a017c7f9849f0b1a0f3407a84b903061694516405f9fe6127c2c683cd01ea12e40c18a2d018216aa02dc4370cb619647ed83e6805b00b404b405599f202da016c07b004b117c041401f9e12033a007c51f08ae064c0a5400b801601ec00f400d894604ba005c00b1fd2020a005c00f0016020c0128197093e02142c680b7001a430c0a3400d889e11e432590b3001a221c07b8e91029e45840a84025801e0f3400581970a3e127c25c801f022a03d40c18f46803f002c042400d8236050c0068e0a801f0134041400b80b6003c02f817700d2016c02c800b00d6015400f8025012e04fc0ae802d093e14142ba82e9014a00b401d8267154e3b0c0d38247021a054409d82fd25b6125202fc025003e015402d817700d20164035800b23ce04fc2ba805f0626025c030c1151b9603da02fc5750a0a016428f8181012e00b424f82fd08020ebc1ca405b803e41ec041405580aa01a40cb805914350156047805504ce2a9c00f817700d2065c02c800b00d600940438191003a0e54211805b014501560478267154e01540bb8069032e0164005806b003e0094043842300d202fc04e819106c6016e07187371582016c53a405582ee01a40cb805901e1007e07d8fe901f6017c0a38059032e127c012805500c205440338505003e)) (q (ReplayFast.packedGroup 6 0x1bc0828009010a000c09f80050106001c0a880a3001a002c04b8453092a037421190351102223483180a5242644dc8138f88800f001c03781050146002c03a86b701150016002808b1d5e002a007c00901090016005800d000a3ad404b4005a0f6006a001c00b1a2a4a0400180151e5e0014940848302ce3f940074015a5024adc001400582ca057c2cf856b2502120c00c80030a16058400a80050336035c17a8078800b0054241815f2502000c002859f1ea606246e28f9d05890056241815f2502000c28581610b3e15ac1d88014800b057c9408003000a1e441d58629230602d41af401582ce01e2002c017000a005455381290037099c2724015802a006468a91e302be167c2b584831ae1001600c8015002e006c2479281096e001475e401b802a006468a91e302be167c2b584830dce35c200bc019002a057c2cf856b090600fc00b8f531f861ebc68a848f01b63c54166804716f1005600c815f0b3e4a0400d803f0ad6120c001850b1f86116c00a84c9053e06ea00dc15f0b3e15ac94080030b66025c05084e48033167c0af90cf002f4a040014015a1b235ea007c7bd02d2003a003c0070109004623f8dcd20d9003e1c280768013003400580091f5e0042004c1770202002c00484e5009900260bb800f20f60402003c017012e00340058007016e00540458b0f010600640a38009008644440b74019802a022c00380b7202e002a00ac00b02ee005c04b826709ca001c05b8ead0029005e00b815d02ca003400380b70016006416780192222002a00cc007016e003422d800b002e3aac004401782ee0b82003c00d0016001c00b84e5012e3ad40bb8101002f002c7578010800f002c0bb806f002e144400c816d000d006600b817700323a940804019835e0c7c0bb818301ea04540958100802f003c07b811900de041406e800b035e037c09f858108ea005c05282d5098610040b790911e56045200bc0f70016037c09f814502ee11fc0be8017042a05fc51b83bd14fa00e42114017801611fc0be865702ba059451190812081003e037800b02ee3f2400340018cc60002005c00b014d000e0058002801b002c053800d012e003c2728eaf004e0214008d2bb0011003e005800e801b002c0068147001f01bc001400d801a04fc047800f022a117c041801102a208ec8fb80dc8023002c0078115011e003422f8083005204dc22a813f0a0a0574053801101ee005c408805d046608e404580b700aa3f240508006802f002c02980a710923fd47e68141060e23ec47a80a520fe0412008c00b011e0034007845f0106014c22a8115027e141405383130022029400b8fd9102241fc0828f570036416a00bc00b014e08cc50f82490115004600580a711f63f241b7400f8016023c0068003001e002c91c80a6801f04fc06e80a5004a002c053806f028e1a140ae80c902e63d3c05b802b0472003c09882b901120212007c05308aa017423784c308aa15d42828811102e22648d58e910186154c326864f1fd60cf4296837300ae4412006c00b0006003422f80dd011e04540418011001e038a008c06f028e1db42c586c700320082007c00b014e05740b2801104be003a008c2610906095473a9111073e01dc8a785b10506426c1088604801b002c0ae80a702ca00f4006845f04c2004408082551cea44441cf914f0b620a0c02d862d0c090056133810080230984241815f0b3e443c065400fa3ea0402006c0250016029c12f800d0016029c12f808f01c601bc0a384550906432c02a8cf9010a02dc098802b00ba205c74880ff249e03da006d1f51bf90016230848302be142c95b8f251e8241cc76582c908c2120c285801f2391000e053808f00063abc00180dd000a001c7e48002801305340824007820a001c0524005800a01d495e8083022a051c0ae813f014247dc11c80b6800b099c5538075000a0e9c004815320be0c44126815d23d9002603a800f0106041415c8053049247d490c8fc9028e0574052907f014220448df80b6800b3f8c95e8083243205447da8147027e02dc2ba80808007023c06e800505c2002400180fd002a03d4330845f0216039c09684a30972284a001c039238e021400a800d000612e42c680f5030628b42d583ad08ca020a006c08b0022005c04540038006003200bc015010a05440998183020203d42c680171d5a117c08a80b70972106c0b784a304522ada00bc47f0362005c28b85a5142d005e1cd8110802b430c0804011802a051a002c00516de01fc83d845f09ca04f2002c0050021005635881048013139404b4005a0f6020c00280dd002a00247098457022a025c09b80290946479c941830701ee3f3c05c8093107e20ac44280af09ee40ea004ce1301aa00ec37c80e3012e162c00b849f06f200240b740178612479c941831523f244dc18781591ece02647e340158116001406e80b7002e005411e82b8802b02dc1158fff0029005e04b8017047a03da00bc49f0456115c283812514420be42db88171d2214a42c58ced01c500560bf8215147100160028011820a051c358808a800b03740028ead01062dbc008815d02ca0454251802302a2022c117813b09722922008c151011600440528a290516025a008c16502ba008c004c03b053e37340258ec302c6174c7329278800b041406e8005016e023c00481510022) (ReplayFast.packedGroup 3 0x240018005000e00040a34009811600160038147001a002c0048085000a0ecc9604005800a020c0038009010a01b422d800b02ca000c007848501b2444478e825504c201cc66f400fa57e038a001c003001d001e007800d0322001c05b816502ba002c00180e30046045a003c011011601bc0828009010a05940ae800d000e140435d80e28023002404280750015001e003800500160034041815d001205940a88461010a005481c8115002e04740a98dd70a220acc0208013013e00440764017801202140038151001a005406e806f020a028c0b2815d000604fc3cc846100de02cc739854701c61a747b98070802b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27089 : (runProg 6 (evenMask 217) (s27089,get4 s27089 0) p27089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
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
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h56 h68 h78 h85 h86 h104 h108
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s27089 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3314 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1014 u4 4),Z4692,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1818,(R (R Z6750 u4 4) u68 68),Z1818,Z1818⟩,⟨Z2641,(R Z7550 u108 108),Z2641,Z2641⟩⟩,⟨⟨(R u8 Z361 8),Z3632,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R Z5177 u78 78),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨(R u101 Z1998 101),(R (R Z6838 u4 4) u68 68),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R Z2804 u86 86)⟩,⟨⟨Z639,Z3884,Z639,Z639⟩,⟨(R u91 Z1429 91),Z5760,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2248,(R Z6924 u104 104),Z2248,Z2248⟩,(R u57 Z2948 57)⟩,⟨⟨(R u8 Z791 8),Z4384,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1592 91),Z6308,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2442,(R Z7180 u104 104),Z2442,Z2442⟩,Z3192⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z5012,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z6771 u4 4) u68 68) u104 104),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2662,(R Z7734 u108 108),Z2662,Z2662⟩⟩,⟨⟨Z455,Z3716,Z455,Z455⟩,⟨Z1345,(R Z5434 u86 86),Z1345,Z1345⟩,⟨Z2129,(R (R Z6854 u4 4) u68 68),Z2129,Z2129⟩,(R Z2854 u120 120)⟩,⟨⟨Z678,(R (R Z4131 u78 78) u86 86),Z678,Z678⟩,⟨Z1501,Z5851,Z1501,Z1501⟩,⟨Z2339,(R Z6975 u108 108),Z2339,Z2339⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4468,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1642,(R Z6544 u108 108),Z1642,Z1642⟩,⟨Z2477,(R Z7250 u108 108),Z2477,Z2477⟩,Z3209⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3446,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1148,(R (R Z5089 u78 78) u86 86),Z1148,Z1148⟩,⟨(R u101 Z1899 101),(R (R Z6788 u4 4) u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2696 u120 120),(R (R Z7800 u104 104) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R Z507 u78 78),Z3763,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1379 91),(R Z5470 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2170,(R (R Z6870 u4 4) u68 68),Z2170,Z2170⟩,(R u56 Z2871 56)⟩,⟨⟨Z724,Z4212,Z724,Z724⟩,⟨Z1518,(R (R Z5990 u4 4) u68 68),Z1518,Z1518⟩,⟨(R Z2377 u78 78),(R Z7016 u108 108),(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3077⟩,⟨⟨Z908,Z4552,Z908,Z908⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6716 u4 4) u68 68),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2563,(R Z7362 u104 104),Z2563,Z2563⟩,Z3262⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z3568,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1193,(R Z5125 u78 78),Z1193,Z1193⟩,⟨(R u101 Z1939 101),(R (R Z6818 u4 4) u68 68),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u91 Z558 91),Z3854,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1396 27),Z5616,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2229,(R Z6893 u104 104),Z2229,Z2229⟩,(R u121 Z2931 121)⟩,⟨⟨Z760,Z4304,Z760,Z760⟩,⟨Z1553,Z6060,Z1553,Z1553⟩,⟨Z2418,Z7114,Z2418,Z2418⟩,(R u121 Z3142 121)⟩,⟨⟨(R u27 Z941 27),Z4616,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1760,(R (R Z6733 u4 4) u68 68),Z1760,Z1760⟩,⟨Z2587,(R Z7466 u104 104),Z2587,Z2587⟩,(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3323,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1022,Z4724,Z1022,Z1022⟩,⟨Z1823,(R (R (R Z6756 u4 4) u68 68) u104 104),Z1823,Z1823⟩,⟨Z2646,Z7648,Z2646,Z2646⟩⟩,⟨⟨(R u8 Z368 8),Z3639,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5276,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u56 (R u8 Z2030 8) 56),(R (R Z6842 u4 4) u68 68),(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,(R u56 Z2808 56)⟩,⟨⟨Z660,Z4072,Z660,Z660⟩,⟨Z1450,Z5768,Z1450,Z1450⟩,⟨(R u37 Z2291 37),Z6935,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u8 Z795 8),Z4416,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1606,Z6328,Z1606,Z1606⟩,⟨Z2446,Z7192,Z2446,Z2446⟩,Z3196⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3412,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1106,Z5018,Z1106,Z1106⟩,⟨(R u37 Z1880 37),(R (R Z6775 u4 4) u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2675,(R Z7744 u104 104),Z2675,Z2675⟩⟩,⟨⟨Z475,Z3743,Z475,Z475⟩,⟨Z1355,(R Z5441 u86 86),Z1355,Z1355⟩,⟨Z2148,(R (R (R Z6858 u4 4) u68 68) u104 104),Z2148,Z2148⟩,Z2858⟩,⟨⟨Z682,(R Z4144 u78 78),Z682,Z682⟩,⟨Z1505,(R (R Z5954 u4 4) u68 68),Z1505,Z1505⟩,⟨Z2351,(R Z6993 u104 104),Z2351,Z2351⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z866 65),Z4488,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1647,Z6564,Z1647,Z1647⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7268 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3233⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1177 85),(R (R Z5093 u78 78) u86 86),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1907 37),(R (R Z6792 u4 4) u68 68),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2700,(R Z7810 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R Z511 u78 78),Z3780,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1383 91),(R Z5492 u86 86),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2207,(R (R Z6874 u4 4) u68 68),Z2207,Z2207⟩,(R u56 Z2875 56)⟩,⟨⟨Z739,Z4244,Z739,Z739⟩,⟨Z1524,(R (R (R Z5999 u4 4) u68 68) u104 104),Z1524,Z1524⟩,⟨(R Z2381 u78 78),Z7032,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3100⟩,⟨⟨Z918,Z4568,Z918,Z918⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6721 u4 4) u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2573,(R Z7426 u104 104),Z2573,Z2573⟩,(R u56 Z3266 56)⟩⟩,⟨⟨⟨Z300,Z3577,Z300,Z300⟩,⟨Z1202,(R Z5146 u78 78),Z1202,Z1202⟩,⟨(R u37 Z1960 37),(R (R (R Z6822 u4 4) u68 68) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u56 Z2757 56)⟩,⟨⟨(R Z586 u4 4),Z3861,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u27 Z1400 27),Z5708,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2233,Z6901,Z2233,Z2233⟩,(R u121 Z2935 121)⟩,⟨⟨Z770,(R Z4328 u86 86),Z770,Z770⟩,⟨(R u27 Z1560 27),Z6094,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2430,Z7134,Z2430,Z2430⟩,Z3155⟩,⟨⟨(R u91 Z967 91),Z4640,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1765,(R (R Z6738 u4 4) u68 68),Z1765,Z1765⟩,⟨Z2591,(R Z7504 u104 104),Z2591,Z2591⟩,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1033,(R Z4911 u78 78),Z1033,Z1033⟩,⟨Z1830,(R (R Z6761 u4 4) u68 68),Z1830,Z1830⟩,⟨Z2651,(R Z7663 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z406,Z3645,Z406,Z406⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5376,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2096 121),(R (R Z6846 u4 4) u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u56 Z2815 56)⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4088,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨Z1476,Z5776,Z1476,Z1476⟩,⟨(R u101 Z2311 101),Z6944,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2973 121)⟩,⟨⟨Z810,Z4432,Z810,Z810⟩,⟨Z1628,Z6480,Z1628,Z1628⟩,⟨Z2450,(R Z7207 u104 104),Z2450,Z2450⟩,Z3200⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1110,Z5033,Z1110,Z1110⟩,⟨(R u101 Z1889 101),(R (R Z6779 u4 4) u68 68),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2682,(R Z7751 u108 108),Z2682,Z2682⟩⟩,⟨⟨Z484,Z3750,Z484,Z484⟩,⟨(R u27 Z1363 27),(R Z5461 u86 86),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2161,(R (R (R Z6862 u4 4) u68 68) u104 104),Z2161,Z2161⟩,(R u56 Z2863 56)⟩,⟨⟨Z686,(R Z4164 u78 78),Z686,Z686⟩,⟨Z1509,(R (R Z5960 u4 4) u68 68),Z1509,Z1509⟩,⟨Z2355,(R Z7001 u104 104),Z2355,Z2355⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z894,Z4516,Z894,Z894⟩,⟨Z1651,(R Z6628 u104 104),Z1651,Z1651⟩,⟨(R u121 Z2525 121),Z7280,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3245⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3512,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1182,(R (R Z5097 u78 78) u86 86),Z1182,Z1182⟩,⟨(R u37 Z1911 37),(R (R Z6797 u4 4) u68 68),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u101 Z2729 101),(R Z7815 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3813,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),(R Z5508 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2220 u108 108),(R (R Z6878 u4 4) u68 68),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u56 Z2879 56)⟩,⟨⟨Z751,Z4264,Z751,Z751⟩,⟨Z1533,(R (R Z6018 u4 4) u68 68),Z1533,Z1533⟩,⟨Z2392,Z7042,Z2392,Z2392⟩,Z3105⟩,⟨⟨Z929,Z4585,Z929,Z929⟩,⟨Z1733,(R (R Z6725 u4 4) u68 68),Z1733,Z1733⟩,⟨Z2579,Z7449,Z2579,Z2579⟩,Z3271⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3603,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z5151 u78 78),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u37 Z1970 37),(R (R Z6826 u4 4) u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2771⟩,⟨⟨Z592,Z3866,Z592,Z592⟩,⟨(R u91 Z1421 91),Z5735,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2238,(R Z6909 u104 104),Z2238,Z2238⟩,(R u121 Z2940 121)⟩,⟨⟨Z774,(R Z4340 u86 86),Z774,Z774⟩,⟨(R u27 Z1571 27),Z6124,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2434,(R Z7149 u104 104),Z2434,Z2434⟩,Z3174⟩,⟨⟨(R u91 Z977 91),Z4656,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1788,(R (R Z6742 u4 4) u68 68),Z1788,Z1788⟩,⟨Z2600,(R Z7523 u104 104),Z2600,Z2600⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1040 u68 68),(R Z4915 u78 78),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6767 u4 4) u68 68),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2656,Z7682,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z441 65),Z3663,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,Z5405,Z1329,Z1329⟩,⟨Z2112,(R (R Z6850 u4 4) u68 68),Z2112,Z2112⟩,Z2849⟩,⟨⟨Z674,Z4116,Z674,Z674⟩,⟨(R u85 Z1487 85),Z5787,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2320 101),(R Z6951 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4448,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1632,Z6528,Z1632,Z1632⟩,⟨Z2460,Z7232,Z2460,Z2460⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3439,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R (R Z5073 u78 78) u86 86),Z1114,Z1114⟩,⟨(R u101 Z1894 101),(R (R Z6784 u4 4) u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2689,(R Z7774 u104 104),Z2689,Z2689⟩⟩,⟨⟨Z500,Z3756,Z500,Z500⟩,⟨(R u27 Z1372 27),(R Z5465 u86 86),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2165 u108 108),(R (R (R Z6866 u4 4) u68 68) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u56 Z2867 56)⟩,⟨⟨Z690,(R Z4184 u78 78),Z690,Z690⟩,⟨Z1513,(R (R Z5972 u4 4) u68 68),Z1513,Z1513⟩,⟨Z2366,(R Z7012 u104 104),Z2366,Z2366⟩,Z3073⟩,⟨⟨Z902,Z4532,Z902,Z902⟩,⟨Z1655,Z6696,Z1655,Z1655⟩,⟨Z2553,(R Z7336 u108 108),Z2553,Z2553⟩,Z3257⟩⟩,⟨⟨⟨Z247,Z3539,Z247,Z247⟩,⟨(R u85 Z1187 85),(R Z5115 u78 78),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1915 37),(R (R Z6801 u4 4) u68 68),(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R u101 Z2738 101)⟩,⟨⟨(R u91 Z550 91),Z3829,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1392 91),Z5596,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2225,(R (R Z6882 u4 4) u68 68),Z2225,Z2225⟩,(R u57 Z2915 57)⟩,⟨⟨Z755,Z4280,Z755,Z755⟩,⟨(R Z1549 u78 78),Z6032,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2409,Z7062,Z2409,Z2409⟩,(R u121 Z3132 121)⟩,⟨⟨Z933,Z4596,Z933,Z933⟩,⟨Z1751,(R (R Z6729 u4 4) u68 68),Z1751,Z1751⟩,⟨Z2583,(R (R Z7461 u104 104) u108 108),Z2583,Z2583⟩,(R u56 Z3275 56)⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3616,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1232,(R Z5159 u78 78),Z1232,Z1232⟩,⟨(R u37 Z1974 37),(R (R Z6833 u4 4) u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z2800 u120 120)⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3880,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u91 Z1425 91),Z5751,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2242,Z6917,Z2242,Z2242⟩,(R u121 Z2944 121)⟩,⟨⟨(R u8 Z779 8),(R Z4364 u86 86),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u91 Z1585 91),Z6226,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2438,Z7169,Z2438,Z2438⟩,Z3184⟩,⟨⟨Z989,Z4672,Z989,Z989⟩,⟨Z1812,(R (R Z6746 u4 4) u68 68),Z1812,Z1812⟩,⟨Z2626,(R Z7540 u104 104),Z2626,Z2626⟩,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3315 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1015 u4 4),Z4700,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1819,(R (R Z6752 u4 4) u68 68),Z1819,Z1819⟩,⟨Z2642,Z7633,Z2642,Z2642⟩⟩,⟨⟨(R u8 Z362 8),Z3633,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5180 u78 78),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u101 Z1999 101),(R (R Z6839 u4 4) u68 68),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R (R Z2805 u86 86) u120 120)⟩,⟨⟨Z640,Z3886,Z640,Z640⟩,⟨(R u91 Z1430 91),Z5761,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2276,(R Z6925 u108 108),Z2276,Z2276⟩,(R u57 Z2949 57)⟩,⟨⟨(R u8 Z792 8),Z4392,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u91 Z1596 91),(R Z6318 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2443,(R Z7181 u108 108),Z2443,Z2443⟩,Z3193⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3386,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z5013,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z6772 u4 4) u68 68) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨(R u56 Z2664 56),Z7740,(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨Z459,Z3726,Z459,Z459⟩,⟨Z1347,(R Z5435 u86 86),Z1347,Z1347⟩,⟨Z2130,(R (R Z6855 u4 4) u68 68),Z2130,Z2130⟩,(R Z2855 u120 120)⟩,⟨⟨Z679,(R (R Z4132 u78 78) u86 86),Z679,Z679⟩,⟨Z1502,Z5852,Z1502,Z1502⟩,⟨Z2342,Z6979,Z2342,Z2342⟩,(R u121 Z2982 121)⟩,⟨⟨Z830,Z4472,Z830,Z830⟩,⟨Z1643,Z6552,Z1643,Z1643⟩,⟨(R (R Z2482 u104 104) u108 108),Z7251,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3210⟩⟩,⟨⟨⟨Z88,Z3449,Z88,Z88⟩,⟨Z1173,(R (R Z5090 u78 78) u86 86),Z1173,Z1173⟩,⟨(R u101 Z1901 101),(R (R Z6789 u4 4) u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2697,(R (R Z7801 u104 104) u108 108),Z2697,Z2697⟩⟩,⟨⟨(R Z508 u78 78),Z3764,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1380 91),(R Z5472 u86 86),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2175,(R (R Z6871 u4 4) u68 68),Z2175,Z2175⟩,(R u56 Z2872 56)⟩,⟨⟨Z726,Z4220,Z726,Z726⟩,⟨Z1519,(R (R Z5992 u4 4) u68 68),Z1519,Z1519⟩,⟨(R Z2378 u78 78),Z7022,(R Z2378 u78 78),(R Z2378 u78 78)⟩,Z3089⟩,⟨⟨Z909,Z4556,Z909,Z909⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6717 u4 4) u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2568,(R Z7371 u104 104),Z2568,Z2568⟩,Z3263⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z3569,(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨Z1194,(R Z5126 u78 78),Z1194,Z1194⟩,⟨(R u101 Z1940 101),(R (R Z6819 u4 4) u68 68),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2753⟩,⟨⟨Z560,Z3858,Z560,Z560⟩,⟨(R u27 Z1397 27),Z5640,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2230,Z6895,Z2230,Z2230⟩,(R u121 Z2932 121)⟩,⟨⟨Z761,Z4308,Z761,Z761⟩,⟨(R u27 Z1554 27),(R Z6072 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2421,Z7115,Z2421,Z2421⟩,(R u121 Z3143 121)⟩,⟨⟨(R u27 Z945 27),Z4620,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1761,(R (R Z6734 u4 4) u68 68),Z1761,Z1761⟩,⟨Z2588,Z7474,Z2588,Z2588⟩,(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3337,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1026,Z4728,Z1026,Z1026⟩,⟨Z1824,(R (R (R Z6757 u4 4) u68 68) u108 108),Z1824,Z1824⟩,⟨Z2647,(R Z7653 u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u8 Z369 8),Z3641,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5297,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u56 (R u8 Z2031 8) 56),(R (R Z6843 u4 4) u68 68),(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,(R u56 Z2810 56)⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z4076,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨(R Z1469 u21 21),Z5771,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2304 101),Z6937,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z2954 57)⟩,⟨⟨Z796,Z4420,Z796,Z796⟩,⟨Z1621,Z6332,Z1621,Z1621⟩,⟨Z2447,(R Z7194 u104 104),Z2447,Z2447⟩,Z3197⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3415,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,Z5020,Z1107,Z1107⟩,⟨(R u37 Z1882 37),(R (R Z6776 u4 4) u68 68),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2676,(R Z7745 u104 104),Z2676,Z2676⟩⟩,⟨⟨Z478,Z3745,Z478,Z478⟩,⟨Z1356,(R Z5443 u86 86),Z1356,Z1356⟩,⟨Z2150,(R (R (R Z6859 u4 4) u68 68) u104 104),Z2150,Z2150⟩,(R u56 Z2860 56)⟩,⟨⟨Z683,(R Z4148 u78 78),Z683,Z683⟩,⟨Z1506,(R (R Z5955 u4 4) u68 68),Z1506,Z1506⟩,⟨Z2352,Z6995,Z2352,Z2352⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4504,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1648,Z6596,Z1648,Z1648⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7270 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1178 85),(R (R Z5094 u78 78) u86 86),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1908 37),(R (R Z6794 u4 4) u68 68),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u37 Z2703 37),(R Z7812 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3784,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1384 91),(R Z5493 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2214,(R (R Z6875 u4 4) u68 68),Z2214,Z2214⟩,(R u56 Z2876 56)⟩,⟨⟨Z744,Z4248,Z744,Z744⟩,⟨Z1525,(R (R (R Z6000 u4 4) u68 68) u104 104),Z1525,Z1525⟩,⟨Z2382,Z7037,Z2382,Z2382⟩,(R Z3101 u108 108)⟩,⟨⟨Z923,Z4572,Z923,Z923⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6722 u4 4) u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2574,Z7430,Z2574,Z2574⟩,Z3268⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3589,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u8 Z1207 8),(R Z5147 u78 78),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z1961 37),(R (R Z6823 u4 4) u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u56 Z2764 56)⟩,⟨⟨Z588,Z3862,Z588,Z588⟩,⟨(R u27 Z1401 27),Z5710,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2234,Z6902,Z2234,Z2234⟩,(R u121 Z2936 121)⟩,⟨⟨Z771,(R Z4331 u86 86),Z771,Z771⟩,⟨(R u27 Z1564 27),Z6096,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2431,(R Z7146 u104 104),Z2431,Z2431⟩,Z3158⟩,⟨⟨(R u91 Z970 91),Z4644,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1773,(R (R Z6739 u4 4) u68 68),Z1773,Z1773⟩,⟨Z2592,(R Z7505 u108 108),Z2592,Z2592⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1037,(R Z4912 u78 78),Z1037,Z1037⟩,⟨Z1832,(R (R Z6762 u4 4) u68 68),Z1832,Z1832⟩,⟨(R u56 Z2652 56),(R Z7664 u104 104),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u1 Z411 1),Z3647,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1307,Z5377,Z1307,Z1307⟩,⟨(R u121 Z2100 121),(R (R Z6847 u4 4) u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2817⟩,⟨⟨(R Z670 u69 69),Z4092,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1481 85),Z5778,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2313 101),Z6947,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2974 121)⟩,⟨⟨Z813,Z4436,Z813,Z813⟩,⟨Z1629,Z6488,Z1629,Z1629⟩,⟨Z2451,Z7212,Z2451,Z2451⟩,Z3201⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1111,Z5039,Z1111,Z1111⟩,⟨(R u101 Z1890 101),(R (R Z6781 u4 4) u68 68),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2683,(R Z7753 u108 108),Z2683,Z2683⟩⟩,⟨⟨Z485,Z3752,Z485,Z485⟩,⟨(R u27 Z1364 27),(R Z5462 u86 86),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2162,(R (R (R Z6863 u4 4) u68 68) u108 108),Z2162,Z2162⟩,(R u56 Z2864 56)⟩,⟨⟨Z687,(R Z4168 u78 78),Z687,Z687⟩,⟨Z1510,(R (R Z5966 u4 4) u68 68),Z1510,Z1510⟩,⟨Z2356,(R (R Z7009 u104 104) u108 108),Z2356,Z2356⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z896,Z4520,Z896,Z896⟩,⟨Z1652,(R Z6636 u108 108),Z1652,Z1652⟩,⟨(R u121 Z2529 121),Z7296,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3246⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3515,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1183,(R (R Z5099 u78 78) u86 86),Z1183,Z1183⟩,⟨(R u37 Z1912 37),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u101 Z2732 101),(R Z7817 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3816,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),Z5550,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2221 u108 108),(R (R Z6879 u4 4) u68 68),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u56 Z2881 56)⟩,⟨⟨Z752,Z4268,Z752,Z752⟩,⟨Z1539,(R (R Z6020 u4 4) u68 68),Z1539,Z1539⟩,⟨Z2403,(R Z7045 u104 104),Z2403,Z2403⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z930 u86 86),Z4587,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1734,(R (R Z6726 u4 4) u68 68),Z1734,Z1734⟩,⟨Z2580,Z7450,Z2580,Z2580⟩,(R u56 Z3272 56)⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3613,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u56 Z1219 56),(R Z5152 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 Z1971 37),(R (R Z6827 u4 4) u68 68),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2778⟩,⟨⟨Z603,Z3868,Z603,Z603⟩,⟨(R u91 Z1422 91),Z5736,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2239,(R Z6910 u108 108),Z2239,Z2239⟩,(R u121 Z2941 121)⟩,⟨⟨Z775,(R Z4344 u86 86),Z775,Z775⟩,⟨(R u27 Z1572 27),(R Z6138 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2435,(R Z7150 u104 104),Z2435,Z2435⟩,Z3178⟩,⟨⟨(R u91 Z979 91),Z4664,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1791,(R (R Z6743 u4 4) u68 68),Z1791,Z1791⟩,⟨Z2616,Z7528,Z2616,Z2616⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1041 u68 68),(R Z4960 u86 86),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R Z6768 u4 4) u68 68),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u56 Z2658 56),Z7683,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3665,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1330,Z5409,Z1330,Z1330⟩,⟨Z2117,(R (R Z6851 u4 4) u68 68),Z2117,Z2117⟩,Z2850⟩,⟨⟨Z675,Z4120,Z675,Z675⟩,⟨(R u85 Z1493 85),Z5788,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2322 101),Z6956,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z826 u78 78),Z4452,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1635,Z6536,Z1635,Z1635⟩,⟨Z2464,Z7238,Z2464,Z2464⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3441,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1115,(R Z5077 u78 78),Z1115,Z1115⟩,⟨(R u101 Z1895 101),(R (R (R Z6785 u4 4) u68 68) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2693,(R Z7781 u108 108),Z2693,Z2693⟩⟩,⟨⟨Z501,Z3757,Z501,Z501⟩,⟨(R u27 Z1374 27),(R Z5466 u86 86),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2166 u108 108),(R (R (R Z6867 u4 4) u68 68) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u56 Z2868 56)⟩,⟨⟨Z691,(R Z4188 u78 78),Z691,Z691⟩,⟨Z1514,(R (R Z5982 u4 4) u68 68),Z1514,Z1514⟩,⟨Z2367,(R Z7013 u104 104),Z2367,Z2367⟩,Z3074⟩,⟨⟨Z904,Z4536,Z904,Z904⟩,⟨Z1656,(R (R Z6713 u4 4) u68 68),Z1656,Z1656⟩,⟨Z2557,Z7337,Z2557,Z2557⟩,Z3258⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3563,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u85 Z1188 85),(R Z5116 u78 78),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1936 101),(R (R Z6802 u4 4) u68 68),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u101 Z2740 101)⟩,⟨⟨(R u91 Z554 91),Z3830,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),Z5606,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2226,(R (R Z6883 u4 4) u68 68),Z2226,Z2226⟩,(R u57 Z2923 57)⟩,⟨⟨Z757,Z4288,Z757,Z757⟩,⟨(R (R Z1550 u78 78) u86 86),Z6044,(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨Z2414,Z7071,Z2414,Z2414⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z934 u86 86),Z4600,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1752,(R (R Z6730 u4 4) u68 68),Z1752,Z1752⟩,⟨Z2584,(R Z7462 u104 104),Z2584,Z2584⟩,Z3277⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3617,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R (R Z1248 u72 72) u86 86),(R Z5163 u78 78),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u101 Z1995 101),(R (R Z6834 u4 4) u68 68),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R (R Z2801 u86 86) u120 120)⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3881,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1426 91),Z5752,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2243,Z6920,Z2243,Z2243⟩,(R u121 Z2945 121)⟩,⟨⟨(R u8 Z785 8),(R Z4368 u86 86),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1586 91),(R Z6264 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2439,Z7173,Z2439,Z2439⟩,Z3186⟩,⟨⟨Z1002,Z4676,Z1002,Z1002⟩,⟨Z1813,(R (R Z6747 u4 4) u68 68),Z1813,Z1813⟩,⟨Z2627,(R Z7541 u104 104),Z2627,Z2627⟩,(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3316 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1016,Z4704,Z1016,Z1016⟩,⟨Z1820,(R (R Z6753 u4 4) u68 68),Z1820,Z1820⟩,⟨Z2644,(R Z7644 u104 104),Z2644,Z2644⟩⟩,⟨⟨(R u8 Z363 8),Z3635,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R Z5190 u78 78),(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨(R u101 Z2000 101),(R (R (R Z6840 u4 4) u68 68) u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2806⟩,⟨⟨Z642,(R Z4052 u78 78),Z642,Z642⟩,⟨Z1446,Z5765,Z1446,Z1446⟩,⟨(R u37 Z2278 37),Z6926,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z793,Z4396,Z793,Z793⟩,⟨(R u91 Z1597 91),(R Z6320 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2444,Z7182,Z2444,Z2444⟩,Z3194⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3390,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z5014,(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u37 Z1875 37),(R (R Z6773 u4 4) u68 68),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u56 Z2665 56),(R (R Z7741 u104 104) u108 108),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z471,Z3729,Z471,Z471⟩,⟨Z1350,(R Z5436 u86 86),Z1350,Z1350⟩,⟨Z2132,(R (R (R (R Z6856 u4 4) u68 68) u104 104) u108 108),Z2132,Z2132⟩,(R Z2856 u120 120)⟩,⟨⟨Z680,(R Z4136 u78 78),Z680,Z680⟩,⟨Z1503,Z5872,Z1503,Z1503⟩,⟨Z2348,Z6982,Z2348,Z2348⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u65 Z859 65),Z4480,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1644,Z6554,Z1644,Z1644⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7265 u104 104) u108 108),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3452,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1175 85),(R (R Z5091 u78 78) u86 86),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6790 u4 4) u68 68),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2698 u120 120),(R Z7804 u104 104),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z509,Z3776,Z509,Z509⟩,⟨(R u91 Z1381 91),(R Z5475 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2193,(R (R Z6872 u4 4) u68 68),Z2193,Z2193⟩,(R u56 Z2873 56)⟩,⟨⟨Z728,Z4228,Z728,Z728⟩,⟨Z1520,(R (R (R Z5997 u4 4) u68 68) u104 104),Z1520,Z1520⟩,⟨(R Z2379 u78 78),Z7023,(R Z2379 u78 78),(R Z2379 u78 78)⟩,Z3096⟩,⟨⟨Z911,Z4560,Z911,Z911⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6719 u4 4) u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2570,Z7383,Z2570,Z2570⟩,Z3264⟩⟩,⟨⟨⟨(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86),Z3572,(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86),(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86)⟩,⟨Z1199,(R Z5127 u78 78),Z1199,Z1199⟩,⟨(R u101 Z1941 101),(R (R Z6820 u4 4) u68 68),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u56 Z2754 56)⟩,⟨⟨Z565,Z3859,Z565,Z565⟩,⟨(R u27 Z1398 27),Z5661,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2231,Z6896,Z2231,Z2231⟩,(R u121 Z2933 121)⟩,⟨⟨Z765,Z4312,Z765,Z765⟩,⟨(R u27 Z1558 27),Z6080,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2427,Z7116,Z2427,Z2427⟩,(R u121 Z3144 121)⟩,⟨⟨(R u27 Z954 27),Z4624,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1762,(R (R Z6736 u4 4) u68 68),Z1762,Z1762⟩,⟨Z2589,Z7501,Z2589,Z2589⟩,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3339,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1028,Z4732,Z1028,Z1028⟩,⟨Z1826,(R (R Z6758 u4 4) u68 68),Z1826,Z1826⟩,⟨(R u56 Z2648 56),(R Z7661 u104 104),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R u8 Z373 8),Z3642,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5373,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2067 57),(R (R Z6844 u4 4) u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u56 Z2811 56)⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z4080,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨Z1470,Z5773,Z1470,Z1470⟩,⟨(R u101 Z2307 101),(R Z6938 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u8 Z797 8),Z4424,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1622,Z6394,Z1622,Z1622⟩,⟨Z2448,Z7196,Z2448,Z2448⟩,Z3198⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3417,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,Z5022,Z1108,Z1108⟩,⟨(R u37 Z1885 37),(R (R Z6777 u4 4) u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2677,(R Z7746 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z480,Z3746,Z480,Z480⟩,⟨Z1357,(R Z5452 u86 86),Z1357,Z1357⟩,⟨Z2152,(R (R (R Z6860 u4 4) u68 68) u104 104),Z2152,Z2152⟩,(R u56 Z2861 56)⟩,⟨⟨Z684,(R Z4156 u78 78),Z684,Z684⟩,⟨Z1507,(R (R Z5956 u4 4) u68 68),Z1507,Z1507⟩,⟨Z2353,Z6997,Z2353,Z2353⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4508,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1649,(R Z6616 u104 104),Z1649,Z1649⟩,⟨(R u57 Z2490 57),(R Z7272 u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3236⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3508,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1180,(R (R Z5095 u78 78) u86 86),Z1180,Z1180⟩,⟨(R u37 Z1909 37),(R (R Z6795 u4 4) u68 68),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u37 Z2706 37),(R Z7813 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3786,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1385 91),(R Z5506 u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2217 u108 108),(R (R Z6876 u4 4) u68 68),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u56 Z2877 56)⟩,⟨⟨Z745,(R Z4256 u86 86),Z745,Z745⟩,⟨Z1527,(R (R Z6012 u4 4) u68 68),Z1527,Z1527⟩,⟨Z2388,Z7038,Z2388,Z2388⟩,(R Z3102 u108 108)⟩,⟨⟨Z924,Z4580,Z924,Z924⟩,⟨Z1712,(R (R (R Z6723 u4 4) u68 68) u104 104),Z1712,Z1712⟩,⟨Z2577,Z7438,Z2577,Z2577⟩,(R u56 Z3269 56)⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3596,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5148 u78 78),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u37 Z1962 37),(R (R Z6824 u4 4) u68 68),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u56 Z2766 56)⟩,⟨⟨(R Z589 u4 4),Z3863,(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u27 Z1403 27),Z5711,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2235,Z6905,Z2235,Z2235⟩,(R u121 Z2937 121)⟩,⟨⟨Z772,(R Z4332 u86 86),Z772,Z772⟩,⟨(R u27 Z1565 27),Z6100,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2432,(R Z7147 u104 104),Z2432,Z2432⟩,Z3172⟩,⟨⟨(R u91 Z971 91),Z4648,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1786,(R (R (R Z6740 u4 4) u68 68) u104 104),Z1786,Z1786⟩,⟨Z2593,Z7506,Z2593,Z2593⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1038 u68 68),(R Z4913 u78 78),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1835,(R (R Z6763 u4 4) u68 68),Z1835,Z1835⟩,⟨(R u56 Z2653 56),(R Z7665 u104 104),(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3651,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1319,Z5379,Z1319,Z1319⟩,⟨(R u121 Z2102 121),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2845⟩,⟨⟨Z672,Z4096,Z672,Z672⟩,⟨(R u85 Z1482 85),Z5780,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2316 101),Z6948,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z2975 121)⟩,⟨⟨Z822,Z4440,Z822,Z822⟩,⟨Z1630,Z6512,Z1630,Z1630⟩,⟨Z2453,(R Z7230 u104 104),Z2453,Z2453⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3434,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1112,Z5044,Z1112,Z1112⟩,⟨(R u101 Z1891 101),(R (R Z6782 u4 4) u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2687,Z7763,Z2687,Z2687⟩⟩,⟨⟨Z489,Z3753,Z489,Z489⟩,⟨(R u27 Z1365 27),(R Z5463 u86 86),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2163,(R (R (R Z6864 u4 4) u68 68) u108 108),Z2163,Z2163⟩,(R u56 Z2865 56)⟩,⟨⟨Z688,(R Z4172 u78 78),Z688,Z688⟩,⟨Z1511,(R (R Z5968 u4 4) u68 68),Z1511,Z1511⟩,⟨Z2358,(R Z7010 u104 104),Z2358,Z2358⟩,Z3052⟩,⟨⟨Z898,Z4524,Z898,Z898⟩,⟨Z1653,(R Z6648 u108 108),Z1653,Z1653⟩,⟨Z2537,(R Z7299 u104 104),Z2537,Z2537⟩,Z3247⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3531,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1184,(R (R Z5100 u78 78) u86 86),Z1184,Z1184⟩,⟨(R u37 Z1913 37),(R (R (R Z6799 u4 4) u68 68) u108 108),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u101 Z2734 101),Z7849,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3823,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1390 91),Z5571,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2222,(R (R Z6880 u4 4) u68 68),Z2222,Z2222⟩,(R u56 Z2884 56)⟩,⟨⟨Z753,Z4272,Z753,Z753⟩,⟨(R (R Z1547 u78 78) u86 86),(R (R Z6024 u4 4) u68 68),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨Z2404,Z7047,Z2404,Z2404⟩,(R u57 Z3111 57)⟩,⟨⟨(R Z931 u86 86),Z4588,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1735,(R (R Z6727 u4 4) u68 68),Z1735,Z1735⟩,⟨Z2581,(R Z7453 u104 104),Z2581,Z2581⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3614,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R Z5154 u78 78),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u37 Z1972 37),(R (R Z6828 u4 4) u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2784⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3874,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u91 Z1423 91),Z5737,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2240,Z6911,Z2240,Z2240⟩,(R u121 Z2942 121)⟩,⟨⟨Z776,(R Z4348 u86 86),Z776,Z776⟩,⟨(R u91 Z1580 91),(R Z6140 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2436,(R Z7151 u104 104),Z2436,Z2436⟩,Z3180⟩,⟨⟨(R u91 Z980 91),Z4668,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1799,(R (R Z6744 u4 4) u68 68),Z1799,Z1799⟩,⟨Z2621,(R Z7531 u104 104),Z2621,Z2621⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1079 85),(R Z4964 u86 86),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6769 u4 4) u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u56 Z2659 56),Z7694,(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3666,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1331,(R Z5431 u86 86),Z1331,Z1331⟩,⟨Z2118,(R (R Z6852 u4 4) u68 68),Z2118,Z2118⟩,Z2852⟩,⟨⟨Z676,(R Z4124 u78 78),Z676,Z676⟩,⟨Z1496,Z5820,Z1496,Z1496⟩,⟨Z2325,Z6971,Z2325,Z2325⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4460,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1640,(R Z6538 u104 104),Z1640,Z1640⟩,⟨Z2465,Z7242,Z2465,Z2465⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3443,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1116 u21 21),(R Z5078 u78 78),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u101 Z1896 101),(R (R (R Z6786 u4 4) u68 68) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2694 u120 120),Z7789,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z505,Z3760,Z505,Z505⟩,⟨(R u27 Z1377 27),(R Z5467 u86 86),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2167 u108 108),(R (R (R Z6868 u4 4) u68 68) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u56 Z2869 56)⟩,⟨⟨Z692,Z4204,Z692,Z692⟩,⟨Z1515,(R (R Z5984 u4 4) u68 68),Z1515,Z1515⟩,⟨Z2369,(R Z7014 u104 104),Z2369,Z2369⟩,Z3075⟩,⟨⟨Z905,Z4544,Z905,Z905⟩,⟨Z1657,(R (R Z6714 u4 4) u68 68),Z1657,Z1657⟩,⟨Z2560,Z7343,Z2560,Z2560⟩,Z3259⟩⟩,⟨⟨⟨Z272,Z3564,Z272,Z272⟩,⟨(R u85 Z1189 85),(R Z5117 u78 78),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1937 101),(R (R Z6803 u4 4) u68 68),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u91 Z555 91),Z3835,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1394,Z5608,Z1394,Z1394⟩,⟨Z2227,Z6884,Z2227,Z2227⟩,(R u57 Z2929 57)⟩,⟨⟨Z758,Z4292,Z758,Z758⟩,⟨(R (R Z1551 u78 78) u86 86),Z6048,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2415,Z7078,Z2415,Z2415⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z935 u86 86),Z4604,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1758,(R (R Z6731 u4 4) u68 68),Z1758,Z1758⟩,⟨Z2585,(R Z7464 u104 104),Z2585,Z2585⟩,(R u56 Z3278 56)⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3619,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z5172 u78 78),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u101 Z1996 101),(R (R Z6836 u4 4) u68 68),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R Z2802 u86 86) u120 120)⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3882,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u91 Z1427 91),Z5754,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2244,Z6921,Z2244,Z2244⟩,Z2946⟩,⟨⟨(R u8 Z786 8),Z4372,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u91 Z1590 91),Z6296,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2440,Z7176,Z2440,Z2440⟩,Z3187⟩,⟨⟨Z1011,Z4684,Z1011,Z1011⟩,⟨Z1814,(R (R Z6748 u4 4) u68 68),Z1814,Z1814⟩,⟨Z2630,(R Z7542 u104 104),Z2630,Z2630⟩,(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3321,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1019,Z4708,Z1019,Z1019⟩,⟨Z1821,(R (R Z6755 u4 4) u68 68),Z1821,Z1821⟩,⟨Z2645,(R Z7645 u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u8 Z367 8),Z3637,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5191 u78 78),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u8 Z2029 8),(R (R (R Z6841 u4 4) u68 68) u108 108),(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R u56 Z2807 56)⟩,⟨⟨Z643,Z4060,Z643,Z643⟩,⟨Z1447,Z5767,Z1447,Z1447⟩,⟨(R u37 Z2285 37),Z6927,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u8 Z794 8),Z4412,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1598 91),(R Z6324 u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2445,Z7191,Z2445,Z2445⟩,Z3195⟩⟩,⟨⟨⟨Z35,Z3393,Z35,Z35⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5016,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1876 37),(R (R Z6774 u4 4) u68 68),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u56 Z2666 56),(R Z7742 u104 104),(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨Z472,Z3742,Z472,Z472⟩,⟨Z1354,(R Z5437 u86 86),Z1354,Z1354⟩,⟨Z2135,(R (R (R Z6857 u4 4) u68 68) u104 104),Z2135,Z2135⟩,(R Z2857 u120 120)⟩,⟨⟨Z681,(R Z4140 u78 78),Z681,Z681⟩,⟨Z1504,(R (R Z5953 u4 4) u68 68),Z1504,Z1504⟩,⟨Z2350,Z6986,Z2350,Z2350⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4484,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1646,Z6556,Z1646,Z1646⟩,⟨(R Z2485 u104 104),(R Z7266 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3219⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3460,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1176 85),(R (R Z5092 u78 78) u86 86),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1906 37),(R (R Z6791 u4 4) u68 68),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R Z2699 u120 120),(R Z7806 u104 104),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R Z510 u78 78),Z3778,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1382 91),(R Z5491 u86 86),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2194,(R (R Z6873 u4 4) u68 68),Z2194,Z2194⟩,(R u56 Z2874 56)⟩,⟨⟨Z733,Z4232,Z733,Z733⟩,⟨Z1521,(R (R (R Z5998 u4 4) u68 68) u104 104),Z1521,Z1521⟩,⟨(R Z2380 u78 78),Z7027,(R Z2380 u78 78),(R Z2380 u78 78)⟩,(R Z3099 u108 108)⟩,⟨⟨Z913,Z4564,Z913,Z913⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6720 u4 4) u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2571,Z7399,Z2571,Z2571⟩,Z3265⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z3575,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,⟨Z1201,(R Z5136 u78 78),Z1201,Z1201⟩,⟨(R u37 Z1959 37),(R (R (R Z6821 u4 4) u68 68) u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u56 Z2755 56)⟩,⟨⟨Z578,Z3860,Z578,Z578⟩,⟨(R u27 Z1399 27),Z5671,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2232,Z6898,Z2232,Z2232⟩,(R u121 Z2934 121)⟩,⟨⟨Z768,(R Z4320 u86 86),Z768,Z768⟩,⟨(R u27 Z1559 27),Z6088,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2429,Z7122,Z2429,Z2429⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z964 91),Z4628,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1763,(R (R Z6737 u4 4) u68 68),Z1763,Z1763⟩,⟨Z2590,Z7502,Z2590,Z2590⟩,(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3341,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1030,(R Z4908 u78 78),Z1030,Z1030⟩,⟨Z1829,(R (R Z6760 u4 4) u68 68),Z1829,Z1829⟩,⟨Z2649,(R Z7662 u104 104),Z2649,Z2649⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3644,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5375,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2093 121),(R (R Z6845 u4 4) u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u56 Z2813 56)⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z4084,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨(R u85 Z1475 85),Z5774,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2310 101),Z6940,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z809,Z4428,Z809,Z809⟩,⟨Z1627,(R Z6464 u104 104),Z1627,Z1627⟩,⟨Z2449,Z7199,Z2449,Z2449⟩,Z3199⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3420,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1109,Z5029,Z1109,Z1109⟩,⟨(R u37 Z1888 37),(R (R Z6778 u4 4) u68 68),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2681,(R Z7747 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z481,Z3749,Z481,Z481⟩,⟨Z1358,(R Z5454 u86 86),Z1358,Z1358⟩,⟨Z2160,(R (R (R Z6861 u4 4) u68 68) u104 104),Z2160,Z2160⟩,(R u56 Z2862 56)⟩,⟨⟨Z685,(R Z4160 u78 78),Z685,Z685⟩,⟨Z1508,(R (R Z5958 u4 4) u68 68),Z1508,Z1508⟩,⟨Z2354,Z6998,Z2354,Z2354⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z883,Z4512,Z883,Z883⟩,⟨Z1650,(R Z6624 u104 104),Z1650,Z1650⟩,⟨(R u121 Z2516 121),Z7279,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3240⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3509,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1181,(R (R Z5096 u78 78) u86 86),Z1181,Z1181⟩,⟨(R u37 Z1910 37),(R (R Z6796 u4 4) u68 68),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u37 Z2708 37),(R Z7814 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3810,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),(R Z5507 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2219 u108 108),(R (R Z6877 u4 4) u68 68),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u56 Z2878 56)⟩,⟨⟨Z747,Z4260,Z747,Z747⟩,⟨Z1530,(R (R Z6016 u4 4) u68 68),Z1530,Z1530⟩,⟨Z2389,Z7041,Z2389,Z2389⟩,(R Z3103 u108 108)⟩,⟨⟨Z925,Z4584,Z925,Z925⟩,⟨Z1726,(R (R (R Z6724 u4 4) u68 68) u108 108),Z1726,Z1726⟩,⟨Z2578,Z7448,Z2578,Z2578⟩,Z3270⟩⟩,⟨⟨⟨Z326,Z3602,Z326,Z326⟩,⟨(R u8 Z1215 8),(R Z5149 u78 78),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1969 37),(R (R Z6825 u4 4) u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u56 Z2768 56)⟩,⟨⟨(R Z590 u4 4),Z3864,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u27 Z1404 27),Z5716,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2236,Z6906,Z2236,Z2236⟩,(R u121 Z2939 121)⟩,⟨⟨Z773,(R Z4336 u86 86),Z773,Z773⟩,⟨(R u27 Z1566 27),Z6116,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2433,(R Z7148 u104 104),Z2433,Z2433⟩,Z3173⟩,⟨⟨(R u91 Z973 91),Z4652,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1787,(R (R (R Z6741 u4 4) u68 68) u108 108),Z1787,Z1787⟩,⟨Z2594,Z7512,Z2594,Z2594⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3376,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1039 u68 68),(R Z4914 u78 78),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1847,(R (R Z6764 u4 4) u68 68),Z1847,Z1847⟩,⟨(R u56 Z2654 56),(R Z7667 u108 108),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3661,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1324,Z5381,Z1324,Z1324⟩,⟨(R u121 Z2106 121),(R (R (R Z6849 u4 4) u68 68) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2847⟩,⟨⟨Z673,Z4112,Z673,Z673⟩,⟨Z1483,Z5782,Z1483,Z1483⟩,⟨(R u101 Z2317 101),Z6949,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4444,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1631,Z6526,Z1631,Z1631⟩,⟨Z2458,(R Z7231 u108 108),Z2458,Z2458⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3437,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1113,(R Z5057 u78 78),Z1113,Z1113⟩,⟨(R u101 Z1892 101),(R (R Z6783 u4 4) u68 68),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2688,(R Z7771 u104 104),Z2688,Z2688⟩⟩,⟨⟨Z495,Z3754,Z495,Z495⟩,⟨(R u27 Z1371 27),(R Z5464 u86 86),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2164 u108 108),(R (R (R Z6865 u4 4) u68 68) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u56 Z2866 56)⟩,⟨⟨Z689,(R Z4180 u78 78),Z689,Z689⟩,⟨Z1512,(R (R Z5970 u4 4) u68 68),Z1512,Z1512⟩,⟨Z2361,(R Z7011 u104 104),Z2361,Z2361⟩,Z3069⟩,⟨⟨Z901,Z4528,Z901,Z901⟩,⟨Z1654,Z6668,Z1654,Z1654⟩,⟨Z2541,Z7301,Z2541,Z2541⟩,Z3251⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3536,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1186 85),(R (R Z5101 u78 78) u86 86),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1914 37),(R (R Z6800 u4 4) u68 68),(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u91 Z548 91),Z3828,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),Z5587,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2224,(R (R Z6881 u4 4) u68 68),Z2224,Z2224⟩,(R u56 Z2885 56)⟩,⟨⟨Z754,Z4276,Z754,Z754⟩,⟨(R Z1548 u86 86),(R (R Z6028 u4 4) u68 68),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2406,Z7057,Z2406,Z2406⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z932 u86 86),Z4592,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1737,(R (R Z6728 u4 4) u68 68),Z1737,Z1737⟩,⟨Z2582,(R Z7454 u108 108),Z2582,Z2582⟩,Z3274⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3615,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R Z5156 u78 78),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u37 Z1973 37),(R (R (R Z6831 u4 4) u68 68) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2796⟩,⟨⟨(R Z614 u108 108),Z3875,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1424 91),Z5750,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2241,Z6913,Z2241,Z2241⟩,(R u121 Z2943 121)⟩,⟨⟨Z777,(R Z4360 u86 86),Z777,Z777⟩,⟨(R u91 Z1584 91),Z6168,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2437,Z7165,Z2437,Z2437⟩,Z3182⟩,⟨⟨Z985,Z4669,Z985,Z985⟩,⟨Z1808,(R (R Z6745 u4 4) u68 68),Z1808,Z1808⟩,⟨Z2623,(R (R Z7539 u104 104) u108 108),Z2623,Z2623⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3384,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z4981,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z6770 u4 4) u68 68),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u56 Z2660 56),(R Z7712 u108 108),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3670,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1344,(R Z5432 u86 86),Z1344,Z1344⟩,⟨Z2128,(R (R Z6853 u4 4) u68 68),Z2128,Z2128⟩,(R Z2853 u120 120)⟩,⟨⟨Z677,(R Z4128 u78 78),Z677,Z677⟩,⟨Z1500,Z5846,Z1500,Z1500⟩,⟨Z2329,Z6972,Z2329,Z2329⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z828 u72 72),Z4464,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1641,(R Z6540 u104 104),Z1641,Z1641⟩,⟨Z2471,(R Z7249 u104 104),Z2471,Z2471⟩,Z3208⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3445,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1119 u21 21),(R Z5085 u78 78),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u101 Z1898 101),(R (R Z6787 u4 4) u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2695 u120 120),(R (R Z7797 u104 104) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z506 u78 78),Z3762,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1378 91),(R Z5468 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2169 u108 108),(R (R Z6869 u4 4) u68 68),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u56 Z2870 56)⟩,⟨⟨Z697,Z4208,Z697,Z697⟩,⟨Z1517,(R (R Z5988 u4 4) u68 68),Z1517,Z1517⟩,⟨Z2376,(R Z7015 u104 104),Z2376,Z2376⟩,Z3076⟩,⟨⟨Z906,Z4548,Z906,Z906⟩,⟨Z1658,(R (R Z6715 u4 4) u68 68),Z1658,Z1658⟩,⟨Z2562,Z7347,Z2562,Z2562⟩,Z3260⟩⟩,⟨⟨⟨(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86),Z3566,(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86),(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86)⟩,⟨(R u85 Z1190 85),(R Z5119 u78 78),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1938 101),(R (R Z6804 u4 4) u68 68),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u91 Z557 91),Z3837,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1395 27),Z5610,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2228,Z6890,Z2228,Z2228⟩,(R u121 Z2930 121)⟩,⟨⟨Z759,Z4296,Z759,Z759⟩,⟨(R (R Z1552 u78 78) u86 86),Z6056,(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨Z2417,Z7083,Z2417,Z2417⟩,(R u121 Z3138 121)⟩,⟨⟨Z936,Z4612,Z936,Z936⟩,⟨Z1759,(R (R Z6732 u4 4) u68 68),Z1759,Z1759⟩,⟨Z2586,(R Z7465 u104 104),Z2586,Z2586⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3620,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),(R Z5175 u78 78),(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨(R u101 Z1997 101),(R (R Z6837 u4 4) u68 68),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R (R Z2803 u86 86) u120 120)⟩,⟨⟨Z621,Z3883,Z621,Z621⟩,⟨(R u91 Z1428 91),Z5758,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2245,Z6923,Z2245,Z2245⟩,(R u57 Z2947 57)⟩,⟨⟨(R u8 Z788 8),Z4380,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u91 Z1591 91),Z6304,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2441,Z7177,Z2441,Z2441⟩,Z3188⟩,⟨⟨(R Z1012 u4 4),Z4688,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1817,(R (R Z6749 u4 4) u68 68),Z1817,Z1817⟩,⟨Z2639,(R Z7544 u104 104),Z2639,Z2639⟩,Z3313⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27089 ok27089)
